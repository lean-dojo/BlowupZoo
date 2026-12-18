/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.TangentCone.Prod
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Layer.TimeRates.Force.RXBrace.Brace
import EulerBlowup.Layer.Force.Quadratic.Bilinear
import EulerBlowup.Layer.TimeRates.Kinematics.RowO3
import PDE.FDeriv.PartialDeriv.Support

public import EulerBlowup.Layer.TimeRates.BraceParts.PieceVelocity

/-!
# Decompositions and the Taylor side of the brace term

Helpers for `time_rates_force_good_brace_ring`: the decompositions of the swirl and vorticity
braces into advection terms, the velocity error and the stretching companion
(`time_rates_force_good_brace_ring_s_for_3_aux_decompG`,
`time_rates_force_good_brace_ring_s_for_3_aux_decompO`). The background vorticity, the Taylor
remainders and the companion `vMf_r (Ω / r - P_M(Ω / r))` have time rows on the half plane
(`time_rates_force_good_brace_ring_s_for_3_aux_companion`), which give the time rows of the Taylor
side of the vorticity brace (`time_rates_force_good_brace_ring_s_pot_10_aux_taylorSide`). The time
rows of the model velocity of a piece are in
`EulerBlowup.Layer.TimeRates.BraceParts.PieceVelocity`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {g : RingGeom}

/-- Time rows of the background vorticity on the ball of radius 2: jointly smooth with `C^k` norms
of its `n`-th time derivative at most `2 P ^ (Mβ + 3) L ^ n`. -/
private theorem time_rates_force_good_brace_ring_s_pot_10_aux_Om2 {κ : ℝ} {p : Layer.LayerParams}
    {g : RingGeom} {B : NodeBackground g}
    {K : Layer.S4Const} {j : ℕ} {L : ℝ} (hOmS : Layer.EnvSmooth (Icc B.tIn B.τ) B.Om)
    (hBT : BgTimeDataRing κ p B K j L) (Mβ : ℕ)
    (hMβ : Mβ + 2 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2)) (hP1 : 1 ≤ K.P) (hL : 1 ≤ L) :
    Layer.EnvSmooth (Icc B.tIn B.τ) B.Om ∧
    ∀ n ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ Mβ + 1,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦
        iteratedDerivWithin n (fun s ↦ B.Om s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (2 * K.P ^ (Mβ + 3) * L ^ n) := by
  refine ⟨hOmS, fun n hn t ht k hk ↦
      (hBT.dtOm' n hn t ht k (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h1 : K.P ^ (k + 1) ≤ K.P ^ (Mβ + 3) := pow_le_pow_right₀ hP1 (by omega)
  have h2 : 0 ≤ L ^ n := pow_nonneg (by linarith) _
  have h3 : 0 ≤ K.P ^ (Mβ + 3) := pow_nonneg (by linarith) _
  nlinarith

/-- Time rows of the advection of the vorticity Taylor remainder `Ω - P_M Ω` by the model velocity
of a piece, with the bound `K₀ Cu (log N) ^ (Cu + e₀) (L + b σ) ^ j' N ^ (-3)`. -/
private theorem time_rates_force_good_brace_ring_s_pot_10_aux_PMhalf (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr K₀ e₀ CT : ℝ, 0 ≤ K₀ ∧ 0 ≤ CT ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L bbar Cu : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → 0 ≤ bbar → 1 ≤ Cu →
      Layer.EnvSmooth (Icc B.tIn B.τ) B.Th → Layer.EnvSmooth (Icc B.tIn B.τ) B.Om →
      ∀ j' ≤ j, j' ≤ p.m0 → ∀ jp, 1 ≤ jp → jp ≤ p.M →
      (∀ i : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
        Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s x i)) →
      (∀ i : Fin 2, ∀ t ∈ Icc B.tIn B.τ,
        tsupport (fun x ↦ Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) t x i) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell)) →
      (∀ i : Fin 2, ∀ n ≤ j + 1, ∀ k ≤ p.m0 + 2, ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
            (fun s ↦ Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s x i) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (Cu * Real.log p.N ^ Cu * (L + bbar * B.sigma κ) ^
            n * p.N ^ (p.β + k + n))) →
      (Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
        advect (Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s)
          (fun y ↦ B.Th s y - B.PMTh p.M s y) x) ∧
        (∀ t ∈ Icc B.tIn B.τ, ∀ n, tsupport (fun x ↦ iteratedDerivWithin n (fun s ↦
            advect (Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s) (fun y ↦
              B.Th s y - B.PMTh p.M s y) x)
            (Icc B.tIn B.τ) t) ⊆ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell))) ∧
        ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm (p.m0 - j') (fun x ↦ iteratedDerivWithin j' (fun s ↦
            advect (Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s) (fun y ↦
              B.Th s y - B.PMTh p.M s y) x)
            (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (K₀ * Cu * Real.log p.N ^ (Cu + e₀) *
            (L + bbar * B.sigma κ) ^ j' * p.N ^ (-3 : ℝ))) ∧
      (Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
        advect (Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s)
          (fun y ↦ B.Om s y - B.PMOm p.M s y) x) ∧
        (∀ t ∈ Icc B.tIn B.τ, ∀ n, tsupport (fun x ↦ iteratedDerivWithin n (fun s ↦
            advect (Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s) (fun y ↦
              B.Om s y - B.PMOm p.M s y) x)
            (Icc B.tIn B.τ) t) ⊆ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell))) ∧
        ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm (p.m0 - j') (fun x ↦ iteratedDerivWithin j' (fun s ↦
            advect (Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s) (fun y ↦
              B.Om s y - B.PMOm p.M s y) x)
            (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (K₀ * Cu * Real.log p.N ^ (Cu + e₀) *
            (L + bbar * B.sigma κ) ^ j' * p.N ^ (-3 : ℝ))) := by
  by_cases hβc : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 0, 0, 0, le_rfl, le_rfl, fun p hp _ ↦ absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβc⟩
  obtain ⟨hβ0, hβ80⟩ := hβc
  obtain ⟨m0β, hm0β⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨CT, hCT0, hREM⟩ := Layer.time_rates_force_good_brace_aux_rem Mβ
  obtain ⟨N₃, hN₃⟩ := Layer.polylog_absorb 2 Cg (2 * β) (by linarith)
  have hexpo := Layer.beta_add_two_m0_sub_le β hβ0 hβ80 m0β Mβ hm0β hMβ
  obtain ⟨K₀, hK₀⟩ : ∃ x : ℝ, x = 4 * 2 ^ m0β * 2 ^ Mβ * CT := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  obtain ⟨e₀, he₀⟩ : ∃ x : ℝ, x = |Cg| * ((2 * Mβ + 3 : ℕ) : ℝ) := ⟨_, rfl⟩
  refine ⟨N₃, K₀, e₀, CT, hK₀0, hCT0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hS hA j L bbar Cu hBT hNL hbbar hCu1 hThS hOmS j' hj' hj'm jp hjp
      hjpM hUs hUsupp hUrow
  have hG := hS.gauge
  have hm0p : p.m0 = m0β := by rw [hm0β]; change Nat.floor (1 / (8 * p.β)) - 10 = _; rw [hpβ]
  have hMp : p.M = Mβ := by rw [hMβ]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  rw [← hMp] at hREM
  obtain ⟨hNpos, hlog, _, hg1⟩ := Layer.gauge_basic_bounds p hG
  have hN1 : 1 ≤ p.N :=
    le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith only [this]) hG.N_ge
  have hab : B.tIn < B.τ := hS.wf.tIn_lt
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  obtain ⟨Lr, hLr⟩ : ∃ x : ℝ, x = L + bbar * B.sigma κ := ⟨_, rfl⟩
  have hLLr : L ≤ Lr := by rw [hLr]; have := mul_nonneg hbbar hσ; linarith
  have hLr1 : 1 ≤ Lr := hL1.trans hLLr
  have hL0 : 0 ≤ L := by linarith
  have hph := hS.phase
  have hγ1 : 1 ≤ p.gammaStar := (hph B.tIn ⟨le_rfl, hab.le⟩).one_le_γ
  have hr0 : 0 < p.gammaStar * p.ell := (hph B.tIn ⟨le_rfl, hab.le⟩).ℓ'_pos
  have hell : p.ell = p.N ^ (-(2 * p.β)) := by unfold Layer.LayerParams.ell; rfl
  have hrdef : p.gammaStar * p.ell = p.gammaStar * p.N ^ (-(2 * p.β)) := by rw [hell]
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hγg' : p.gammaStar ≤ Real.log p.N ^ Cg := hG.gammaStar
  have hgL : p.gauge Cg ≤ Real.log p.N ^ |Cg| :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self Cg)
  have h2r : 2 * (p.gammaStar * p.ell) ≤ 1 := by
    have h1 := hN₃ p.N hpN
    rw [← hpβ] at h1
    have h3 : p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) = 1 := by rw [← Real.rpow_add hNpos]; simp
    calc 2 * (p.gammaStar * p.ell) = (2 * p.gammaStar) * p.N ^ (-(2 * p.β)) := by rw [hrdef]; ring
      _ ≤ (2 * Real.log p.N ^ Cg) * p.N ^ (-(2 * p.β)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hγg']) (Real.rpow_nonneg hNpos.le _)
      _ ≤ p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
      _ = 1 := h3
  have hrΛ : (2 * (p.gammaStar * p.ell))⁻¹ ≤ p.N := by
    rw [inv_le_comm₀ (by positivity) hNpos]
    have h1 : p.N⁻¹ = p.N ^ (-(1 : ℝ)) := (Real.rpow_neg_one p.N).symm
    have h2 : p.N ^ (-(1 : ℝ)) ≤ p.N ^ (-(2 * p.β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_le])
    rw [h1]
    calc p.N ^ (-(1 : ℝ)) ≤ 1 * p.N ^ (-(2 * p.β)) := by rw [one_mul]; exact h2
      _ ≤ (2 * p.gammaStar) * p.N ^ (-(2 * p.β)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hγ1]) (Real.rpow_nonneg hNpos.le _)
      _ = 2 * (p.gammaStar * p.ell) := by rw [hrdef]; ring
  have hmM : p.m0 - j' ≤ p.M := by
    have h1 : (2 : ℝ) * m0β ≤ 2 * β * Mβ := by linarith only [hexpo, hβ0]
    have h2 : (m0β : ℝ) ≤ Mβ := by nlinarith only [h1, hβ0, hβ80, Nat.cast_nonneg (α := ℝ) Mβ]
    have h3 : m0β ≤ Mβ := by exact_mod_cast h2
    rw [hm0p, hMp]; omega
  have hMbig : p.M + 2 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by
    nlinarith only [Nat.zero_le p.M, Nat.zero_le p.m0]
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ → ℝ, A = fun n ↦ 2 * K.P ^ (p.M + 3) * Lr ^ n := ⟨_, rfl⟩
  have hA0 : ∀ n, 0 ≤ A n := fun n ↦ by rw [hAdef]; positivity
  have hAL : ∀ n, 2 * K.P ^ (p.M + 3) * L ^ n ≤ A n := fun n ↦ by
    rw [hAdef]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hLLr n) (by positivity)
  have hThrows : ∀ n ≤ j', ∀ s ∈ Icc B.tIn B.τ, ∀ k ≤ p.M + 1,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦
        iteratedDerivWithin n (fun s' ↦ B.Th s' x) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (A n) := by
    intro n hn s hs k hk
    refine (hBT.planar.dtTh' n (hn.trans hj') s hs k
        (by nlinarith only [hk, Nat.zero_le p.M, Nat.zero_le p.m0])).trans
        (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ (hAL n)
    have h1 : K.P ^ (k + 1) ≤ K.P ^ (p.M + 3) := pow_le_pow_right₀ hP1 (by omega)
    have h2 : 0 ≤ L ^ n := by positivity
    have h3 : K.P ^ (p.M + 3) * L ^ n ≤ 2 * K.P ^ (p.M + 3) * L ^ n := by
      have : 0 ≤ K.P ^ (p.M + 3) * L ^ n := by positivity
      linarith only [this]
    exact (mul_le_mul_of_nonneg_right h1 h2).trans h3
  obtain ⟨-, hOmR⟩ := time_rates_force_good_brace_ring_s_pot_10_aux_Om2 hOmS hBT p.M hMbig hP1 hL1
  have hOmrows : ∀ n ≤ j', ∀ s ∈ Icc B.tIn B.τ, ∀ k ≤ p.M + 1,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦
        iteratedDerivWithin n (fun s' ↦ B.Om s' x) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (A n) := fun n hn s hs k hk ↦
    (hOmR n (hn.trans hj') s hs k hk).trans (ENNReal.ofReal_le_ofReal (hAL n))
  have hRT := fun i ↦ hREM hab B.Th hThS j' A hA0 hThrows i (p.gammaStar * p.ell) hr0 h2r
  have hRO := fun i ↦ hREM hab B.Om hOmS j' A hA0 hOmrows i (p.gammaStar * p.ell) hr0 h2r
  have hslotT := Layer.time_rates_force_good_brace_aux_slot hab
    (fun i s x ↦ Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s x i)
    (fun i s x ↦ pd i (fun y ↦ B.Th s y - Analysis.taylorTrunc p.M (B.Th s) y) x)
    (p.gammaStar * p.ell) hr0 j' (p.m0 - j') p.M hmM
    (fun n ↦ Cu * Real.log p.N ^ Cu * Lr ^ n * p.N ^ (p.β + ↑(p.m0 - j') + ↑n)) (fun n ↦ CT * A n)
    (fun n ↦ by positivity) (fun n ↦ mul_nonneg hCT0 (hA0 n)) p.N hN1 hrΛ
    hUs (fun i ↦ (hRT i).1) hUsupp
    (fun i n hn s hs ↦ by rw [hLr]; exact hUrow i n (by omega) (p.m0 - j') (by omega) s hs)
    (fun i n hn s hs v hv y hy ↦ by
      have h := ((hRT i).2 n hn s hs).2 v hv y hy
      calc _ ≤ _ := h
        _ = _ := by ring)
  have hslotO := Layer.time_rates_force_good_brace_aux_slot hab
    (fun i s x ↦ Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s x i)
    (fun i s x ↦ pd i (fun y ↦ B.Om s y - Analysis.taylorTrunc p.M (B.Om s) y) x)
    (p.gammaStar * p.ell) hr0 j' (p.m0 - j') p.M hmM
    (fun n ↦ Cu * Real.log p.N ^ Cu * Lr ^ n * p.N ^ (p.β + ↑(p.m0 - j') + ↑n)) (fun n ↦ CT * A n)
    (fun n ↦ by positivity) (fun n ↦ mul_nonneg hCT0 (hA0 n)) p.N hN1 hrΛ
    hUs (fun i ↦ (hRO i).1) hUsupp
    (fun i n hn s hs ↦ by rw [hLr]; exact hUrow i n (by omega) (p.m0 - j') (by omega) s hs)
    (fun i n hn s hs v hv y hy ↦ by
      have h := ((hRO i).2 n hn s hs).2 v hv y hy
      calc _ ≤ _ := h
        _ = _ := by ring)
  obtain ⟨hTs, hTsupp, hθb⟩ := hslotT
  obtain ⟨hOs, hOsupp, hωb⟩ := hslotO
  have hfin := Layer.time_rates_force_good_brace_aux_final (Cg := Cg) (m := p.m0 - j') (j' := j')
      (m0 := p.m0) (Mβ := p.M)
    hN1 hlog hLr1 hgL hγ1 hγg hP1 hG.P hrdef (Nat.sub_add_cancel hj'm) hCu1 hCT0
    (by rw [hm0p, hMp, hpβ]; exact hexpo)
  have hBX : 2 ^ (p.m0 - j') * ((2 * (p.gammaStar * p.ell)) ^ p.M * p.N ^ (p.m0 - j')) *
      (2 * ∑ n ∈ Finset.range (j' + 1), (j'.choose n : ℝ) *
        (Cu * Real.log p.N ^ Cu * Lr ^ n * p.N ^ (p.β + ↑(p.m0 - j') + ↑n) * (CT * A (j' - n)))) ≤
      K₀ * Cu * Real.log p.N ^ (Cu + e₀) * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-3 : ℝ) := by
    rw [hK₀, he₀, ← hm0p, ← hMp, ← hLr]
    refine le_trans (le_of_eq ?_) (hfin.trans (le_of_eq (by ring)))
    simp only [hAdef]
  refine ⟨⟨hTs, hTsupp, fun t ht ↦ (hθb j' le_rfl t ht).trans (ENNReal.ofReal_le_ofReal hBX)⟩,
    ⟨hOs, hOsupp, fun t ht ↦ (hωb j' le_rfl t ht).trans (ENNReal.ofReal_le_ofReal hBX)⟩⟩

/-- Iterated time derivatives of a jointly smooth field on `[a, b] × U` with `U` open are jointly
smooth. -/
theorem time_rates_force_good_brace_ring_s_for_3_aux_dtsjU (a b : ℝ) (hab : a < b) {U : Set R2}
    (hUo : IsOpen U) (H : ℝ × R2 → ℝ)
    (hH : ContDiffOn ℝ ∞ H (Icc a b ×ˢ U)) : ∀ j : ℕ,
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ iteratedDerivWithin j (fun s ↦ H (s, z.2)) (Icc a b) z.1)
      (Icc a b ×ˢ U) := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ U) := (uniqueDiffOn_Icc hab).prod hUo.uniqueDiffOn
  intro j
  induction j with
  | zero => simpa only [iteratedDerivWithin_zero] using hH
  | succ j ih =>
    have hD : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ fderivWithin ℝ
        (fun z : ℝ × R2 ↦ iteratedDerivWithin j (fun s ↦ H (s, z.2)) (Icc a b) z.1) (Icc a b ×ˢ U) z
          ((1 : ℝ), (0 : R2))) (Icc a b ×ˢ U) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : R2))).contDiff.comp_contDiffOn
        (ih.fderivWithin hU (by norm_cast))
    refine hD.congr (fun z hz ↦ ?_)
    rw [iteratedDerivWithin_succ]
    exact (layer_cut_jointSmooth_ring_s_unq_4_aux_sliceT a b hab _ _ ih z.1 hz.1 z.2 hz.2).2.symm

/-- Each iterated time derivative of such a field is smooth in space on `U`. -/
theorem time_rates_force_good_brace_ring_s_for_3_aux_xsmoothU {a b : ℝ} (hab : a < b) {U : Set R2}
    (hUo : IsOpen U) (f : ℝ → R2 → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ U)) (j : ℕ) (t : ℝ)
    (ht : t ∈ Icc a b) :
    ContDiffOn ℝ ∞ (fun x ↦ iteratedDerivWithin j (fun s ↦ f s x) (Icc a b) t) U := by
  have h := time_rates_force_good_brace_ring_s_for_3_aux_dtsjU a b hab hUo (fun z ↦ f z.1 z.2) hf j
  have hmap : ContDiff ℝ ∞ (fun x : R2 ↦ ((t, x) : ℝ × R2)) := contDiff_const.prodMk contDiff_id
  exact h.comp hmap.contDiffOn fun x hx ↦ ⟨ht, hx⟩

/-- A cutoff `χ` times `1 / r` is jointly smooth with time rows `Cψ L ^ i`. -/
private theorem time_rates_force_good_brace_ring_s_for_3_aux_psi (g : RingGeom) (jm kTop : ℕ) :
    ∃ χ : R2 → ℝ, ∃ Cψ : ℝ, 0 ≤ Cψ ∧ ContDiff ℝ ∞ χ ∧
    (∀ x ∈ Metric.closedBall (0 : R2) (g.R₀ / 8), χ x = 1) ∧
      tsupport χ ⊆ Metric.ball (0 : R2) (g.R₀ / 4) ∧
      ∀ {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g} (K : Layer.S4Const) (L : ℝ),
        B.WellFormed → BgTimeDataRing κ p B K jm L → 1 ≤ L → K.P ≤ L →
        Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ χ x * (B.rad s x)⁻¹) ∧
        ∀ i ≤ jm, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ kTop,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin i
            (fun s ↦ χ x * (B.rad s x)⁻¹) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (Cψ * L ^ i) := by
  have hR := g.R₀_pos
  let χb : ContDiffBump (0 : R2) := ⟨g.R₀ / 8, g.R₀ / 5, by positivity, by linarith⟩
  obtain ⟨Cw, hCw0, hW⟩ := timeRows_weights_ring g jm kTop
  have hχs : ContDiff ℝ ∞ (χb : R2 → ℝ) := χb.contDiff
  have hχc : HasCompactSupport (χb : R2 → ℝ) := χb.hasCompactSupport
  have hfin : Analysis.cnorm kTop (χb : R2 → ℝ) ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hχs.of_le (by exact_mod_cast le_top)) hχc).ne
  set Cχ : ℝ := (Analysis.cnorm kTop (χb : R2 → ℝ)).toReal with hCχ
  have hCχ0 : 0 ≤ Cχ := ENNReal.toReal_nonneg
  have hχb : Analysis.cnorm kTop (χb : R2 → ℝ) ≤ ENNReal.ofReal Cχ := by
    rw [hCχ, ENNReal.ofReal_toReal hfin]
  refine ⟨χb, 2 ^ kTop * Cχ * Cw, by positivity, hχs, fun x hx ↦
      χb.one_of_mem_closedBall (by simpa using hx),
    by rw [χb.tsupport_eq]; exact Metric.closedBall_subset_ball
        (by change (g.R₀ / 5 : ℝ) < g.R₀ / 4; linarith), ?_⟩
  intro κ p B K L hwf hBT hL1 hPL
  obtain ⟨hsm, -, hrows⟩ := hW p K L hwf hBT hL1 hPL
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hUo : IsOpen (Metric.ball (0 : R2) (g.R₀ / 2)) := Metric.isOpen_ball
  have hχsupp : tsupport (χb : R2 → ℝ) ⊆ Metric.ball (0 : R2) (g.R₀ / 4) := by
    rw [χb.tsupport_eq]; exact Metric.closedBall_subset_ball
        (by change (g.R₀ / 5 : ℝ) < g.R₀ / 4; linarith)
  have hprod : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (χb : R2 → ℝ) z.2 * (B.rad z.1 z.2)⁻¹)
      (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (g.R₀ / 2)) :=
    (hχs.comp_contDiffOn contDiffOn_snd).mul hsm
  have hEnv : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ (χb : R2 → ℝ) x * (B.rad s x)⁻¹) := by
    intro z hz
    by_cases hx : z.2 ∈ Metric.ball (0 : R2) (g.R₀ / 2)
    · have hmem : Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (g.R₀ / 2) ∈
          𝓝[Icc B.tIn B.τ ×ˢ univ] z := by
        have h1 : Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (g.R₀ / 2) = (Icc B.tIn B.τ ×ˢ univ) ∩
            (univ ×ˢ Metric.ball (0 : R2) (g.R₀ / 2)) := by
          ext w; simp [mem_prod]
        rw [h1]
        exact inter_mem_nhdsWithin _ ((isOpen_univ.prod hUo).mem_nhds ⟨mem_univ _, hx⟩)
      exact (hprod z ⟨hz.1, hx⟩).mono_of_mem_nhdsWithin hmem
    · have hx' : z.2 ∉ tsupport (χb : R2 → ℝ) := fun h ↦
          hx (Metric.ball_subset_ball (by linarith) (hχsupp h))
      have hev : (fun z : ℝ × R2 ↦ (χb : R2 → ℝ) z.2 * (B.rad z.1 z.2)⁻¹) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        have h0 : (χb : R2 → ℝ) =ᶠ[𝓝 z.2] 0 := notMem_tsupport_iff_eventuallyEq.1 hx'
        have h1 : ∀ᶠ w in 𝓝 z, (χb : R2 → ℝ) w.2 = 0 := (continuous_snd.tendsto z).eventually h0
        exact h1.mono fun w hw ↦ by simp [hw]
      exact (contDiffWithinAt_const.congr_of_eventuallyEq_insert
          (hev.filter_mono (nhdsWithin_le_nhds))).of_le le_rfl
  refine ⟨hEnv, ?_⟩
  intro i hi t ht k hk
  set hw : R2 → ℝ := fun x ↦
      iteratedDerivWithin i (fun s ↦ (B.rad s x)⁻¹) (Icc B.tIn B.τ) t with hhw
  have hfun :
      (fun x ↦ iteratedDerivWithin i (fun s ↦ (χb : R2 → ℝ) x * (B.rad s x)⁻¹) (Icc B.tIn B.τ) t) =
      fun x ↦ hw x * (χb : R2 → ℝ) x := by
    funext x; rw [hhw, iteratedDerivWithin_const_mul_field, mul_comm]
  rw [hfun]
  have hwsm : ContDiffOn ℝ ∞ hw (Metric.ball (0 : R2) (g.R₀ / 2)) :=
    time_rates_force_good_brace_ring_s_for_3_aux_xsmoothU hab hUo
      (fun s x ↦ (B.rad s x)⁻¹) hsm i t ht
  have hA : ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2),
      |iteratedPartialDeriv v (χb : R2 → ℝ) y| ≤ Cχ := by
    intro v hv y _
    have h1 : Analysis.cnorm k (χb : R2 → ℝ) ≤ ENNReal.ofReal Cχ := by
      refine le_trans ?_ hχb
      unfold Analysis.cnorm; exact iSup₂_le fun w hw ↦ le_iSup₂_of_le w (hw.trans hk) le_rfl
    have h2 : Analysis.cnormOn univ k (χb : R2 → ℝ) ≤ ENNReal.ofReal Cχ := by
      rw [Analysis.cnormOn_univ]; exact h1
    exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn hCχ0 h2 v hv y (mem_univ _)
  have hB : ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2),
      |iteratedPartialDeriv v hw y| ≤ Cw * L ^ i := by
    intro v hv y hy
    exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (by positivity)
        ((hrows i hi t ht k hk).1) v hv y hy
  have hloc := abs_iteratedPartialDeriv_mul_le_on hUo subset_rfl k _ _ (Cw * L ^ i) Cχ
    hwsm hχs.contDiffOn hB hA
  have hχU : tsupport (χb : R2 → ℝ) ⊆ Metric.ball (0 : R2) (g.R₀ / 2) :=
    hχsupp.trans (Metric.ball_subset_ball (by linarith))
  have hsupp : tsupport (fun x ↦ hw x * (χb : R2 → ℝ) x) ⊆ Metric.ball (0 : R2) (g.R₀ / 2) :=
    tsupport_mul_subset_right.trans hχU
  rw [← Analysis.cnormOn_eq_cnorm_of_tsupport_subset hsupp]
  refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw' x hx ↦ ?_
  calc |iteratedPartialDeriv w (fun x ↦ hw x * (χb : R2 → ℝ) x) x| ≤
        2 ^ k * (Cw * L ^ i) * Cχ := hloc w hw' x hx
    _ ≤ 2 ^ kTop * Cχ * Cw * L ^ i := by
        have h2 : (2 : ℝ) ^ k ≤ 2 ^ kTop := pow_le_pow_right₀ (by norm_num) hk
        have hL : 0 ≤ L ^ i := pow_nonneg (by linarith) _
        nlinarith [mul_nonneg (mul_nonneg hCχ0 hCw0) hL, h2,
            mul_nonneg (mul_nonneg (mul_nonneg hCχ0 hCw0) hL) (sub_nonneg.2 h2)]

/-- That cutoff weight times the background vorticity is jointly smooth with time rows
`2 ^ n 2 ^ kTop Cψ P ^ (kTop + 1) L ^ n`. -/
private theorem time_rates_force_good_brace_ring_s_for_3_aux_ftil {g : RingGeom} {κ : ℝ}
    {p : Layer.LayerParams} {B : NodeBackground g}
    {K : Layer.S4Const} {j : ℕ} {L : ℝ} (hwf : B.WellFormed) (hBT : BgTimeDataRing κ p B K j L)
    (hGl : S4GlobalHypRing B p K)
    (kTop : ℕ) (hk : kTop ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2)) (hL1 : 1 ≤ L)
    (ψ : ℝ → R2 → ℝ) (hψ : Layer.EnvSmooth (Icc B.tIn B.τ) ψ) (ρψ : ℝ)
    (hψsupp : ∀ s ∈ Icc B.tIn B.τ, ∀ x, ρψ ≤ ‖x‖ → ψ s x = 0) (Cψ : ℝ) (hCψ : 0 ≤ Cψ)
    (hψrow : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ kTop,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ ψ s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Cψ * L ^ i))
    (hOmS : Layer.EnvSmooth (Icc B.tIn B.τ) B.Om) :
    Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ ψ s x * B.Om s x) ∧
    ∀ n ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ kTop,
      Analysis.cnorm k (fun x ↦
        iteratedDerivWithin n (fun s ↦ ψ s x * B.Om s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (2 ^ n * 2 ^ kTop * Cψ * K.P ^ (kTop + 1) * L ^ n) := by
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hP1 : 1 ≤ K.P := K.P_one
  have hzero : ∀ (f : ℝ → R2 → ℝ) (ρ : ℝ), (∀ s ∈ Icc B.tIn B.τ, ∀ x, ρ ≤ ‖x‖ → f s x = 0) →
      ∀ i, ∀ t ∈ Icc B.tIn B.τ, ∀ x, ρ ≤ ‖x‖ →
      iteratedDerivWithin i (fun s ↦ f s x) (Icc B.tIn B.τ) t = 0 := by
    intro f ρ hf i t ht x hx
    have h : ∀ s ∈ Icc B.tIn B.τ, (fun s ↦ f s x) s = (fun _ ↦ (0 : ℝ)) s := fun s hs ↦ hf s hs x hx
    rw [iteratedDerivWithin_congr h ht, iteratedDerivWithin_const]; simp
  have hcs : ∀ (f : ℝ → R2 → ℝ) (ρ : ℝ), Layer.EnvSmooth (Icc B.tIn B.τ) f →
      (∀ s ∈ Icc B.tIn B.τ, ∀ x, ρ ≤ ‖x‖ → f s x = 0) →
      ∀ i, ∀ t ∈ Icc B.tIn B.τ, ∀ k : ℕ,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s x) (Icc B.tIn B.τ) t) ≠ ⊤ := by
    intro f ρ hf hfz i t ht k
    have hsm := Layer.timeRows_mul_fun_aux_xsmooth hab f hf i t ht
    have hsupp : tsupport (fun x ↦ iteratedDerivWithin i (fun s ↦ f s x) (Icc B.tIn B.τ) t) ⊆
        Metric.closedBall (0 : R2) |ρ| := by
      refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt
      exact hx (hzero f ρ hfz i t ht x (le_trans (le_abs_self ρ) (le_of_lt (not_le.mp hlt))))
    exact (Analysis.cnorm_lt_top (hsm.of_le (by exact_mod_cast le_top))
      ((isCompact_closedBall (0 : R2) |ρ|).of_isClosed_subset (isClosed_tsupport _) hsupp)).ne
  have hOmz : ∀ s ∈ Icc B.tIn B.τ, ∀ x, 2 * g.R₀ + 1 ≤ ‖x‖ → B.Om s x = 0 := by
    intro s hs x hx
    refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
    have := hGl.omSupp s hs h
    rw [Metric.mem_closedBall, dist_zero_right] at this; linarith
  let A : ℕ → ℕ → ℝ → ℝ := fun i k t ↦ if k ≤ kTop then Cψ * L ^ i else
    (Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ ψ s x) (Icc B.tIn B.τ) t)).toReal
  let A' : ℕ → ℕ → ℝ → ℝ := fun i k t ↦ if k ≤ kTop then K.P ^ (kTop + 1) * L ^ i else
    (Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ B.Om s x) (Icc B.tIn B.τ) t)).toReal
  have hA0 : ∀ i k t, 0 ≤ A i k t := fun i k t ↦ by positivity
  have hA'0 : ∀ i k t, 0 ≤ A' i k t := fun i k t ↦ by positivity
  have hAψ : ∀ i ≤ j, ∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ ψ s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (A i k t) := by
    intro i hi k t ht
    simp only [A]; split_ifs with hk'
    · exact hψrow i hi t ht k hk'
    · rw [ENNReal.ofReal_toReal (hcs ψ ρψ hψ hψsupp i t ht k)]
  have hAΩ : ∀ i ≤ j, ∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ B.Om s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (A' i k t) := by
    intro i hi k t ht
    simp only [A']; split_ifs with hk'
    · refine (hBT.dtOmG i hi t ht k (hk'.trans hk)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : K.P ^ (k + 1) ≤ K.P ^ (kTop + 1) := pow_le_pow_right₀ hP1 (by omega)
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)
    · rw [ENNReal.ofReal_toReal (hcs B.Om (2 * g.R₀ + 1) hOmS hOmz i t ht k)]
  obtain ⟨hE, hrow⟩ := Layer.timeRows_mul_fun hab ψ B.Om hψ hOmS j A A' hA0 hA'0 hAψ hAΩ
  refine ⟨hE, fun n hn t ht k hk' ↦ (hrow n hn k t ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  unfold Layer.rowConv
  have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 2 ^ k * A i k t * A' (n - i) k t ≤
      (n.choose i : ℝ) * (2 ^ kTop * Cψ * K.P ^ (kTop + 1) * L ^ n) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [A, A', ite_eq_left hk']
    have h2 : (2 : ℝ) ^ k ≤ 2 ^ kTop := pow_le_pow_right₀ (by norm_num) hk'
    have hLn : L ^ i * L ^ (n - i) = L ^ n := by rw [← pow_add, Nat.add_sub_cancel' hin]
    have hc0 : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
    calc (n.choose i : ℝ) * 2 ^ k * (Cψ * L ^ i) * (K.P ^ (kTop + 1) * L ^ (n - i))
        = (n.choose i : ℝ) * (2 ^ k * Cψ * K.P ^ (kTop + 1) * (L ^ i * L ^ (n - i))) := by ring
      _ ≤ (n.choose i : ℝ) * (2 ^ kTop * Cψ * K.P ^ (kTop + 1) * L ^ n) := by
          rw [hLn]
          exact mul_le_mul_of_nonneg_left (by gcongr) hc0
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 2 ^ k * A i k t * A' (n - i) k t
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 ^ kTop * Cψ * K.P ^ (kTop + 1) * L ^ n) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) *
        (2 ^ kTop * Cψ * K.P ^ (kTop + 1) * L ^ n) := by rw [Finset.sum_mul]
    _ = 2 ^ n * 2 ^ kTop * Cψ * K.P ^ (kTop + 1) * L ^ n := by
        have : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [this]; ring

/-- Time rows of a Taylor remainder: the `n`-th time derivative of `f - T_Mβ f` has derivatives on
the ball of radius `2 r` at most `CT A n (2 r) ^ Mβ (2 r)^-|v|`. -/
private theorem time_rates_force_good_brace_ring_s_for_3_aux_tayRem (Mβ : ℕ) : ∃ CT : ℝ, 0 ≤ CT ∧
    ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc a b) f →
    ∀ (jm : ℕ) (A : ℕ → ℝ), (∀ n, 0 ≤ A n) →
    (∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ k ≤ Mβ + 1,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal (A n)) →
    ∀ (r : ℝ), 0 < r → 2 * r ≤ 1 →
      Layer.EnvSmooth (Icc a b) (fun s x ↦ f s x - Analysis.taylorTrunc Mβ (f s) x) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b,
        (fun x ↦ iteratedDerivWithin n (fun s ↦
          f s x - Analysis.taylorTrunc Mβ (f s) x) (Icc a b) t) =
          (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t -
            Analysis.taylorTrunc Mβ (fun y ↦ iteratedDerivWithin n (fun s ↦ f s y) (Icc a b) t) x) ∧
        ∀ v : List (Fin 2), v.length ≤ Mβ → ∀ y ∈ Metric.ball (0 : R2) (2 * r),
          |iteratedPartialDeriv v (fun x ↦
              iteratedDerivWithin n (fun s ↦ f s x - Analysis.taylorTrunc Mβ (f s) x)
                (Icc a b) t) y| ≤
            CT * A n * (2 * r) ^ Mβ * ((2 * r)⁻¹) ^ v.length := by
  obtain ⟨C, hC0, hC⟩ := Layer.taylor_rem_ball Mβ
  refine ⟨C, hC0, ?_⟩
  intro a b hab f hf jm A hA0 hA r hr hr1
  obtain ⟨hPs, hPcomm⟩ := Layer.timeRows_rowTh_taylor_aux_tayComm hab f hf Mβ
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨hf.sub hPs, ?_⟩
  intro n hn t ht
  have hcomm :
      (fun x ↦ iteratedDerivWithin n (fun s ↦
        f s x - Analysis.taylorTrunc Mβ (f s) x) (Icc a b) t) =
      (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t -
        Analysis.taylorTrunc Mβ (fun y ↦ iteratedDerivWithin n (fun s ↦ f s y) (Icc a b) t) x) := by
    funext x
    have hfx : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ f s x) (Icc a b) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab f hf x) t ht).of_le (by exact_mod_cast le_top)
    have hPx : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ Analysis.taylorTrunc Mβ (f s) x) (Icc a b) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab _ hPs x) t ht).of_le (by exact_mod_cast le_top)
    have e : (fun s ↦ f s x - Analysis.taylorTrunc Mβ (f s) x) =
        (fun s ↦ f s x) - (fun s ↦ Analysis.taylorTrunc Mβ (f s) x) := rfl
    rw [e, iteratedDerivWithin_sub ht hU hfx hPx, hPcomm n t ht x]
  refine ⟨hcomm, ?_⟩
  intro v hv y hy
  rw [hcomm]
  set gn : R2 → ℝ := fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t with hgn
  have hgs : ContDiff ℝ ∞ gn := Layer.timeRows_mul_fun_aux_xsmooth hab f hf n t ht
  have hgb : ∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k gn ≤ ENNReal.ofReal (A n) :=
    fun k hk ↦
    le_trans ((Analysis.cnormOn_mono_set (subset_univ _) k gn).trans
      (Analysis.cnormOn_univ k gn).le)
      (hA n hn t ht k hk)
  have hy1 : ‖y‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hy; linarith
  have hy2 : ‖y‖ ≤ 2 * r := by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le
  have h1 := hC gn (A n) (hA0 n) hgs hgb v (by omega) y hy1
  refine h1.trans ?_
  have h2r : 0 < 2 * r := by linarith
  have hpow : ‖y‖ ^ (Mβ + 1 - v.length) ≤ (2 * r) ^ Mβ * ((2 * r)⁻¹) ^ v.length := by
    calc ‖y‖ ^ (Mβ + 1 - v.length) ≤
          (2 * r) ^ (Mβ + 1 - v.length) := pow_le_pow_left₀ (norm_nonneg _) hy2 _
      _ ≤ (2 * r) ^ (Mβ - v.length) := by
          rw [show Mβ + 1 - v.length = (Mβ - v.length) + 1 by omega, pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg h2r.le _) hr1
      _ = (2 * r) ^ Mβ * ((2 * r)⁻¹) ^ v.length := by
          rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ h2r.ne'), ← pow_add,
              Nat.sub_add_cancel hv]
  calc C * A n * ‖y‖ ^ (Mβ + 1 - v.length) ≤ C * A n * ((2 * r) ^ Mβ * ((2 * r)⁻¹) ^ v.length) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hC0 (hA0 n))
    _ = _ := by ring

set_option maxHeartbeats 800000 in
-- 231975 heartbeats: 14 `positivity`, 12 `linarith`; 260-line proof, 32-line statement
/-- Time rows of the companion term `vMf_r (Ω / r - P_M(Ω / r))` of the vorticity brace, with the
bound `K₀ Cu (log N) ^ (Cu + e₀) (L + b σ) ^ j' N ^ (-3)`. -/
private theorem time_rates_force_good_brace_ring_s_for_3_aux_companion (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr K₀ e₀ : ℝ, 0 ≤ K₀ ∧ 0 ≤ e₀ ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → S4GlobalHypRing B p K →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → j ≤ p.m0 →
      ∀ (bbar : ℝ), 0 ≤ bbar → ∀ (jp : ℕ), 1 ≤ jp → jp ≤ p.M → ∀ (Cu : ℝ), 1 ≤ Cu →
      Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
        Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1) →
      (∀ t ∈ Icc B.tIn B.τ, tsupport (fun x ↦
        Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) t x 1) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell)) →
      (∀ n ≤ j + 1, ∀ k ≤ p.m0 + 2, ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦
          Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1)
          (Icc B.tIn B.τ) t) ≤ ENNReal.ofReal (Cu * Real.log p.N ^ Cu * (L + bbar * B.sigma κ) ^ n *
            p.N ^ (p.β + k + n))) →
      Layer.EnvSmooth (Icc B.tIn B.τ) B.Om →
      Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
        Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1 *
          (B.Om s x / B.rad s x - B.PMOmOverR p.M s x)) ∧
      (∀ t ∈ Icc B.tIn B.τ, ∀ n : ℕ, tsupport (fun x ↦ iteratedDerivWithin n
          (fun s ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1 *
            (B.Om s x / B.rad s x - B.PMOmOverR p.M s x))
          (Icc B.tIn B.τ) t) ⊆ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell))) ∧
      ∀ j' ≤ j, ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm (p.m0 - j') (fun x ↦ iteratedDerivWithin j'
          (fun s ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1 *
            (B.Om s x / B.rad s x - B.PMOmOverR p.M s x))
          (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (K₀ * Cu * Real.log p.N ^ (Cu + e₀) * (L + bbar * B.sigma κ) ^
            j' * p.N ^ (-(3 : ℝ))) := by
  classical
  by_cases hβc : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 0, 0, le_rfl, le_rfl, fun p hp _ ↦ absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβc⟩
  obtain ⟨hβ0, hβ80⟩ := hβc
  obtain ⟨m0β, hm0β⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  have hexpo := Layer.beta_add_two_m0_sub_le β hβ0 hβ80 m0β Mβ hm0β hMβ
  choose χf Cψf hψ using fun jm : ℕ ↦ time_rates_force_good_brace_ring_s_for_3_aux_psi g jm (Mβ + 1)
  obtain ⟨CT, hCT0, hREM⟩ := time_rates_force_good_brace_ring_s_for_3_aux_tayRem Mβ
  obtain ⟨CψS, hCψS⟩ : ∃ x : ℝ, x = ∑ jm ∈ Finset.range (m0β + 1), Cψf jm := ⟨_, rfl⟩
  have hCψ0 : ∀ jm, 0 ≤ Cψf jm := fun jm ↦ (hψ jm).1
  have hCψS0 : 0 ≤ CψS := by rw [hCψS]; exact Finset.sum_nonneg fun i _ ↦ hCψ0 i
  have hCψle : ∀ jm ≤ m0β, Cψf jm ≤ CψS := fun jm hjm ↦ by
    rw [hCψS]; exact Finset.single_le_sum (fun i _ ↦ hCψ0 i) (Finset.mem_range.2 (by omega))
  obtain ⟨CT', hCT'⟩ : ∃ x : ℝ, x = CT * 2 ^ m0β * 2 ^ (Mβ + 1) * CψS := ⟨_, rfl⟩
  have hCT'0 : 0 ≤ CT' := by rw [hCT']; positivity
  obtain ⟨K₀, hK₀⟩ : ∃ x : ℝ, x = 4 * 2 ^ m0β * 2 ^ Mβ * CT' := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  obtain ⟨e₀, he₀⟩ : ∃ x : ℝ, x = |Cg| * ((2 * Mβ + 3 : ℕ) : ℝ) := ⟨_, rfl⟩
  have he₀0 : 0 ≤ e₀ := by rw [he₀]; positivity
  obtain ⟨N₃, hN₃⟩ := Layer.polylog_absorb (2 * (8 * g.R₀⁻¹ + 1)) Cg (2 * β) (by linarith)
  refine ⟨max N₃ (Real.exp 1), K₀, e₀, hK₀0, he₀0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH _ hGl j L hBT _ hjm bbar hbbar jp _ _ Cu hCu1 hUs
      hUsupp hUrow hOmS
  have hpN3 : N₃ ≤ p.N := (le_max_left _ _).trans hpN
  have hG := hH.gauge
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hm0p : p.m0 = m0β := by rw [hm0β]; change Nat.floor (1 / (8 * p.β)) - 10 = _; rw [hpβ]
  have hMp : p.M = Mβ := by rw [hMβ]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  have hP1 : 1 ≤ K.P := K.P_one
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  set L' : ℝ := L + bbar * B.sigma κ
  have hLL' : L ≤ L' := le_add_of_nonneg_right (mul_nonneg hbbar hσ0)
  have hL'1 : 1 ≤ L' := hL1.trans hLL'
  have hg1 : 1 ≤ p.gauge Cg := le_trans hG.Aflat.1 hG.Aflat.2
  have hgL : p.gauge Cg ≤ Real.log p.N ^ |Cg| :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self Cg)
  have hph := hH.phase B.tIn (left_mem_Icc.2 hab.le)
  have hγ1 : 1 ≤ p.gammaStar := hph.one_le_γ
  have hr0 : 0 < p.gammaStar * p.ell := hph.ℓ'_pos
  have hrdef : p.gammaStar * p.ell = p.gammaStar * p.N ^ (-(2 * p.β)) := rfl
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hγg' : p.gammaStar ≤ Real.log p.N ^ Cg := hG.gammaStar
  have hsmall : 2 * (8 * g.R₀⁻¹ + 1) * (p.gammaStar * p.ell) ≤ 1 := by
    have h1 := hN₃ p.N hpN3
    rw [← hpβ] at h1
    have h3 : p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) = 1 := by rw [← Real.rpow_add hNpos]; simp
    have hc0 : 0 ≤ 2 * (8 * g.R₀⁻¹ + 1) := by have := g.R₀_pos; positivity
    calc 2 * (8 * g.R₀⁻¹ + 1) * (p.gammaStar * p.ell) = (2 * (8 * g.R₀⁻¹ + 1) * p.gammaStar) * p.N ^
          (-(2 * p.β)) := by
          grind
      _ ≤ (2 * (8 * g.R₀⁻¹ + 1) * Real.log p.N ^ Cg) * p.N ^ (-(2 * p.β)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγg' hc0)
            (Real.rpow_nonneg hNpos.le _)
      _ ≤ p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
      _ = 1 := h3
  have hR := g.R₀_pos
  have h2r : 2 * (p.gammaStar * p.ell) ≤ 1 := by
    have : 2 * (p.gammaStar * p.ell) ≤ 2 * (8 * g.R₀⁻¹ + 1) * (p.gammaStar * p.ell) := by
      have : 0 ≤ 8 * g.R₀⁻¹ := by positivity
      nlinarith
    linarith
  have hrR : p.gammaStar * p.ell ≤ g.R₀ / 8 := by
    have h1 : 2 * (8 * g.R₀⁻¹) * (p.gammaStar * p.ell) ≤ 1 := by linarith
    rw [show 2 * (8 * g.R₀⁻¹) * (p.gammaStar * p.ell) =
        (p.gammaStar * p.ell) * 16 / g.R₀ by ring] at h1
    rw [div_le_iff₀ hR] at h1
    linarith
  have hrΛ : (2 * (p.gammaStar * p.ell))⁻¹ ≤ p.N := by
    rw [inv_le_comm₀ (by positivity) hNpos]
    have h1 : p.N⁻¹ = p.N ^ (-(1 : ℝ)) := (Real.rpow_neg_one p.N).symm
    have h2 : p.N ^ (-(1 : ℝ)) ≤ p.N ^ (-(2 * p.β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_le])
    rw [h1]
    calc p.N ^ (-(1 : ℝ)) ≤ 1 * p.N ^ (-(2 * p.β)) := by rw [one_mul]; exact h2
      _ ≤ (2 * p.gammaStar) * p.N ^ (-(2 * p.β)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hγ1]) (Real.rpow_nonneg hNpos.le _)
      _ = 2 * (p.gammaStar * p.ell) := by rw [hrdef]; ring
  have hmM : p.m0 ≤ p.M := by
    have h1 : (2 : ℝ) * m0β ≤ 2 * β * Mβ := by linarith only [hexpo, hβ0]
    have h2 : (m0β : ℝ) ≤ Mβ := by nlinarith only [h1, hβ0, hβ80, Nat.cast_nonneg (α := ℝ) Mβ]
    have h3 : m0β ≤ Mβ := by exact_mod_cast h2
    rw [hm0p, hMp]; exact h3
  have hMbig : Mβ + 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by
    rw [hMp]; nlinarith only [Nat.zero_le Mβ, Nat.zero_le p.m0]
  obtain ⟨-, _, hχ1, hχsupp, hψj⟩ := hψ j
  obtain ⟨hψE, hψrow⟩ := hψj p K L hwf hBT hL1 hPL
  have hψz : ∀ s ∈ Icc B.tIn B.τ, ∀ x, g.R₀ / 4 ≤ ‖x‖ → χf j x * (B.rad s x)⁻¹ = 0 := by
    intro s _ x hx
    have : χf j x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
      have := hχsupp h; rw [Metric.mem_ball, dist_zero_right] at this; linarith
    rw [this, zero_mul]
  obtain ⟨hfE, hfrow⟩ := time_rates_force_good_brace_ring_s_for_3_aux_ftil hwf hBT hGl
      (Mβ + 1) hMbig hL1
    (fun s x ↦ χf j x * (B.rad s x)⁻¹) hψE (g.R₀ / 4) hψz (Cψf j) (hCψ0 j) hψrow hOmS
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ → ℝ, A = fun n ↦
      2 ^ n * 2 ^ (Mβ + 1) * Cψf j * K.P ^ (Mβ + 1 + 1) * L ^ n := ⟨_, rfl⟩
  have hA0 : ∀ n, 0 ≤ A n := fun n ↦ by rw [hAdef]; have := hCψ0 j; positivity
  have hfrows : ∀ n ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ Mβ + 1,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦
        χf j x * (B.rad s x)⁻¹ * B.Om s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (A n) := fun n hn t ht k hk ↦ by rw [hAdef]; exact hfrow n hn t ht k hk
  have hW := hREM hab (fun s x ↦ χf j x * (B.rad s x)⁻¹ * B.Om s x) hfE j A hA0 hfrows
      (p.gammaStar * p.ell) hr0 h2r
  obtain ⟨hWE, hWrow⟩ := hW
  have hTay : ∀ s ∈ Icc B.tIn B.τ,
      Analysis.taylorTrunc Mβ (fun x ↦ χf j x * (B.rad s x)⁻¹ * B.Om s x) =
      B.PMOmOverR p.M s := by
    intro s _
    change Analysis.taylorTrunc Mβ (fun x ↦ χf j x * (B.rad s x)⁻¹ * B.Om s x) =
        Analysis.taylorTrunc p.M (fun x ↦ B.Om s x / B.rad s x)
    rw [hMp]
    refine taylorTrunc_congr_of_eventuallyEq Mβ ?_
    have hmem : Metric.ball (0 : R2) (g.R₀ / 8) ∈ 𝓝 (0 : R2) :=
      Metric.ball_mem_nhds 0 (by positivity)
    exact Filter.eventually_of_mem hmem fun y hy ↦ by
      change χf j y * (B.rad s y)⁻¹ * B.Om s y = B.Om s y / B.rad s y
      rw [hχ1 y (Metric.ball_subset_closedBall hy), one_mul, div_eq_mul_inv, mul_comm]
  have hEq : ∀ s ∈ Icc B.tIn B.τ, ∀ x,
      Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1 *
        (B.Om s x / B.rad s x - B.PMOmOverR p.M s x) =
      Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1 *
          (χf j x * (B.rad s x)⁻¹ * B.Om s x - Analysis.taylorTrunc Mβ (fun y ↦
            χf j y * (B.rad s y)⁻¹ * B.Om s y) x) +
        Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1 * 0 := by
    intro s hs x
    rw [mul_zero, add_zero, hTay s hs]
    by_cases hx : x ∈ Metric.ball (0 : R2) (p.gammaStar * p.ell)
    · have hx' : x ∈ Metric.closedBall (0 : R2) (g.R₀ / 8) := by
        rw [Metric.mem_closedBall, dist_zero_right];
            rw [Metric.mem_ball, dist_zero_right] at hx; linarith
      rw [hχ1 x hx', one_mul, div_eq_mul_inv, mul_comm (B.Om s x)]
    · have h0 : Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun x ↦
          Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1)
          fun h ↦ hx (hUsupp s hs h)
      rw [h0, zero_mul, zero_mul]
  have hzeroE : Layer.EnvSmooth (Icc B.tIn B.τ) (fun _ _ ↦ (0 : ℝ)) := contDiffOn_const
  have hslotGen : ∀ m ≤ p.m0,
      Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
        Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1 *
            (χf j x * (B.rad s x)⁻¹ * B.Om s x - Analysis.taylorTrunc Mβ (fun y ↦
              χf j y * (B.rad s y)⁻¹ * B.Om s y) x) +
          Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1 * 0) ∧
      (∀ t ∈ Icc B.tIn B.τ, ∀ n, tsupport (fun x ↦ iteratedDerivWithin n (fun s ↦
        Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1 *
            (χf j x * (B.rad s x)⁻¹ * B.Om s x - Analysis.taylorTrunc Mβ (fun y ↦
              χf j y * (B.rad s y)⁻¹ * B.Om s y) x) +
          Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1 * 0) (Icc B.tIn B.τ) t) ⊆
        Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell))) ∧
      ∀ j' ≤ j, ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm m (fun x ↦ iteratedDerivWithin j' (fun s ↦
          Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1 *
              (χf j x * (B.rad s x)⁻¹ * B.Om s x - Analysis.taylorTrunc Mβ (fun y ↦
                χf j y * (B.rad s y)⁻¹ * B.Om s y) x) +
            Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1 * 0) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (2 ^ m * ((2 * (p.gammaStar * p.ell)) ^ Mβ * p.N ^ m) *
            (2 * ∑ n ∈ Finset.range (j' + 1), (j'.choose n : ℝ) *
              (Cu * Real.log p.N ^ Cu * L' ^ n * p.N ^ (p.β + m + n) * (CT * A (j' - n))))) := by
    intro m hm
    have h := Layer.time_rates_force_good_brace_aux_slot hab
      (fun _ s x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1)
      (fun i s x ↦ if i = 0 then χf j x * (B.rad s x)⁻¹ * B.Om s x -
          Analysis.taylorTrunc Mβ (fun y ↦ χf j y * (B.rad s y)⁻¹ * B.Om s y) x else 0)
      (p.gammaStar * p.ell) hr0 j m Mβ (by rw [← hMp]; exact hm.trans hmM)
      (fun n ↦ Cu * Real.log p.N ^ Cu * L' ^ n * p.N ^ (p.β + m + n)) (fun n ↦ CT * A n)
      (fun n ↦ by positivity) (fun n ↦ mul_nonneg hCT0 (hA0 n)) p.N hN1 hrΛ
      (fun _ ↦ hUs) (fun i ↦ by
        fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte] <;>
            [exact hWE; exact hzeroE])
      (fun _ ↦ hUsupp)
      (fun _ n hn s hs ↦ hUrow n (by omega) m (by omega) s hs)
      (fun i n hn s hs v hv y hy ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
          exact (hWrow n hn s hs).2 v hv y hy
        · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
          have hz : iteratedPartialDeriv v (fun _ ↦
              iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℝ)) (Icc B.tIn B.τ) s) y = 0 := by
            have : (fun _ : R2 ↦ iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℝ)) (Icc B.tIn B.τ) s) =
                fun _ ↦ 0 := by
              norm_num
            rw [this]; exact iteratedPartialDeriv_eq_zero_of_eventuallyEq
                (Filter.Eventually.of_forall fun _ ↦ rfl) v
          rw [hz, abs_zero]; exact mul_nonneg
              (mul_nonneg (mul_nonneg hCT0 (hA0 _)) (pow_nonneg (by positivity) _))
            (pow_nonneg (inv_nonneg.2 (by positivity)) _))
    simpa only [Fin.isValue, ↓reduceIte, one_ne_zero] using h
  have hder : ∀ t ∈ Icc B.tIn B.τ, ∀ n,
      (fun x ↦ iteratedDerivWithin n (fun s ↦
        Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1 *
          (B.Om s x / B.rad s x - B.PMOmOverR p.M s x)) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin n (fun s ↦
        Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1 *
            (χf j x * (B.rad s x)⁻¹ * B.Om s x - Analysis.taylorTrunc Mβ (fun y ↦
              χf j y * (B.rad s y)⁻¹ * B.Om s y) x) +
          Def46r.vMf B R p.N ((pieceFam Pr p R Nprev jp) jp) s x 1 * 0) (Icc B.tIn B.τ) t := by
    intro t ht n; funext x
    exact iteratedDerivWithin_congr (fun s hs ↦ (hEq s hs x)) ht
  obtain ⟨hE0, hS0, -⟩ := hslotGen 0 (Nat.zero_le _)
  refine ⟨hE0.congr fun z hz ↦ (hEq z.1 hz.1 z.2), fun t ht n ↦ by
    rw [hder t ht n]; exact hS0 t ht n, ?_⟩
  intro j' hj' t ht
  have hj'm : j' ≤ p.m0 := hj'.trans hjm
  obtain ⟨-, -, hRow⟩ := hslotGen (p.m0 - j') (Nat.sub_le _ _)
  rw [hder t ht j']
  refine (hRow j' hj' t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  have hKT : ∀ n ≤ j', CT * A n ≤ CT' * (2 * K.P ^ (Mβ + 3) * L' ^ n) := by
    intro n hn
    rw [hAdef, hCT']
    have h2 : (2 : ℝ) ^ n ≤ 2 ^ m0β := pow_le_pow_right₀ (by norm_num) (by omega)
    have hC : Cψf j ≤ CψS := hCψle j (by omega)
    have hP : K.P ^ (Mβ + 1 + 1) ≤ K.P ^ (Mβ + 3) := pow_le_pow_right₀ hP1 (by omega)
    have hLn : L ^ n ≤ L' ^ n := pow_le_pow_left₀ (by linarith) hLL' n
    have h0 : 0 ≤ L ^ n := pow_nonneg (by linarith) _
    calc CT * (2 ^ n * 2 ^ (Mβ + 1) * Cψf j * K.P ^ (Mβ + 1 + 1) * L ^ n)
        ≤ CT * (2 ^ m0β * 2 ^ (Mβ + 1) * CψS * K.P ^ (Mβ + 3) * L' ^ n) := by
          have hCj := hCψ0 j
          apply mul_le_mul_of_nonneg_left _ hCT0; gcongr
      _ ≤ CT * 2 ^ m0β * 2 ^ (Mβ + 1) * CψS * (2 * K.P ^ (Mβ + 3) * L' ^ n) := by
          have : 0 ≤ CT * 2 ^ m0β * 2 ^ (Mβ + 1) * CψS * (K.P ^ (Mβ + 3) * L' ^ n) := by positivity
          nlinarith
  have hsum : 2 ^ (p.m0 - j') * ((2 * (p.gammaStar * p.ell)) ^ Mβ * p.N ^ (p.m0 - j')) *
      (2 * ∑ n ∈ Finset.range (j' + 1), (j'.choose n : ℝ) *
        (Cu * Real.log p.N ^ Cu * L' ^ n * p.N ^ (p.β + ↑(p.m0 - j') + ↑n) * (CT * A (j' - n)))) ≤
      2 ^ (p.m0 - j') * ((2 * (p.gammaStar * p.ell)) ^ Mβ * p.N ^ (p.m0 - j')) *
      (2 * ∑ n ∈ Finset.range (j' + 1), (j'.choose n : ℝ) *
        (Cu * Real.log p.N ^ Cu * L' ^ n * p.N ^ (p.β + ↑(p.m0 - j') + ↑n) *
          (CT' * (2 * K.P ^ (Mβ + 3) * L' ^ (j' - n))))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have h0 : 0 ≤ (j'.choose n : ℝ) *
        (Cu * Real.log p.N ^ Cu * L' ^ n * p.N ^ (p.β + ↑(p.m0 - j') + ↑n)) := by
      positivity
    calc (j'.choose n : ℝ) * (Cu * Real.log p.N ^ Cu * L' ^ n * p.N ^
        (p.β + ↑(p.m0 - j') + ↑n) * (CT * A (j' - n)))
        = (j'.choose n : ℝ) * (Cu * Real.log p.N ^ Cu * L' ^ n * p.N ^ (p.β + ↑(p.m0 - j') + ↑n)) *
          (CT * A (j' - n)) := by ring
      _ ≤ (j'.choose n : ℝ) * (Cu * Real.log p.N ^ Cu * L' ^ n * p.N ^ (p.β + ↑(p.m0 - j') + ↑n)) *
            (CT' * (2 * K.P ^ (Mβ + 3) * L' ^ (j' - n))) :=
              mul_le_mul_of_nonneg_left (hKT (j' - n) (Nat.sub_le _ _)) h0
      _ = _ := by ring
  have hfin := Layer.time_rates_force_good_brace_aux_final (Cg := Cg) (m := p.m0 - j') (j' := j')
      (m0 := p.m0) (Mβ := Mβ)
    (L := L') hN1 hlog hL'1 hgL hγ1 hγg hP1 hG.P hrdef (Nat.sub_add_cancel hj'm) hCu1 hCT'0
    (by rw [hm0p, hpβ]; exact hexpo)
  refine hsum.trans (hfin.trans (le_of_eq ?_))
  rw [hK₀, he₀, hm0p, Real.rpow_add (lt_of_lt_of_le one_pos hlog)]
  ring

/-- Advection is linear in the advected function. -/
private theorem time_rates_force_good_brace_ring_s_for_3_aux_advect_sub (v : R2 → R2)
    {f h : R2 → ℝ} {x : R2}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    advect v (fun y ↦ f y - h y) x = advect v f x - advect v h x := by
  unfold advect pd
  rw [fderiv_fun_sub hf hh]
  simp only [sub_apply]
  ring

/-- Decomposition of the time derivatives of the swirl brace into advection of the background swirl
by the velocity error plus advection of the swirl Taylor remainder by the model velocity. -/
private theorem time_rates_force_good_brace_ring_s_for_3_aux_decompG {g : RingGeom}
    (Kop : (R2 → ℝ) → R2 → R2) {p : Layer.LayerParams}
    {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Z : ℕ → Layer.Pres2) (jp : ℕ)
    (u : ℝ → R2 → R2) (R₁ : ℝ)
    (hu : ∀ s ∈ Icc B.tIn B.τ, ∀ y : R2, ‖y‖ ≤ R₁ → ∀ c : Fin 2,
      u s y c = (Def46r.vEx B Kop R p.N (Z jp) s y - Def46r.vMf B R p.N (Z jp) s y) c)
    (hTh : ∀ s ∈ Icc B.tIn B.τ, tsupport (B.Th s) ⊆ Metric.closedBall (0 : R2) R₁)
    (hThd : ∀ s ∈ Icc B.tIn B.τ, Differentiable ℝ (B.Th s))
    (hPd : ∀ s ∈ Icc B.tIn B.τ, Differentiable ℝ (B.PMTh p.M s))
    (hLs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ advect (u s) (B.Th s) x))
    (hTs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      advect (Def46r.vMf B R p.N (Z jp) s) (fun y ↦ B.Th s y - B.PMTh p.M s y) x))
    (hab : B.tIn < B.τ) (j' : ℕ) {t : ℝ} (ht : t ∈ Icc B.tIn B.τ) (x : R2) :
    iteratedDerivWithin j' (fun s ↦ Def46r.FgG_brace B Kop R p.N Z jp s x) (Icc B.tIn B.τ) t =
      iteratedDerivWithin j' (fun s ↦ advect (u s) (B.Th s) x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin j' (fun s ↦
          advect (Def46r.vMf B R p.N (Z jp) s) (fun y ↦ B.Th s y - B.PMTh p.M s y) x)
          (Icc B.tIn B.τ) t := by
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hpt : ∀ s ∈ Icc B.tIn B.τ, Def46r.FgG_brace B Kop R p.N Z jp s x =
      advect (u s) (B.Th s) x + advect (Def46r.vMf B R p.N (Z jp) s) (fun y ↦
        B.Th s y - B.PMTh p.M s y) x := by
    intro s hs
    unfold Def46r.FgG_brace
    rw [time_rates_force_good_brace_ring_s_for_3_aux_advect_sub _ ((hThd s hs) x) ((hPd s hs) x)]
    by_cases hx : ‖x‖ ≤ R₁
    · have h0 := hu s hs x hx 0
      have h1 := hu s hs x hx 1
      unfold advect
      rw [h0, h1, PiLp.sub_apply, PiLp.sub_apply]
      ring
    · have hx' : x ∉ tsupport (B.Th s) := fun h ↦ hx (by
        have := hTh s hs h; rwa [Metric.mem_closedBall, dist_zero_right] at this)
      have hz : ∀ i, pd i (B.Th s) x = 0 :=
        fun i ↦ PDE.partialDeriv_eq_zero_of_notMem_tsupport i hx'
      unfold advect
      rw [hz 0, hz 1]
      ring
  rw [iteratedDerivWithin_congr hpt ht]
  have h1 : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ advect (u s) (B.Th s) x) (Icc B.tIn B.τ) t :=
    ((Layer.timeRows_mul_fun_aux_tslice hab _ hLs x) t ht).of_le (by exact_mod_cast le_top)
  have h2 : ContDiffWithinAt ℝ (j' : ℕ)
      (fun s ↦ advect (Def46r.vMf B R p.N (Z jp) s) (fun y ↦ B.Th s y - B.PMTh p.M s y) x)
        (Icc B.tIn B.τ) t :=
    ((Layer.timeRows_mul_fun_aux_tslice hab _ hTs x) t ht).of_le (by exact_mod_cast le_top)
  exact iteratedDerivWithin_fun_add ht hU h1 h2

/-- The analogous decomposition of the vorticity brace, with the stretching companion term. -/
private theorem time_rates_force_good_brace_ring_s_for_3_aux_decompO {g : RingGeom}
    (Kop : (R2 → ℝ) → R2 → R2) {p : Layer.LayerParams}
    {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Z : ℕ → Layer.Pres2) (jp : ℕ)
    (u : ℝ → R2 → R2) (R₁ : ℝ)
    (hu : ∀ s ∈ Icc B.tIn B.τ, ∀ y : R2, ‖y‖ ≤ R₁ → ∀ c : Fin 2,
      u s y c = (Def46r.vEx B Kop R p.N (Z jp) s y - Def46r.vMf B R p.N (Z jp) s y) c)
    (hOm : ∀ s ∈ Icc B.tIn B.τ, tsupport (B.Om s) ⊆ Metric.closedBall (0 : R2) R₁)
    (hOmd : ∀ s ∈ Icc B.tIn B.τ, Differentiable ℝ (B.Om s))
    (hPd : ∀ s ∈ Icc B.tIn B.τ, Differentiable ℝ (B.PMOm p.M s))
    (hLs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      advect (u s) (B.Om s) x + (-(u s x 1 * (B.rad s x)⁻¹)) * B.Om s x))
    (hTs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      advect (Def46r.vMf B R p.N (Z jp) s) (fun y ↦ B.Om s y - B.PMOm p.M s y) x))
    (hCs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ (Def46r.vMf B R p.N (Z jp) s x) 1 *
      (B.Om s x / B.rad s x - B.PMOmOverR p.M s x)))
    (hab : B.tIn < B.τ) (j' : ℕ) {t : ℝ} (ht : t ∈ Icc B.tIn B.τ) (x : R2) :
    iteratedDerivWithin j' (fun s ↦ Def46r.FgO_brace B Kop R p.N Z jp s x) (Icc B.tIn B.τ) t =
      iteratedDerivWithin j' (fun s ↦
        advect (u s) (B.Om s) x + (-(u s x 1 * (B.rad s x)⁻¹)) * B.Om s x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin j' (fun s ↦
          advect (Def46r.vMf B R p.N (Z jp) s) (fun y ↦ B.Om s y - B.PMOm p.M s y) x)
          (Icc B.tIn B.τ) t -
        iteratedDerivWithin j' (fun s ↦
          (Def46r.vMf B R p.N (Z jp) s x) 1 * (B.Om s x / B.rad s x - B.PMOmOverR p.M s x))
          (Icc B.tIn B.τ) t := by
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hpt : ∀ s ∈ Icc B.tIn B.τ, Def46r.FgO_brace B Kop R p.N Z jp s x =
      (advect (u s) (B.Om s) x + (-(u s x 1 * (B.rad s x)⁻¹)) * B.Om s x) +
        advect (Def46r.vMf B R p.N (Z jp) s) (fun y ↦ B.Om s y - B.PMOm p.M s y) x -
        (Def46r.vMf B R p.N (Z jp) s x) 1 * (B.Om s x / B.rad s x - B.PMOmOverR p.M s x) := by
    intro s hs
    unfold Def46r.FgO_brace
    rw [time_rates_force_good_brace_ring_s_for_3_aux_advect_sub _ ((hOmd s hs) x) ((hPd s hs) x)]
    by_cases hx : ‖x‖ ≤ R₁
    · have h0 := hu s hs x hx 0
      have h1 := hu s hs x hx 1
      unfold advect
      rw [h0, h1, PiLp.sub_apply, PiLp.sub_apply, div_eq_mul_inv, div_eq_mul_inv]
      ring
    · have hx' : x ∉ tsupport (B.Om s) := fun h ↦ hx (by
        have := hOm s hs h; rwa [Metric.mem_closedBall, dist_zero_right] at this)
      have hz : ∀ i, pd i (B.Om s) x = 0 :=
        fun i ↦ PDE.partialDeriv_eq_zero_of_notMem_tsupport i hx'
      have hO0 : B.Om s x = 0 := image_eq_zero_of_notMem_tsupport hx'
      unfold advect
      rw [hz 0, hz 1, hO0, div_eq_mul_inv]
      ring
  rw [iteratedDerivWithin_congr hpt ht]
  have h1 : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦
      advect (u s) (B.Om s) x + (-(u s x 1 * (B.rad s x)⁻¹)) * B.Om s x)
      (Icc B.tIn B.τ) t := ((Layer.timeRows_mul_fun_aux_tslice hab _ hLs x) t ht).of_le
        (by exact_mod_cast le_top)
  have h2 : ContDiffWithinAt ℝ (j' : ℕ)
      (fun s ↦ advect (Def46r.vMf B R p.N (Z jp) s) (fun y ↦ B.Om s y - B.PMOm p.M s y) x)
        (Icc B.tIn B.τ) t :=
    ((Layer.timeRows_mul_fun_aux_tslice hab _ hTs x) t ht).of_le (by exact_mod_cast le_top)
  have h3 : ContDiffWithinAt ℝ (j' : ℕ)
      (fun s ↦ (Def46r.vMf B R p.N (Z jp) s x) 1 * (B.Om s x / B.rad s x - B.PMOmOverR p.M s x))
        (Icc B.tIn B.τ) t :=
    ((Layer.timeRows_mul_fun_aux_tslice hab _ hCs x) t ht).of_le (by exact_mod_cast le_top)
  have e : (fun s ↦ (advect (u s) (B.Om s) x + (-(u s x 1 * (B.rad s x)⁻¹)) * B.Om s x) +
        advect (Def46r.vMf B R p.N (Z jp) s) (fun y ↦ B.Om s y - B.PMOm p.M s y) x -
        (Def46r.vMf B R p.N (Z jp) s x) 1 * (B.Om s x / B.rad s x - B.PMOmOverR p.M s x)) =
      ((fun s ↦ advect (u s) (B.Om s) x + (-(u s x 1 * (B.rad s x)⁻¹)) * B.Om s x) +
        (fun s ↦ advect (Def46r.vMf B R p.N (Z jp) s) (fun y ↦ B.Om s y - B.PMOm p.M s y) x)) -
        (fun s ↦ (Def46r.vMf B R p.N (Z jp) s x) 1 *
          (B.Om s x / B.rad s x - B.PMOmOverR p.M s x)) := rfl
  have h12 : ContDiffWithinAt ℝ (j' : ℕ)
      ((fun s ↦ advect (u s) (B.Om s) x + (-(u s x 1 * (B.rad s x)⁻¹)) * B.Om s x) +
        (fun s ↦ advect (Def46r.vMf B R p.N (Z jp) s) (fun y ↦ B.Om s y - B.PMOm p.M s y) x)) (Icc
          B.tIn B.τ) t := h1.add h2
  rw [e, iteratedDerivWithin_sub ht hU h12 h3, iteratedDerivWithin_add ht hU h1 h2]

/-- The swirl brace decomposition with the velocity error written in components. -/
theorem time_rates_force_good_brace_ring_s_for_3_aux_decompG' {g : RingGeom}
    (Kop : (R2 → ℝ) → R2 → R2) {p : Layer.LayerParams}
    {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Z : ℕ → Layer.Pres2) (jp : ℕ)
    (Dt0 Dt1 : ℝ → R2 → ℝ) (R₁ : ℝ)
    (h0 : ∀ s ∈ Icc B.tIn B.τ, ∀ y : R2, ‖y‖ ≤ R₁ →
      Dt0 s y = (Def46r.vEx B Kop R p.N (Z jp) s y - Def46r.vMf B R p.N (Z jp) s y) 0)
    (h1 : ∀ s ∈ Icc B.tIn B.τ, ∀ y : R2, ‖y‖ ≤ R₁ →
      Dt1 s y = (Def46r.vEx B Kop R p.N (Z jp) s y - Def46r.vMf B R p.N (Z jp) s y) 1)
    (hTh : ∀ s ∈ Icc B.tIn B.τ, tsupport (B.Th s) ⊆ Metric.closedBall (0 : R2) R₁)
    (hThd : ∀ s ∈ Icc B.tIn B.τ, Differentiable ℝ (B.Th s))
    (hPd : ∀ s ∈ Icc B.tIn B.τ, Differentiable ℝ (B.PMTh p.M s))
    (hLs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      advect (fun y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) (B.Th s) x))
    (hTs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      advect (Def46r.vMf B R p.N (Z jp) s) (fun y ↦ B.Th s y - B.PMTh p.M s y) x))
    (hab : B.tIn < B.τ) (j' : ℕ) {t : ℝ} (ht : t ∈ Icc B.tIn B.τ) (x : R2) :
    iteratedDerivWithin j' (fun s ↦ Def46r.FgG_brace B Kop R p.N Z jp s x) (Icc B.tIn B.τ) t =
      iteratedDerivWithin j' (fun s ↦ advect (fun y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) (B.Th s) x)
        (Icc B.tIn B.τ) t +
        iteratedDerivWithin j' (fun s ↦
          advect (Def46r.vMf B R p.N (Z jp) s) (fun y ↦ B.Th s y - B.PMTh p.M s y) x)
          (Icc B.tIn B.τ) t := by
  refine time_rates_force_good_brace_ring_s_for_3_aux_decompG Kop R Z jp (fun s y ↦
      Dt0 s y • e 0 + Dt1 s y • e 1) R₁
    (fun s hs y hy c ↦ ?_) hTh hThd hPd hLs hTs hab j' ht x
  fin_cases c
  · exact (BoussinesqBlowup.e_comb_apply _ _).1.trans (h0 s hs y hy)
  · exact (BoussinesqBlowup.e_comb_apply _ _).2.trans (h1 s hs y hy)

/-- The vorticity brace decomposition with the velocity error written in components. -/
theorem time_rates_force_good_brace_ring_s_for_3_aux_decompO' {g : RingGeom}
    (Kop : (R2 → ℝ) → R2 → R2) {p : Layer.LayerParams}
    {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Z : ℕ → Layer.Pres2) (jp : ℕ)
    (Dt0 Dt1 : ℝ → R2 → ℝ) (R₁ : ℝ)
    (h0 : ∀ s ∈ Icc B.tIn B.τ, ∀ y : R2, ‖y‖ ≤ R₁ →
      Dt0 s y = (Def46r.vEx B Kop R p.N (Z jp) s y - Def46r.vMf B R p.N (Z jp) s y) 0)
    (h1 : ∀ s ∈ Icc B.tIn B.τ, ∀ y : R2, ‖y‖ ≤ R₁ →
      Dt1 s y = (Def46r.vEx B Kop R p.N (Z jp) s y - Def46r.vMf B R p.N (Z jp) s y) 1)
    (hOm : ∀ s ∈ Icc B.tIn B.τ, tsupport (B.Om s) ⊆ Metric.closedBall (0 : R2) R₁)
    (hOmd : ∀ s ∈ Icc B.tIn B.τ, Differentiable ℝ (B.Om s))
    (hPd : ∀ s ∈ Icc B.tIn B.τ, Differentiable ℝ (B.PMOm p.M s))
    (hLs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      advect (fun y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) (B.Om s) x +
      (-((Dt0 s x • (e 0 : R2) + Dt1 s x • e 1) 1 * (B.rad s x)⁻¹)) * B.Om s x))
    (hTs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      advect (Def46r.vMf B R p.N (Z jp) s) (fun y ↦ B.Om s y - B.PMOm p.M s y) x))
    (hCs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ (Def46r.vMf B R p.N (Z jp) s x) 1 *
      (B.Om s x / B.rad s x - B.PMOmOverR p.M s x)))
    (hab : B.tIn < B.τ) (j' : ℕ) {t : ℝ} (ht : t ∈ Icc B.tIn B.τ) (x : R2) :
    iteratedDerivWithin j' (fun s ↦ Def46r.FgO_brace B Kop R p.N Z jp s x) (Icc B.tIn B.τ) t =
      iteratedDerivWithin j' (fun s ↦ advect (fun y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) (B.Om s) x +
          (-((Dt0 s x • (e 0 : R2) + Dt1 s x • e 1) 1 * (B.rad s x)⁻¹)) *
            B.Om s x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin j' (fun s ↦
          advect (Def46r.vMf B R p.N (Z jp) s) (fun y ↦ B.Om s y - B.PMOm p.M s y) x)
          (Icc B.tIn B.τ) t -
        iteratedDerivWithin j' (fun s ↦
          (Def46r.vMf B R p.N (Z jp) s x) 1 * (B.Om s x / B.rad s x - B.PMOmOverR p.M s x))
          (Icc B.tIn B.τ) t := by
  refine time_rates_force_good_brace_ring_s_for_3_aux_decompO Kop R Z jp (fun s y ↦
      Dt0 s y • e 0 + Dt1 s y • e 1) R₁
    (fun s hs y hy c ↦ ?_) hOm hOmd hPd hLs hTs hCs hab j' ht x
  fin_cases c
  · exact (BoussinesqBlowup.e_comb_apply _ _).1.trans (h0 s hs y hy)
  · exact (BoussinesqBlowup.e_comb_apply _ _).2.trans (h1 s hs y hy)

/-- Time rows of the Taylor side of the vorticity brace for every piece, with the bound
`Kt (log N) ^ et (L + C_b (log N) ^ C_b L σ) ^ j' N ^ (-3)`. -/
theorem time_rates_force_good_brace_ring_s_pot_10_aux_taylorSide (g : RingGeom)
    (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr Kt et : ℝ, 0 ≤ Kt ∧ 0 ≤ et ∧ ∃ Cb : ℕ → ℝ, (∀ n, 1 ≤ Cb n) ∧
      ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → S4GlobalHypRing B p K →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → j ≤ p.m0 →
      ∀ jp, 1 ≤ jp → jp ≤ p.M →
      (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          (Cb j * Real.log p.N ^ Cb j * L) * L ^ a) ∧
      (∀ m : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
        Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s x m) ∧
        (∀ t ∈ Icc B.tIn B.τ, tsupport (fun x ↦
          Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) t x m) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell))) ∧
      (Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
        advect (Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s)
          (fun y ↦ B.Th s y - B.PMTh p.M s y) x) ∧
        (∀ t ∈ Icc B.tIn B.τ, ∀ n, tsupport (fun x ↦ iteratedDerivWithin n (fun s ↦
            advect (Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s) (fun y ↦
              B.Th s y - B.PMTh p.M s y) x)
            (Icc B.tIn B.τ) t) ⊆ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell))) ∧
        ∀ j' ≤ j, ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm (p.m0 - j') (fun x ↦ iteratedDerivWithin j' (fun s ↦
            advect (Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s) (fun y ↦
              B.Th s y - B.PMTh p.M s y) x)
            (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (Kt * Real.log p.N ^ et *
            (L + (Cb j * Real.log p.N ^ Cb j * L) * B.sigma κ) ^ j' * p.N ^ (-3 : ℝ))) ∧
      (Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
        advect (Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s)
          (fun y ↦ B.Om s y - B.PMOm p.M s y) x) ∧
        (∀ t ∈ Icc B.tIn B.τ, ∀ n, tsupport (fun x ↦ iteratedDerivWithin n (fun s ↦
            advect (Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s) (fun y ↦
              B.Om s y - B.PMOm p.M s y) x)
            (Icc B.tIn B.τ) t) ⊆ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell))) ∧
        ∀ j' ≤ j, ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm (p.m0 - j') (fun x ↦ iteratedDerivWithin j' (fun s ↦
            advect (Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s) (fun y ↦
              B.Om s y - B.PMOm p.M s y) x)
            (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (Kt * Real.log p.N ^ et *
            (L + (Cb j * Real.log p.N ^ Cb j * L) * B.sigma κ) ^ j' * p.N ^ (-3 : ℝ))) ∧
      (Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
        Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s x 1 *
          (B.Om s x / B.rad s x - B.PMOmOverR p.M s x)) ∧
        (∀ t ∈ Icc B.tIn B.τ, ∀ n : ℕ, tsupport (fun x ↦ iteratedDerivWithin n
            (fun s ↦ Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s x 1 *
              (B.Om s x / B.rad s x - B.PMOmOverR p.M s x))
            (Icc B.tIn B.τ) t) ⊆ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell))) ∧
        ∀ j' ≤ j, ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm (p.m0 - j') (fun x ↦ iteratedDerivWithin j'
            (fun s ↦ Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s x 1 *
              (B.Om s x / B.rad s x - B.PMOmOverR p.M s x))
            (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (Kt * Real.log p.N ^ et *
            (L + (Cb j * Real.log p.N ^ Cb j * L) * B.sigma κ) ^ j' * p.N ^ (-3 : ℝ))) := by
  obtain ⟨NU, Cu, hCu1, hU⟩ := time_rates_force_good_brace_ring_s_pot_2_auxU_vMfRows g Pr β Cg hCg
  obtain ⟨N1, K₀, e₀, CT, hK₀0, _, hPM⟩ :=
    time_rates_force_good_brace_ring_s_pot_10_aux_PMhalf g Pr β Cg
  obtain ⟨N2, K₀', e₀', hK₀'0, _, hC⟩ :=
    time_rates_force_good_brace_ring_s_for_3_aux_companion g Pr β Cg
  obtain ⟨Cx, Cb, hCxb, hCbmono, N3, hkin⟩ := timeRows_kin_ring g β Cg hCg
  have hCu0 : 0 ≤ Cu := by linarith
  refine ⟨max (max NU N1) (max N2 N3), (K₀ + K₀') * Cu, Cu + |e₀| + |e₀'|, by positivity,
    by have := abs_nonneg e₀; have := abs_nonneg e₀'; linarith, Cb, fun n ↦ (hCxb n).2, ?_⟩
  intro p hpβ hpN κ B R K Nprev hS hA hGl j L hBT hNL hjm jp hjp hjpM
  have hNU : NU ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hN1 : N1 ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hN2 : N2 ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hpN
  have hN3 : N3 ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hpN
  have hG := hS.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  have hL0 : 0 ≤ L := by linarith
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hCbj1 : 1 ≤ Cb j := (hCxb j).2
  have hbbar0 : 0 ≤ Cb j * Real.log p.N ^ Cb j * L := by positivity
  have hamp : ∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
        (Cb j * Real.log p.N ^ Cb j * L) * L ^ a := by
    intro a ha s hs
    have h1 := (hkin p hpβ hN3 R K Nprev hS hA j L hBT).2.2 a ha s hs
    have h2 : Cb a ≤ Cb j := hCbmono a j ha
    have h3 : Real.log p.N ^ Cb a ≤ Real.log p.N ^ Cb j := Real.rpow_le_rpow_of_exponent_le hlog h2
    refine h1.trans ?_
    rw [pow_succ]
    have h4 : 0 ≤ Real.log p.N ^ Cb a := Real.rpow_nonneg hlog0 _
    calc Cb a * Real.log p.N ^ Cb a * (L ^ a * L) =
          (Cb a * Real.log p.N ^ Cb a) * L * L ^ a := by ring
      _ ≤ (Cb j * Real.log p.N ^ Cb j) * L * L ^ a := by
          have : Cb a * Real.log p.N ^ Cb a ≤ Cb j * Real.log p.N ^ Cb j :=
            mul_le_mul h2 h3 h4 (by linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hL0) (pow_nonneg hL0 _)
      _ = (Cb j * Real.log p.N ^ Cb j * L) * L ^ a := by ring
  have hUm := fun m : Fin 2 ↦
      hU p hpβ hNU R K Nprev hS hA j L hBT hNL hjm _ hbbar0 hamp jp hjp hjpM 1 _
    (Or.inl ⟨rfl, rfl⟩) m
  have hUs : ∀ m : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s x m) :=
    fun m ↦ (hUm m).1
  have hUsupp : ∀ m : Fin 2, ∀ t ∈ Icc B.tIn B.τ,
      tsupport (fun x ↦ Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) t x m) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
    fun m ↦ (hUm m).2.1
  have hUrow : ∀ m : Fin 2, ∀ n ≤ j + 1, ∀ k ≤ p.m0 + 2, ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦
        Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s x m) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Cu * Real.log p.N ^ Cu *
          (L + (Cb j * Real.log p.N ^ Cb j * L) * B.sigma κ) ^ n * p.N ^ (p.β + k + n)) :=
    fun m ↦ (hUm m).2.2
  have hX0 : ∀ j' : ℕ, 0 ≤ (L + (Cb j * Real.log p.N ^ Cb j * L) * B.sigma κ) ^ j' * p.N ^
      (-3 : ℝ) := fun j' ↦ by positivity
  have hweak : ∀ {K e : ℝ} (j' : ℕ), 0 ≤ K → K ≤ K₀ + K₀' → e ≤ |e₀| + |e₀'| →
      K * Cu * Real.log p.N ^ (Cu + e) * (L + (Cb j * Real.log p.N ^ Cb j * L) * B.sigma κ) ^ j' *
        p.N ^ (-3 : ℝ) ≤
        (K₀ + K₀') * Cu * Real.log p.N ^ (Cu + |e₀| + |e₀'|) *
          (L + (Cb j * Real.log p.N ^ Cb j * L) * B.sigma κ) ^ j' * p.N ^ (-3 : ℝ) := by
    intro K e j' _ hKK he
    have h1 : Real.log p.N ^ (Cu + e) ≤ Real.log p.N ^ (Cu + |e₀| + |e₀'|) :=
      Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
    have h2 : K * Cu ≤ (K₀ + K₀') * Cu := mul_le_mul_of_nonneg_right hKK hCu0
    have h3 : 0 ≤ Real.log p.N ^ (Cu + e) := Real.rpow_nonneg hlog0 _
    have h4 : K * Cu * Real.log p.N ^ (Cu + e) ≤
        (K₀ + K₀') * Cu * Real.log p.N ^ (Cu + |e₀| + |e₀'|) :=
      mul_le_mul h2 h1 h3 (by positivity)
    calc K * Cu * Real.log p.N ^ (Cu + e) * (L + (Cb j * Real.log p.N ^ Cb j * L) * B.sigma κ) ^
          j' * p.N ^ (-3 : ℝ)
        = (K * Cu * Real.log p.N ^ (Cu + e)) *
          ((L + (Cb j * Real.log p.N ^ Cb j * L) * B.sigma κ) ^ j' * p.N ^ (-3 : ℝ)) := by ring
      _ ≤ ((K₀ + K₀') * Cu * Real.log p.N ^ (Cu + |e₀| + |e₀'|)) *
          ((L + (Cb j * Real.log p.N ^ Cb j * L) * B.sigma κ) ^ j' * p.N ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_right h4 (hX0 j')
      _ = _ := by ring
  have hab : B.tIn < B.τ := hS.wf.tIn_lt
  have hxcC : ContinuousOn B.xc (Icc B.tIn B.τ) := hS.wf.smoothxc.continuousOn
  have hok : ∀ t ∈ Icc B.tIn B.τ, g.NodeOK (B.xc t) := hS.wf.node_ok
  have hDsub : {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ⊆
      Icc B.tIn B.τ ×ˢ univ :=
    fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hThD : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Th z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    exact hS.wf.smoothTh
  have hUD : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    exact hS.wf.smoothU
  have hOmEq : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ halfPlaneN g (B.xc t), B.Om t x = curl2 (B.U t) x := by
    intro t ht x hx
    exact hS.wf.Om_eq t ht x hx
  have hOmD := time_rates_force_good_brace_ring_s_asm_5_aux_Om_halfPlane hab hxcC hUD hOmEq
  have hThS : Layer.EnvSmooth (Icc B.tIn B.τ) B.Th :=
    time_rates_force_good_brace_ring_s_asm_5_aux_envSmooth_of_halfPlane B.Th hxcC hok
      hThD hGl.thSupp
  have hOmS : Layer.EnvSmooth (Icc B.tIn B.τ) B.Om :=
    time_rates_force_good_brace_ring_s_asm_5_aux_envSmooth_of_halfPlane B.Om hxcC hok
      hOmD hGl.omSupp
  have hPM' := fun (j' : ℕ) (hj' : j' ≤ j) ↦
      hPM p hpβ hN1 R K Nprev hS hA j L (Cb j * Real.log p.N ^ Cb j * L) Cu hBT hNL hbbar0 hCu1
    hThS hOmS j' hj' (hj'.trans hjm) jp hjp hjpM hUs hUsupp hUrow
  obtain ⟨⟨hTs, hTsupp, -⟩, ⟨hOs, hOsupp, -⟩⟩ := hPM' 0 (Nat.zero_le _)
  obtain ⟨hCs, hCsupp, hCb⟩ :=
    hC p hpβ hN2 R K Nprev hS hA hGl j L hBT hNL hjm (Cb j * Real.log p.N ^ Cb j * L) hbbar0 jp
        hjp hjpM Cu hCu1
    (hUs 1) (hUsupp 1) (hUrow 1) hOmS
  refine ⟨hamp, fun m ↦ ⟨hUs m, hUsupp m⟩, ⟨hTs, hTsupp, fun j' hj' t ht ↦ ?_⟩,
      ⟨hOs, hOsupp, fun j' hj' t ht ↦ ?_⟩,
    ⟨hCs, hCsupp, fun j' hj' t ht ↦ ?_⟩⟩
  · exact ((hPM' j' hj').1.2.2 t ht).trans (ENNReal.ofReal_le_ofReal
      (hweak j' hK₀0 (by linarith) (by linarith [le_abs_self e₀, abs_nonneg e₀'])))
  · exact ((hPM' j' hj').2.2.2 t ht).trans (ENNReal.ofReal_le_ofReal
      (hweak j' hK₀0 (by linarith) (by linarith [le_abs_self e₀, abs_nonneg e₀'])))
  · exact (hCb j' hj' t ht).trans (ENNReal.ofReal_le_ofReal
      (hweak j' hK₀'0 (by linarith) (by linarith [le_abs_self e₀', abs_nonneg e₀])))

end Layer
end Ring
end EulerBlowup
