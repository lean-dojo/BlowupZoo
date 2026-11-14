/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit

public import BoussinesqBlowup.Original.Layer.TimeRates.Shear.NodeShear
import CAS.CEGA
import BoussinesqBlowup.Original.Layer.TimeRates.Pieces.PieceRows

/-!
# Time rows of the corrector coefficient

Defines the plane wave shear amplitude `shearDelta` of the Duhamel pieces and bounds its time
derivatives (`shearDecomp_delta_rows`). It bounds the time derivatives of the correction
coefficient of the layer, minus the integral of the vorticity of the pieces
(`corrCoeff_timeRows`), by differentiating under the integral of a family that vanishes outside a
fixed ball.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The plane wave shear amplitude of the Duhamel pieces: the sum over pieces `2` to `M`, harmonics
`l ≥ 1` and slots `q` of the vorticity coefficient at the origin times `cos ϑ_q`. The velocity
gradient of the layer at the origin is `-(Ω - shearDelta) shear(ξ)` up to smaller terms. -/
@[expose]
def shearDelta (Pr : Profiles) (p : LayerParams) {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B)
    (Nprev t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (p.M - 1),
    ∑ lq ∈ Finset.range ((piece Pr p R Nprev (j + 2)).om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
      if 1 ≤
        lq.1 then
        (piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 t 0 * Real.cos (Analysis.slotPhase lq.2) else 0

/-- Time rows of `shearDelta`. Above a threshold, after the ramp (`t₁ ≥ tIn + 1/Nprev`) and with
time rows `bbar L ^ a` of the amplitude generator on `[t₁, τ]`, `shearDelta` is smooth on `[t₁, τ]`
and its `j'`-th time derivative for `j' ≤ i + 1` is at most
`Cd j' (L + bbar σ) ^ j' N ^ (-(7/4) β) ν growth(t) θ_seed`. -/
theorem shearDecomp_delta_rows (Pr : Profiles) (β Cg : ℝ) :
    ∃ Cd : ℕ → ℝ, (∀ n, 0 ≤ Cd n) ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ContDiffOn ℝ ∞ (shearDelta Pr p R Nprev) (Icc t₁ B.τ) ∧
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (shearDelta Pr p R Nprev) (Icc t₁ B.τ) t| ≤
          Cd j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  classical
  obtain ⟨c, hc1, Nnj, -, hnj⟩ := timeRows_nodeJets Pr β Cg
  obtain ⟨Nj, hJ⟩ := piece_jointSmooth Pr β Cg
  by_cases hβ : 0 < β
  swap
  · exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, 0, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Kβ : ℝ := (Mβ + 1) * ((2 : ℝ) ^ Mβ + 1) * 2 * 2 with hKβ
  obtain ⟨Na, hNa⟩ := polylog_absorb (Kβ / 2 * 2 ^ Mβ) c (β / 4) (by positivity)
  refine ⟨fun n ↦ rowG c n, fun n ↦ by unfold rowG; positivity, max (max Nnj Nj) Na, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA i L hBg t₁ bbar ht₁ ht₁τ hamp
  have hNnj : Nnj ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hNj : Nj ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hNa' : Na ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := Real.exp_pos _
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := by
    have := Real.log_le_log (Real.exp_pos 1) hG.N_ge
    rwa [Real.log_exp] at this
  have hM : p.M = Mβ := by rw [hMβ, LayerParams.M, hpβ]
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hNp1 : 0 < Nprev⁻¹ := inv_pos.2 (lt_of_lt_of_le one_pos hG.Nprev.1)
  have htIn : B.tIn ≤ t₁ := by linarith
  have hsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  have hU : UniqueDiffOn ℝ (Icc t₁ B.τ) := uniqueDiffOn_Icc ht₁τ
  have hnu : 0 ≤ B.nu κ p.N := by
    unfold Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hL0 : 0 ≤ L := le_trans (by positivity : (0 : ℝ) ≤ K.P ^ 2) hBg.P2_le
  have hbbar : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have habs : Kβ / 2 * 2 ^ Mβ * Real.log p.N ^ c ≤ p.N ^ (p.β / 4) := by
    rw [hpβ]; exact hNa p.N hNa'
  set sj : ℕ → Finset (ℕ × Fin 2) := fun j ↦
    Finset.range ((piece Pr p R Nprev (j + 2)).om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)) with hsj
  set F : ℕ → ℕ × Fin 2 → ℝ → ℝ := fun j lq s ↦
    if 1 ≤
      lq.1 then
      (piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 s 0 *
       Real.cos (Analysis.slotPhase lq.2) else 0 with hF
  have hδ : shearDelta Pr p R Nprev = fun s ↦ ∑ j ∈ Finset.range (p.M - 1),
      ∑ lq ∈ sj j, F j lq s := by
    rfl
  have hslice : ∀ j ∈ Finset.range (p.M - 1), ∀ (lq : ℕ × Fin 2),
      ContDiffOn ℝ ∞ (fun s ↦ (piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 s 0) (Icc t₁ B.τ) := by
    intro j hj lq
    have hj2 : j + 2 ≤ p.M := by have := Finset.mem_range.1 hj; omega
    have hsm := (hJ p hpβ hNj R K Nprev hG hH (j + 2) (by omega) lq.1 lq.2).2.1
    exact (timeRows_mul_fun_aux_tslice hab _ hsm 0).mono hsub
  have hFs : ∀ j ∈ Finset.range (p.M - 1), ∀ (lq : ℕ × Fin 2),
      ContDiffOn ℝ ∞ (F j lq) (Icc t₁ B.τ) := by
    intro j hj lq
    by_cases h1 : 1 ≤ lq.1
    · simp only [hF, ite_eq_left h1]; exact (hslice j hj lq).mul contDiffOn_const
    · simp only [hF, ite_eq_right h1]; exact contDiffOn_const
  have hinner : ∀ j ∈ Finset.range (p.M - 1),
      ContDiffOn ℝ ∞ (fun s ↦ ∑ lq ∈ sj j, F j lq s) (Icc t₁ B.τ) :=
    fun j hj ↦ ContDiffOn.sum fun lq _ ↦ hFs j hj lq
  refine ⟨by rw [hδ]; exact ContDiffOn.sum fun j hj ↦ hinner j hj, fun j' hj' t ht ↦ ?_⟩
  set GT : ℝ := R.growth t * p.thetaSeed with hGT
  have hGT0 : 0 ≤ GT := mul_nonneg (hA t (hsub ht)).1 (Real.rpow_pos_of_pos hNpos _).le
  set Tn : ℝ := B.nu κ p.N * 2 ^ Mβ * (rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
    (GT * p.N ^ (-(2 * p.β)))) with hTn
  have hrow0 : 0 ≤ rowG c j' := by unfold rowG; positivity
  have hTn0 : 0 ≤ Tn := by positivity
  have hterm : ∀ j ∈ Finset.range (p.M - 1), ∀ lq ∈ sj j,
      |iteratedDerivWithin j' (F j lq) (Icc t₁ B.τ) t| ≤ Tn := by
    intro j hj lq hlq
    have hj2 : j + 2 ≤ p.M := by have := Finset.mem_range.1 hj; omega
    have hpos : 1 ≤ j + 2 := by omega
    obtain ⟨-, hLb, -⟩ := piece_bands Pr p R Nprev (j + 2) hpos
    have hl : lq.1 ≤ 2 ^ Mβ := by
      have h1 : lq.1 < (piece Pr p R Nprev (j + 2)).om.L + 1 := by grind
      have h2 : (piece Pr p R Nprev (j + 2)).om.L ≤ 2 ^ Mβ :=
        hLb.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    by_cases h1 : 1 ≤ lq.1
    swap
    · have : F j lq = fun _ ↦ 0 := by funext s; simp only [hF, ite_eq_right h1]
      rw [this, iteratedDerivWithin_const]
      simp only [ite_self, abs_zero]
      exact hTn0
    have hFj : F j lq = fun s ↦
        Real.cos (Analysis.slotPhase lq.2) * (piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 s 0 := by
      grind
    rw [hFj, iteratedDerivWithin_const_mul ht hU _
        (((hslice j hj lq) t ht).of_le (by exact_mod_cast le_top)), abs_mul]
    have hb :=
      (hnj p hpβ hNnj R K Nprev hG hH hA i L hBg t₁ bbar ht₁ ht₁τ hamp (j + 2) hpos hj2 lq.1
          lq.2 [] (by simp)
      j' hj' t ht).2
    have hnil :
        (fun s ↦ iteratedPartialDeriv [] ((piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 s) 0) =
        fun s ↦ (piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 s 0 := by rfl
    rw [hnil] at hb
    have hlam0 : lamPow p ([] : List (Fin 2)).length = 1 := by simp [lamPow]
    rw [hlam0, mul_one] at hb
    have hes0 : 0 ≤ envScale p R (j + 2) t := by
      unfold envScale; rw [← hGT]; exact mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)
    have hes : envScale p R (j + 2) t ≤ GT * p.N ^ (-(2 * p.β)) := by
      unfold envScale; rw [← hGT]
      refine mul_le_mul_of_nonneg_left ?_ hGT0
      refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
      have hj1 : (1 : ℝ) ≤ (((j + 2 : ℕ) : ℝ) - 1) := by grind
      nlinarith only [hj1, p.β_pos]
    have hl' : (lq.1 : ℝ) ≤ 2 ^ Mβ := by exact_mod_cast hl
    have hR0 : 0 ≤ rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' := by positivity
    calc |Real.cos (Analysis.slotPhase lq.2)| * |iteratedDerivWithin j' (fun s ↦
          (piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 s 0) (Icc t₁ B.τ) t|
        ≤ 1 * (B.nu κ p.N * lq.1 * (rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
          envScale p R (j + 2) t)) :=
          mul_le_mul (Real.abs_cos_le_one _) hb (abs_nonneg _) zero_le_one
      _ = B.nu κ p.N * lq.1 * (rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
          envScale p R (j + 2) t) := one_mul _
      _ ≤ B.nu κ p.N * 2 ^ Mβ * (rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
          (GT * p.N ^ (-(2 * p.β)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl' hnu) (mul_le_mul_of_nonneg_left hes hR0)
            (mul_nonneg hR0 hes0)
            (mul_nonneg hnu (by positivity))
      _ = Tn := by rw [hTn]
  have hcard : ∀ j ∈ Finset.range (p.M - 1), ((sj j).card : ℝ) ≤ (2 ^ Mβ + 1) * 2 := by
    intro j hj
    have hj2 : j + 2 ≤ p.M := by have := Finset.mem_range.1 hj; omega
    obtain ⟨-, hLb, -⟩ := piece_bands Pr p R Nprev (j + 2) (by omega)
    simp only [hsj]
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
    have : (piece Pr p R Nprev (j + 2)).om.L + 1 ≤ 2 ^ Mβ + 1 := by
      have := hLb.trans (Nat.pow_le_pow_right (by norm_num) (by omega : j + 2 ≤ Mβ)); omega
    exact_mod_cast Nat.mul_le_mul_right 2 this
  have hcount : ((Finset.range (p.M - 1)).card : ℝ) ≤ Mβ + 1 := by
    rw [Finset.card_range]
    have : p.M - 1 ≤ Mβ + 1 := by omega
    exact_mod_cast this
  have hsum2 : ∀ {f : ℕ → ℕ × Fin 2 → ℝ} {T : ℝ}, 0 ≤ T →
      (∀ j ∈ Finset.range (p.M - 1), ∀ lq ∈ sj j, f j lq ≤ T) →
      ∑ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj j, f j lq ≤ Kβ / 2 * T := by
    intro f T hT hf
    have hper : ∀ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj j, f j lq ≤ ((2 : ℝ) ^ Mβ + 1) * 2 * T := by
      intro j hj
      calc ∑ lq ∈ sj j, f j lq ≤ ∑ _ ∈ sj j, T := Finset.sum_le_sum (hf j hj)
        _ = (sj j).card * T := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ Mβ + 1) * 2 * T := mul_le_mul_of_nonneg_right (hcard j hj) hT
    calc ∑ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj j, f j lq
        ≤ ∑ j ∈ Finset.range (p.M - 1), ((2 : ℝ) ^ Mβ + 1) * 2 * T := Finset.sum_le_sum hper
      _ = (Finset.range (p.M - 1)).card * (((2 : ℝ) ^ Mβ + 1) * 2 * T) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Mβ + 1) * (((2 : ℝ) ^ Mβ + 1) * 2 * T) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = Kβ / 2 * T := by rw [hKβ]; ring
  have hd1 : iteratedDerivWithin j' (shearDelta Pr p R Nprev) (Icc t₁ B.τ) t =
      ∑ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj j,
        iteratedDerivWithin j' (F j lq) (Icc t₁ B.τ) t := by
    rw [hδ, iteratedDerivWithin_fun_sum ht hU
      (fun j hj ↦ ((hinner j hj) t ht).of_le (by exact_mod_cast le_top))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact iteratedDerivWithin_fun_sum ht hU (fun lq _ ↦
        ((hFs j hj lq) t ht).of_le (by exact_mod_cast le_top))
  rw [hd1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
      (((Finset.sum_le_sum fun j hj ↦ Finset.abs_sum_le_sum_abs _ _)).trans ?_)
  refine (hsum2 hTn0 hterm).trans ?_
  have hpow2 : p.N ^ (p.β / 4) * p.N ^ (-(2 * p.β)) = p.N ^ (-(7 / 4 * p.β)) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  have hX0 : 0 ≤ rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(2 * p.β)) *
      (B.nu κ p.N * GT) := by positivity
  calc Kβ / 2 * Tn = (Kβ / 2 * 2 ^ Mβ * Real.log p.N ^ c) *
        (rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(2 * p.β)) * (B.nu κ p.N * GT)) := by
          rw [hTn]; ring
    _ ≤ p.N ^ (p.β / 4) * (rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^
        (-(2 * p.β)) * (B.nu κ p.N * GT)) :=
        mul_le_mul_of_nonneg_right habs hX0
    _ = rowG c j' * (L + bbar * B.sigma κ) ^ j' * (p.N ^ (p.β / 4) * p.N ^ (-(2 * p.β))) *
        (B.nu κ p.N * GT) := by ring
    _ = _ := by rw [hpow2]

/-- If a family vanishes outside the closed ball of radius `ρ` at all times, so do all its time
derivatives. -/
theorem corrCoeff_timeRows_aux_zero {a b : ℝ} (H : ℝ → R2 → ℝ) (ρ : ℝ)
    (hz : ∀ t ∈ Icc a b, ∀ x ∉ Metric.closedBall (0 : R2) ρ, H t x = 0) (n : ℕ) :
    ∀ t ∈ Icc a b, ∀ x ∉ Metric.closedBall (0 : R2) ρ,
      iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) t = 0 := by
  intro t ht x hx
  have h0 : EqOn (fun s ↦ H s x) (fun _ ↦ (0 : ℝ)) (Icc a b) := fun s hs ↦ hz s hs x hx
  rw [iteratedDerivWithin_congr h0 ht, iteratedDerivWithin_const]
  simp

/-- Differentiation under the integral sign: for a jointly smooth family vanishing outside a fixed
closed ball, `τ ↦ ∫ ∂ₜ^n H(τ, x) dx` has derivative `∫ ∂ₜ^(n+1) H(t, x) dx` within `[a, b]`. -/
private theorem corrCoeff_timeRows_aux_step {a b : ℝ} (hab : a < b) (H : ℝ → R2 → ℝ)
    (hH : EnvSmooth (Icc a b) H) (ρ : ℝ)
    (hz : ∀ t ∈ Icc a b, ∀ x ∉ Metric.closedBall (0 : R2) ρ, H t x = 0) (n : ℕ) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ ↦ ∫ x, iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) τ)
      (∫ x, iteratedDerivWithin (n + 1) (fun s ↦ H s x) (Icc a b) t) (Icc a b) t := by
  have hU := uniqueDiffOn_Icc hab
  have hn := phaseLeibniz_rows_aux_dtn hab n H hH
  have hn1 := phaseLeibniz_rows_aux_dtn hab (n + 1) H hH
  have hKc : IsCompact (Metric.closedBall (0 : R2) ρ) := isCompact_closedBall _ _
  refine corrector_small_aux_paramInt (fun τ x ↦ iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) τ)
    (fun τ x ↦ iteratedDerivWithin (n + 1) (fun s ↦ H s x) (Icc a b) τ) _ hKc
    (hn1.continuousOn.mono (prod_mono le_rfl (subset_univ _))) ?_
    (corrCoeff_timeRows_aux_zero H ρ hz n) (corrCoeff_timeRows_aux_zero H ρ hz (n + 1)) ?_ ?_
  · intro x τ hτ
    have hsl : ContDiffOn ℝ ∞ (fun s ↦ H s x) (Icc a b) :=
      hH.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
    have hd : DifferentiableWithinAt ℝ
        (iteratedDerivWithin n (fun s ↦ H s x) (Icc a b)) (Icc a b) τ :=
      hsl.differentiableOn_iteratedDerivWithin
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top n)) hU τ hτ
    have := hd.hasDerivWithinAt
    rwa [← iteratedDerivWithin_succ] at this
  · intro τ hτ
    exact ((timeRows_recip_aux_slice hab _ hn τ hτ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hKc fun x hx ↦ by
        by_contra h; exact hx (corrCoeff_timeRows_aux_zero H ρ hz n τ hτ x h)))
  · intro τ hτ
    exact ((timeRows_recip_aux_slice hab _ hn1 τ hτ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hKc fun x hx ↦ by
        by_contra h; exact hx (corrCoeff_timeRows_aux_zero H ρ hz (n + 1) τ hτ x h)))

/-- For a jointly smooth family vanishing outside a fixed closed ball, `τ ↦ ∫ H(τ, x) dx` is smooth
on `[a, b]` and its `n`-th derivative is `∫ ∂ₜ^n H(t, x) dx`. -/
theorem corrCoeff_timeRows_aux_int {a b : ℝ} (H : ℝ → R2 → ℝ)
    (hH : EnvSmooth (Icc a b) H) (ρ : ℝ)
    (hz : ∀ t ∈ Icc a b, ∀ x ∉ Metric.closedBall (0 : R2) ρ, H t x = 0) :
    ContDiffOn ℝ ∞ (fun τ ↦ ∫ x, H τ x) (Icc a b) ∧
    ∀ n : ℕ, ∀ t ∈ Icc a b,
      iteratedDerivWithin n (fun τ ↦ ∫ x, H τ x) (Icc a b) t = ∫ x,
        iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) t := by
  rcases le_or_gt b a with hba | hab
  · -- `[a, b]` is empty or the point `{a}`, where every derivative within vanishes.
    rcases hba.lt_or_eq with hba | rfl
    · rw [Icc_eq_empty (not_le.2 hba)]
      exact ⟨contDiffOn_empty, fun n t ht ↦ by simp at ht⟩
    rw [Icc_self]
    have hna : ¬AccPt b (𝓟 {b}) := by
      rw [accPt_principal_iff_nhdsWithin, Set.sdiff_self, nhdsWithin_empty]
      exact fun h ↦ h.ne rfl
    refine ⟨fun t ht ↦ ?_, fun n t ht ↦ ?_⟩
    · rw [mem_singleton_iff.1 ht]; exact contDiffWithinAt_singleton
    · rw [mem_singleton_iff.1 ht]
      cases n with
      | zero => simp
      | succ n => simp only [iteratedDerivWithin_succ, derivWithin_zero_of_not_accPt hna,
          integral_zero]
  have hU := uniqueDiffOn_Icc hab
  have hstep := corrCoeff_timeRows_aux_step hab H hH ρ hz
  have hid : ∀ n : ℕ, EqOn (iteratedDerivWithin n (fun τ ↦ ∫ x, H τ x) (Icc a b))
      (fun t ↦ ∫ x, iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) t) (Icc a b) := by
    intro n
    induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht
      rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih ht)]
      exact (hstep n t ht).derivWithin (hU t ht)
  refine ⟨?_, fun n t ht ↦ hid n ht⟩
  have hdiff : ∀ n : ℕ, DifferentiableOn ℝ (fun t ↦
      ∫ x, iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) t) (Icc a b) :=
    fun n t ht ↦ (hstep n t ht).differentiableWithinAt
  have hder :
      ∀ n : ℕ,
      EqOn (derivWithin (fun t ↦ ∫ x, iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) t) (Icc a b))
      (fun t ↦ ∫ x, iteratedDerivWithin (n + 1) (fun s ↦ H s x) (Icc a b) t) (Icc a b) :=
    fun n t ht ↦ (hstep n t ht).derivWithin (hU t ht)
  have hall : ∀ m : ℕ, ∀ n : ℕ,
      ContDiffOn ℝ m (fun t ↦ ∫ x, iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) t)
      (Icc a b) := by
    intro m
    induction m with
    | zero => intro n; exact contDiffOn_zero.2 (hdiff n).continuousOn
    | succ m ih =>
      intro n
      rw [Nat.cast_succ]
      refine (contDiffOn_succ_iff_derivWithin hU).2 ⟨hdiff n, fun h ↦
          absurd h (WithTop.natCast_ne_top m), ?_⟩
      exact (ih (n + 1)).congr (hder n)
  have h0 : ContDiffOn ℝ ∞ (fun t ↦
      ∫ x, iteratedDerivWithin 0 (fun s ↦ H s x) (Icc a b) t) (Icc a b) :=
    contDiffOn_infty.2 fun m ↦ hall m 0
  simpa using h0

/-- The iterated partial derivatives of a constant function are the constant for the empty word and
zero otherwise. -/
private theorem corrCoeff_timeRows_aux_iconst (c : ℝ) (y : R2) : ∀ w : List (Fin 2),
    iteratedPartialDeriv w (fun _ : R2 ↦ c) y = if w = [] then c else 0
  | [] => by simp [iteratedPartialDeriv_word]
  | i :: w => by rw [Evolution.cnormOn_const_le_aux c i w]; simp

/-- A constant `c` with `|c| ≤ 1` has the mixed time and space rows `μ ^ |w| Θ ^ n` for
`μ, Θ ≥ 1`. -/
theorem corrCoeff_timeRows_aux_constRows {a b : ℝ} (c μ Θ : ℝ) (hc : |c| ≤ 1)
    (hμ : 1 ≤ μ) (hΘ : 1 ≤ Θ)
    (n' : ℕ) (t : ℝ) (w : List (Fin 2)) (y : R2) :
    |iteratedPartialDeriv w (fun _ ↦ iteratedDerivWithin n' (fun _ : ℝ ↦ c) (Icc a b) t) y| ≤
        1 * μ ^ w.length * Θ ^ n' := by
  have h1 : (1 : ℝ) ≤ 1 * μ ^ w.length * Θ ^ n' := by
    rw [one_mul]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hμ) (one_le_pow₀ hΘ)
  have hfun : (fun _ : R2 ↦ iteratedDerivWithin n' (fun _ : ℝ ↦ c) (Icc a b) t) =
      fun _ ↦ if n' = 0 then c else 0 := by
    funext x; rw [iteratedDerivWithin_const]
  rw [hfun, corrCoeff_timeRows_aux_iconst]
  split_ifs <;> first | exact hc.trans h1 | (rw [abs_zero]; exact zero_le_one.trans h1)

/-- For `n ≥ 1` and `N ≥ 1` the envelope scale `envScale n t` lies between `0` and
`growth(t) θ_seed`. -/
theorem corrCoeff_timeRows_aux_envScale (p : LayerParams) {κ : ℝ} {B : Background}
    (R : RecipeKin κ p.M B) (n : ℕ)
    (t : ℝ) (hN1 : 1 ≤ p.N) (hn : 1 ≤ n) (h0 : 0 ≤ R.growth t * p.thetaSeed) :
    0 ≤ envScale p R n t ∧ envScale p R n t ≤ R.growth t * p.thetaSeed := by
  have hb : 0 < p.β := p.β_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : -(2 * p.β * ((n : ℝ) - 1)) ≤ 0 := by nlinarith
  have h1 : p.N ^ (-(2 * p.β * ((n : ℝ) - 1))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 hexp
  have h2 : 0 ≤ p.N ^ (-(2 * p.β * ((n : ℝ) - 1))) := Real.rpow_nonneg (zero_le_one.trans hN1) _
  unfold envScale
  exact ⟨mul_nonneg h0 h2, (mul_le_mul_of_nonneg_left h1 h0).trans_eq (mul_one _)⟩

/-- The arithmetic of `corrCoeff_timeRows`. For orders `j' ≤ jmax` and `N` above a threshold, the
oscillatory integral bound for `j'` time derivatives of the integral of one piece packet, which
gains `|N l|⁻¹` to the power `2j' + 2 Kexp + 4`, is at most `Lb ^ j' N ^ (-Kexp) ν GT / T₀` when the
constants are at most the gauge `(log N) ^ Cg`. -/
theorem corrCoeff_timeRows_aux_arith (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 80)
    (Kexp jmax : ℕ) (Cg : ℝ)
    (Qt : ℕ → ℝ) (et : ℕ → ℕ) (hQt : ∀ k, 0 ≤ Qt k) (Cω : ℕ → ℝ) (hCω : ∀ n, 0 ≤ Cω n)
    (CPL : ℕ → ℕ → ℝ) (hCPL : ∀ a b, 0 ≤ CPL a b) (cX : ℝ) (hcX : 1 ≤ cX) (T₀ V₁ : ℝ) (hT₀ : 0 < T₀)
    (hV₁ : 0 ≤ V₁) :
    ∃ N₀ : ℝ, ∀ j' ≤ jmax, ∀ (N γ CX P L Lb Ξ₀ MX ν GT ES l : ℝ),
      N₀ ≤ N → Real.exp 1 ≤ N → γ ≤ Real.log N ^ Cg → CX ≤ Real.log N ^ Cg → 0 ≤ γ → 0 ≤ CX →
      1 ≤ P → P ≤ Real.log N ^ Cg → P ^ 2 ≤ L → 1 ≤ L → L ≤ Lb →
      Ξ₀ = cX * (1 + |MX|) → |MX| ≤ (Real.log N ^ Cg) ^ 2 →
      0 ≤ ν → 0 ≤ GT → 0 ≤ ES → ES ≤ GT → 1 ≤ l →
      2 * (|N * l|⁻¹ ^ (2 * j' + 2 * Kexp + 4) *
        (V₁ * ((2 ^ (2 * j' + 2 * Kexp + 4 + 2) * (2 ^ (2 * j' + 2 * Kexp + 4 + 1) * (2 * γ + CX) *
          (Qt (2 * j' + 2 * Kexp + 4 + 1) * (γ + CX) ^ et (2 * j' + 2 * Kexp + 4 + 1)))) ^ (2 * j' +
            2 * Kexp + 4) *
        ∑ a ∈ Finset.range (j' + 1), (j'.choose a : ℝ) * (2 ^ (2 * j' + 2 * Kexp + 4) *
          (ν * l * (Cω a * Real.log N ^ Cω a * Lb ^ a * ES * N ^ (2 * β * a)) * (N ^ (2 * β)) ^
            (2 * j' + 2 * Kexp + 4)) *
          (CPL j' (2 * j' + 2 * Kexp + 4) * (1 + N * l * Ξ₀) ^ (j' - a) * 1 * P ^
            (2 * j' + 2 * Kexp + 4) *
            (rowG cX (j' - 1 + 1) * (L + P ^ 2)) ^ (j' - a)))))) ≤
        Lb ^ j' * N ^ (-(Kexp : ℝ)) * (ν * GT) / T₀ := by
  set a₀ : ℝ := |Cg|
  set Cm : ℝ := 1 + ∑ a ∈ Finset.range (jmax + 1), Cω a with hCm
  have hCm1 : 1 ≤ Cm := le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ hCω a)
  have hCm0 : 0 ≤ Cm := zero_le_one.trans hCm1
  have hCωle : ∀ a ≤ jmax, Cω a ≤ Cm := fun a ha ↦ by
    have h := Finset.single_le_sum (f := Cω) (fun b _ ↦ hCω b)
        (Finset.mem_range.2 (Nat.lt_succ_of_le ha))
    rw [hCm]; linarith
  set Q₁ : ℕ → ℝ := fun j ↦
      2 ^ (2 * j + 2 * Kexp + 4 + 2) *
      (2 ^ (2 * j + 2 * Kexp + 4 + 1) * 3 *
        (Qt (2 * j + 2 * Kexp + 4 + 1) * 2 ^ et (2 * j + 2 * Kexp + 4 + 1)))
    with hQ₁
  set ρ : ℕ → ℝ := fun j ↦ rowG cX (j - 1 + 1) with hρ
  set W : ℕ → ℝ := fun j ↦ 2 * V₁ * Q₁ j ^ (2 * j + 2 * Kexp + 4) * 2 ^ j *
      (2 ^ (2 * j + 2 * Kexp + 4) * Cm * CPL j (2 * j + 2 * Kexp + 4)
    * (4 * cX) ^ j * (2 * ρ j) ^ j) with hW
  set E : ℕ → ℝ := fun j ↦ a₀ * (1 + (et (2 * j + 2 * Kexp + 4 + 1) : ℝ)) *
      ((2 * j + 2 * Kexp + 4 : ℕ) : ℝ) + Cm + a₀ * 2 * j +
    a₀ * ((2 * j + 2 * Kexp + 4 : ℕ) : ℝ)
  choose N₀f hN₀f using fun j ↦ polylog_absorb (T₀ * W j) (E j) 1 one_pos
  obtain ⟨N₀, hN₀⟩ := corrector_small_aux_unifN N₀f jmax
  refine ⟨N₀, ?_⟩
  intro j' hj' N γ CX P L Lb Ξ₀ MX ν GT ES l hN hNe hγ hCX hγ0 hCX0 hP1 hP hP2 hL1 hLb hΞ₀ hMX hν
      hGT hES0 hES hl
  set Kt : ℕ := 2 * j' + 2 * Kexp + 4 with hKt
  have habs : T₀ * W j' * Real.log N ^ E j' ≤ N ^ (1 : ℝ) := hN₀f j' N ((hN₀ j' hj').trans hN)
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1 : 1 ≤ N := le_trans (Real.one_le_exp zero_le_one) hNe
  set Lg := Real.log N with hLg
  have hLg1 : 1 ≤ Lg := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hLg0 : 0 ≤ Lg := zero_le_one.trans hLg1
  set Λ : ℝ := Lg ^ a₀ with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow hLg1 (abs_nonneg _)
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hCgΛ : Lg ^ Cg ≤ Λ := Real.rpow_le_rpow_of_exponent_le hLg1 (le_abs_self _)
  have hγ' : γ ≤ Λ := hγ.trans hCgΛ
  have hCX' : CX ≤ Λ := hCX.trans hCgΛ
  have hP' : P ≤ Λ := hP.trans hCgΛ
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  have hl0 : 0 < l := lt_of_lt_of_le one_pos hl
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hLb1 : 1 ≤ Lb := hL1.trans hLb
  have hLb0 : 0 ≤ Lb := zero_le_one.trans hLb1
  have hcX0 : 0 ≤ cX := zero_le_one.trans hcX
  have hρ1 : 1 ≤ ρ j' := by simp only [hρ, rowG]; exact one_le_pow₀ hcX
  have hρ0 : 0 ≤ ρ j' := zero_le_one.trans hρ1
  have hCPL0 := hCPL j' Kt
  have hQt0 := hQt (Kt + 1)
  have hMX' : |MX| ≤ Λ ^ 2 := hMX.trans (pow_le_pow_left₀ (Real.rpow_nonneg hLg0 _) hCgΛ 2)
  have hΞ₀le : Ξ₀ ≤ 2 * cX * Λ ^ 2 := by
    rw [hΞ₀]
    have hΛ2 : (1 : ℝ) ≤ Λ ^ 2 := one_le_pow₀ hΛ1
    have h1 : 1 + |MX| ≤ 2 * Λ ^ 2 := by linarith only [hMX', hΛ2]
    calc cX * (1 + |MX|) ≤ cX * (2 * Λ ^ 2) := mul_le_mul_of_nonneg_left h1 hcX0
      _ = 2 * cX * Λ ^ 2 := by ring
  have hΞ₀1 : 1 ≤ Ξ₀ := by
    rw [hΞ₀]; exact one_le_mul_of_one_le_of_one_le hcX (by linarith only [abs_nonneg MX])
  have hNl1 : 1 ≤ N * l * Ξ₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 hl) hΞ₀1
  have hphase : ∀ k ≤ j', (1 + N * l * Ξ₀) ^ (j' - k) ≤ (2 * (N * l) * Ξ₀) ^ j' := fun k _ ↦ by
    have h2 : 1 + N * l * Ξ₀ ≤ 2 * (N * l) * Ξ₀ := by linarith only [hNl1]
    exact (pow_le_pow_left₀ (by positivity) h2 _).trans
        (pow_le_pow_right₀ (by linarith only [hNl1]) (Nat.sub_le _ _))
  have hQq : 2 ^ (Kt + 1) * (2 * γ + CX) * (Qt (Kt + 1) * (γ + CX) ^ et (Kt + 1)) ≤
      2 ^ (Kt + 1) * 3 * (Qt (Kt + 1) * 2 ^ et (Kt + 1)) * Λ ^ (1 + (et (Kt + 1) : ℝ)) := by
    have h1 : 2 * γ + CX ≤ 3 * Λ := by linarith only [hγ', hCX']
    have h2 : γ + CX ≤ 2 * Λ := by linarith only [hγ', hCX']
    have h3 : (γ + CX) ^ et (Kt + 1) ≤ (2 * Λ) ^ et (Kt + 1) :=
      pow_le_pow_left₀ (by linarith only [hγ0, hCX0]) h2 _
    have h4 : Λ ^ (1 + (et (Kt + 1) : ℝ)) = Λ * Λ ^ et (Kt + 1) := by
      rw [Real.rpow_add (lt_of_lt_of_le one_pos hΛ1), Real.rpow_one, Real.rpow_natCast]
    calc 2 ^ (Kt + 1) * (2 * γ + CX) * (Qt (Kt + 1) * (γ + CX) ^ et (Kt + 1))
        ≤ 2 ^ (Kt + 1) * (3 * Λ) * (Qt (Kt + 1) * (2 * Λ) ^ et (Kt + 1)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
              (mul_le_mul_of_nonneg_left h3 hQt0)
            (by positivity) (by positivity)
      _ = 2 ^ (Kt + 1) * 3 * (Qt (Kt + 1) * 2 ^ et (Kt + 1)) * Λ ^ (1 + (et (Kt + 1) : ℝ)) := by
        rw [h4, mul_pow]; ring
  have hGeom :
      (2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) * (Qt (Kt + 1) * (γ + CX) ^ et (Kt + 1)))) ^ Kt ≤
      Q₁ j' ^ Kt * (Λ ^ (1 + (et (Kt + 1) : ℝ))) ^ Kt := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    calc 2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) * (Qt (Kt + 1) * (γ + CX) ^ et (Kt + 1)))
        ≤ 2 ^ (Kt + 2) * (2 ^ (Kt + 1) * 3 * (Qt (Kt + 1) * 2 ^ et (Kt + 1)) * Λ ^
          (1 + (et (Kt + 1) : ℝ))) :=
          mul_le_mul_of_nonneg_left hQq (by positivity)
      _ = Q₁ j' * Λ ^ (1 + (et (Kt + 1) : ℝ)) := by simp only [hQ₁, hKt]; ring
  set S : ℝ := 2 ^ Kt * (ν * l) * (Cm * Lg ^ Cm) * GT * N ^ (2 * β * j') * (N ^ (2 * β)) ^
      Kt * CPL j' Kt *
    (2 * (N * l) * Ξ₀) ^ j' * P ^ Kt * ((2 * ρ j') ^ j' * Lb ^ j') with hS
  have hS0 : 0 ≤ S := by positivity
  have hterm : ∀ a ∈ Finset.range (j' + 1), (j'.choose a : ℝ) * (2 ^ Kt *
      (ν * l * (Cω a * Lg ^ Cω a * Lb ^ a * ES * N ^ (2 * β * a)) * (N ^ (2 * β)) ^ Kt) *
      (CPL j' Kt * (1 + N * l * Ξ₀) ^ (j' - a) * 1 * P ^ Kt * (ρ j' * (L + P ^ 2)) ^ (j' - a))) ≤
      (j'.choose a : ℝ) * S := by
    intro a ha
    have haj : a ≤ j' := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : Cω a * Lg ^ Cω a ≤ Cm * Lg ^ Cm :=
      mul_le_mul (hCωle a (haj.trans hj'))
        (Real.rpow_le_rpow_of_exponent_le hLg1 (hCωle a (haj.trans hj')))
        (Real.rpow_nonneg hLg0 _) hCm0
    have h2 : N ^ (2 * β * (a : ℝ)) ≤ N ^ (2 * β * (j' : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1
        (mul_le_mul_of_nonneg_left (by exact_mod_cast haj) (by linarith only [hβ0]))
    have h3 := hphase a haj
    have h4 : Lb ^ a * (ρ j' * (L + P ^ 2)) ^ (j' - a) ≤ (2 * ρ j') ^ j' * Lb ^ j' := by
      have h5' : L + P ^ 2 ≤ 2 * Lb := by linarith only [hP2, hLb]
      have h5 : ρ j' * (L + P ^ 2) ≤ 2 * ρ j' * Lb :=
        (mul_le_mul_of_nonneg_left h5' hρ0).trans_eq (by ring)
      have h6 : (ρ j' * (L + P ^ 2)) ^ (j' - a) ≤ (2 * ρ j') ^ (j' - a) * Lb ^ (j' - a) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h5 _
      have h7 : (2 * ρ j') ^ (j' - a) ≤ (2 * ρ j') ^ j' :=
        pow_le_pow_right₀ (by linarith only [hρ1]) (Nat.sub_le _ _)
      calc Lb ^ a * (ρ j' * (L + P ^ 2)) ^ (j' - a) ≤
            Lb ^ a * ((2 * ρ j') ^ (j' - a) * Lb ^ (j' - a)) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = (2 * ρ j') ^ (j' - a) * Lb ^ j' := by
            rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le haj]
        _ ≤ (2 * ρ j') ^ j' * Lb ^ j' := mul_le_mul_of_nonneg_right h7 (by positivity)
    calc 2 ^ Kt *
          (ν * l * (Cω a * Lg ^ Cω a * Lb ^ a * ES * N ^ (2 * β * a)) * (N ^ (2 * β)) ^ Kt) *
          (CPL j' Kt * (1 + N * l * Ξ₀) ^ (j' - a) * 1 * P ^ Kt * (ρ j' * (L + P ^ 2)) ^ (j' - a))
        = 2 ^ Kt * (ν * l) * (Cω a * Lg ^ Cω a) * ES * N ^ (2 * β * a) * (N ^ (2 * β)) ^
          Kt * CPL j' Kt *
          (1 + N * l * Ξ₀) ^ (j' - a) * P ^ Kt *
            (Lb ^ a * (ρ j' * (L + P ^ 2)) ^ (j' - a)) := by ring
      _ ≤ 2 ^ Kt * (ν * l) * (Cm * Lg ^ Cm) * GT * N ^ (2 * β * j') * (N ^ (2 * β)) ^
          Kt * CPL j' Kt *
          (2 * (N * l) * Ξ₀) ^ j' * P ^ Kt * ((2 * ρ j') ^ j' * Lb ^ j') := by gcongr
      _ = S := rfl
  have hSum : (∑ a ∈ Finset.range (j' + 1), (j'.choose a : ℝ) * (2 ^ Kt *
      (ν * l * (Cω a * Lg ^ Cω a * Lb ^ a * ES * N ^ (2 * β * a)) * (N ^ (2 * β)) ^ Kt) *
      (CPL j' Kt * (1 + N * l * Ξ₀) ^ (j' - a) * 1 * P ^ Kt * (ρ j' * (L + P ^ 2)) ^ (j' - a)))) ≤
        2 ^ j' * S := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have : (∑ a ∈ Finset.range (j' + 1), (j'.choose a : ℝ)) = 2 ^ j' := by
      exact_mod_cast Nat.sum_range_choose j'
    rw [this]
  have hSum0 : 0 ≤ ∑ a ∈ Finset.range (j' + 1), (j'.choose a : ℝ) * (2 ^ Kt *
      (ν * l * (Cω a * Lg ^ Cω a * Lb ^ a * ES * N ^ (2 * β * a)) * (N ^ (2 * β)) ^ Kt) *
      (CPL j' Kt * (1 + N * l * Ξ₀) ^ (j' - a) * 1 * P ^ Kt * (ρ j' * (L + P ^ 2)) ^ (j' - a))) :=
    Finset.sum_nonneg fun a _ ↦ by have := hCω a; positivity
  set S' : ℝ := 2 ^ Kt * (ν * l) * (Cm * Lg ^ Cm) * GT * N ^ (2 * β * j') * (N ^ (2 * β)) ^
      Kt * CPL j' Kt *
    (2 * (N * l) * (2 * cX * Λ ^ 2)) ^ j' * Λ ^ Kt * ((2 * ρ j') ^ j' * Lb ^ j') with hS'
  have hSS' : S ≤ S' := by
    have h1 : (2 * (N * l) * Ξ₀) ^ j' ≤ (2 * (N * l) * (2 * cX * Λ ^ 2)) ^ j' :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hΞ₀le (by positivity)) _
    have h2 : P ^ Kt ≤ Λ ^ Kt := pow_le_pow_left₀ hP0 hP' _
    simp only [hS, hS']
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
        (by positivity)
      (by positivity)) (by positivity)
  have hPL : (Λ ^ (1 + (et (Kt + 1) : ℝ))) ^ Kt * Lg ^ Cm * (Λ ^ 2) ^ j' * Λ ^ Kt = Lg ^ E j' := by
    have hLgpos : 0 < Lg := lt_of_lt_of_le one_pos hLg1
    simp only [hΛ, ← Real.rpow_natCast, ← Real.rpow_mul hLg0, ← Real.rpow_add hLgpos]
    congr 1
  have hNP : N ^ (2 * β * (j' : ℝ)) * (N ^ (2 * β)) ^ Kt * N ^ j' * (N ^ Kt)⁻¹ ≤
      N ^ (-((Kexp : ℝ) + 1)) := by
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_neg hNpos.le,
        ← Real.rpow_add hNpos]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hK : ((Kt : ℕ) : ℝ) = 2 * j' + 2 * Kexp + 4 := by rw [hKt]; push_cast; ring
    have hj0 : (0 : ℝ) ≤ j' := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) ≤ Kexp := Nat.cast_nonneg _
    have hbj : β * (j' : ℝ) ≤ 1 / 80 * j' := mul_le_mul_of_nonneg_right hβ1 hj0
    have hbK : β * (Kexp : ℝ) ≤ 1 / 80 * Kexp := mul_le_mul_of_nonneg_right hβ1 hK0
    rw [hK]; linarith only [hbj, hbK, hβ1, hβ0, hj0, hK0]
  have hLP : l * l ^ j' * (l ^ Kt)⁻¹ ≤ 1 := by
    rw [← pow_succ', ← div_eq_mul_inv, div_le_one (by positivity)]
    exact pow_le_pow_right₀ hl (by omega)
  have hQ₁0 : 0 ≤ Q₁ j' := by have := hQt (2 * j' + 2 * Kexp + 4 + 1); simp only [hQ₁]; positivity
  have hCPL0' : 0 ≤ CPL j' (2 * j' + 2 * Kexp + 4) := hCPL j' _
  have hW0 : 0 ≤ W j' := by simp only [hW]; positivity
  have h0a : 0 ≤ W j' * Lg ^ E j' * (ν * GT * Lb ^ j') :=
    mul_nonneg (mul_nonneg hW0 (Real.rpow_nonneg hLg0 _)) (by positivity)
  have hTWL : W j' * Lg ^ E j' * N ^ (-((Kexp : ℝ) + 1)) ≤ N ^ (-(Kexp : ℝ)) / T₀ := by
    rw [le_div_iff₀ hT₀, Real.rpow_one] at *
    have : W j' * Lg ^ E j' * N ^ (-((Kexp : ℝ) + 1)) * T₀ =
        (T₀ * W j' * Lg ^ E j') * N ^ (-((Kexp : ℝ) + 1)) := by ring
    rw [this]
    calc T₀ * W j' * Lg ^ E j' * N ^ (-((Kexp : ℝ) + 1)) ≤ N ^ (1 : ℝ) * N ^ (-((Kexp : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by rw [Real.rpow_one]; exact habs)
            (Real.rpow_nonneg hNpos.le _)
      _ = N ^ (-(Kexp : ℝ)) := by rw [← Real.rpow_add hNpos]; congr 1; ring
  have hNlinv : |N * l|⁻¹ ^ Kt = (N ^ Kt)⁻¹ * (l ^ Kt)⁻¹ := by
    rw [abs_of_pos (mul_pos hNpos hl0), mul_inv, mul_pow, inv_pow, inv_pow]
  calc 2 * (|N * l|⁻¹ ^ Kt * (V₁ * ((2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) *
          (Qt (Kt + 1) * (γ + CX) ^ et (Kt + 1)))) ^ Kt * ∑ a ∈ Finset.range (j' + 1),
            (j'.choose a : ℝ) * (2 ^ Kt *
          (ν * l * (Cω a * Lg ^ Cω a * Lb ^ a * ES * N ^ (2 * β * a)) * (N ^ (2 * β)) ^ Kt) *
          (CPL j' Kt * (1 + N * l * Ξ₀) ^ (j' - a) * 1 * P ^ Kt *
            (ρ j' * (L + P ^ 2)) ^ (j' - a))))))
      ≤ 2 * (((N ^ Kt)⁻¹ * (l ^ Kt)⁻¹) *
        (V₁ * ((Q₁ j' ^ Kt * (Λ ^ (1 + (et (Kt + 1) : ℝ))) ^ Kt) * (2 ^ j' * S)))) := by
        rw [hNlinv]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul hGeom hSum hSum0 (by positivity)) hV₁) (by positivity)) zero_le_two
    _ ≤ 2 * (((N ^ Kt)⁻¹ * (l ^ Kt)⁻¹) *
        (V₁ * ((Q₁ j' ^ Kt * (Λ ^ (1 + (et (Kt + 1) : ℝ))) ^ Kt) * (2 ^ j' * S')))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hSS' (by positivity)) (by positivity)) hV₁)
          (by positivity)) zero_le_two
    _ = (W j' * ((Λ ^ (1 + (et (Kt + 1) : ℝ))) ^ Kt * Lg ^ Cm * (Λ ^ 2) ^ j' * Λ ^ Kt)) *
        (ν * GT * Lb ^ j') *
          (N ^ (2 * β * (j' : ℝ)) * (N ^ (2 * β)) ^ Kt * N ^ j' * (N ^ Kt)⁻¹) *
            (l * l ^ j' * (l ^ Kt)⁻¹) := by
        ring
    _ ≤ (W j' * Lg ^ E j') * (ν * GT * Lb ^ j') * N ^ (-((Kexp : ℝ) + 1)) * 1 := by
        rw [hPL]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hNP h0a) hLP (by positivity)
            (mul_nonneg h0a (Real.rpow_nonneg hNpos.le _))
    _ = (W j' * Lg ^ E j' * N ^ (-((Kexp : ℝ) + 1))) * (ν * GT * Lb ^ j') := by ring
    _ ≤ (N ^ (-(Kexp : ℝ)) / T₀) * (ν * GT * Lb ^ j') :=
      mul_le_mul_of_nonneg_right hTWL (by positivity)
    _ = Lb ^ j' * N ^ (-(Kexp : ℝ)) * (ν * GT) / T₀ := by ring

/-- Time rows of the correction coefficient `c(t)`, minus the integral of the vorticity of the
pieces. For every exponent `Kexp`, above a threshold and with background time data of order `i ≤ m0`
with rate `L ≥ Nprev` and time rows `bbar L ^ a` of the amplitude generator, `c` is smooth on
`[t₁, τ]` and its `j'`-th time derivative for `j' ≤ i + 1` is at most
`Cc j' (L + bbar σ) ^ j' N ^ (-Kexp) ν growth(t) θ_seed`. The integral of an oscillating packet is
smaller than every power of `N`. -/
theorem corrCoeff_timeRows (Pr : Profiles) (β Cg : ℝ) (Kexp : ℕ) :
    ∃ Cc : ℕ → ℝ, (∀ n, 0 ≤ Cc n) ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K' : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K' Nprev Cg → S4Hyp R p K' → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K' i L → i ≤ p.m0 →
      ∀ (t₁ bbar : ℝ), B.tIn ≤ t₁ → t₁ < B.τ →
      Nprev ≤ L → 0 ≤ bbar → (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ContDiffOn ℝ ∞ (corrCoeff Pr p R Nprev) (Icc t₁ B.τ) ∧
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (corrCoeff Pr p R Nprev) (Icc t₁ B.τ) t| ≤
          Cc j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(Kexp : ℝ)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, 0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  set imax : ℕ := 2 * (m0β + 1) + 2 * Kexp + 4
  obtain ⟨Cω, hCω0, Nω, hω⟩ := envTimeRows_pieces Pr β Cg imax
  obtain ⟨cX, hcX1, NX, hXrows⟩ := timeRows_phaseFactors β Cg
  obtain ⟨Nph, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨Npj, hpj⟩ := piece_jointSmooth Pr β Cg
  choose CPL hCPL0 hCPL using phaseLeibniz_rows
  choose Qt hQt et hsetup using exists_smooth_inv_gradSq
  obtain ⟨Nar, hNar⟩ := corrCoeff_timeRows_aux_arith β hβ0 hβ1 Kexp (m0β + 1) Cg Qt et hQt Cω hCω0
      CPL hCPL0 cX hcX1
    ((((Nat.ceil (1 / β ^ 2) : ℕ) + 1 : ℕ) : ℝ) *
      ((2 ^ (Nat.ceil (1 / β ^ 2) : ℕ) + 1 : ℕ) : ℝ) * 2)
    (volume.real (Metric.closedBall (0 : R2) 1)) (by positivity) measureReal_nonneg
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, max (max (max Nω NX) (max Nph Npj)) Nar, ?_⟩
  intro p hpβ hpN κ B R K' Nprev hG hH hA i L hBg hi t₁ bbar ht₁ ht₁τ hNL hbbar hamp
  have hNω : Nω ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) hpN)
  have hNX : NX ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) hpN)
  have hNph : Nph ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) hpN)
  have hNpj : Npj ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) hpN)
  have hNar' : Nar ≤ p.N := le_trans (le_max_right _ _) hpN
  have hm0 : p.m0 = m0β := by simp [LayerParams.m0, hm0β, hpβ]
  have hwf := hH.wf
  have hτ : B.tIn < B.τ := hwf.tIn_lt
  set J := Icc B.tIn B.τ
  set J' := Icc t₁ B.τ
  have hNprev1 : 1 ≤ Nprev := hG.Nprev.1
  have ht₁0 : B.tIn ≤ t₁ := ht₁
  have hJ'J : J' ⊆ J := Icc_subset_Icc ht₁0 le_rfl
  have hU' : UniqueDiffOn ℝ J' := uniqueDiffOn_Icc ht₁τ
  have hL1 : 1 ≤ L := hNprev1.trans hNL
  set N := p.N with hNdef
  set ℓ' := p.gammaStar * p.ell
  obtain ⟨hNpos, _, hν0, -⟩ := env_basic_pos p R hG hA 1 B.tIn (left_mem_Icc.2 hτ.le)
  set H : ℝ → R2 → ℝ := fun t x ↦ omegaPieces Pr p R Nprev t x
  set pk : ℕ → ℕ → Fin 2 → ℝ → R2 → ℝ := fun n l q s x ↦
    (piece Pr p R Nprev n).om.g l q s x * Real.cos (Pres2.phase R.X N l q s x) with hpkdef
  have hHsum : ∀ s x, H s x = ∑ n ∈ Finset.range (p.M + 1),
      ∑ l ∈ Finset.range ((piece Pr p R Nprev n).om.L + 1),
      ∑ q : Fin 2, pk n l q s x := fun s x ↦ rfl
  have hX : EnvSmooth J R.X := piece_jointSmooth_auxX R hwf
  have hgS : ∀ (n l : ℕ) (q : Fin 2), EnvSmooth J ((piece Pr p R Nprev n).om.g l q) := by
    intro n l q
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact contDiffOn_const
    · exact (hpj p hpβ hNpj R K' Nprev hG hH n hn l q).2.1
  have hphS : ∀ (l : ℕ) (q : Fin 2),
      EnvSmooth J (fun s x ↦ Real.cos (Pres2.phase R.X N l q s x)) := by
    intro l q
    exact Real.contDiff_cos.comp_contDiffOn ((hX.const_smul (N * (l : ℝ))).add contDiffOn_const)
  have hpkS : ∀ n l q, EnvSmooth J (pk n l q) := fun n l q ↦ (hgS n l q).mul (hphS l q)
  have hHS : EnvSmooth J H := by
    refine ContDiffOn.sum fun n _ ↦ ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun q _ ↦ hpkS n l q
  have hgz : ∀ (n l : ℕ) (q : Fin 2), ∀ s ∈ J, ∀ x ∉ Metric.closedBall (0 : R2) ℓ',
      (piece Pr p R Nprev n).om.g l q s x = 0 := by
    intro n l q s hs x hx
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K' Nprev hH s hs
      exact image_eq_zero_of_notMem_tsupport fun h ↦
        hx (Metric.ball_subset_closedBall (hball ((hsp n hn l q).2.1 h)))
  have hpkz : ∀ n l q, ∀ s ∈ J, ∀ x ∉ Metric.closedBall (0 : R2) ℓ', pk n l q s x = 0 := by
    intro n l q s hs x hx; simp only [hpkdef, hgz n l q s hs x hx, zero_mul]
  have hHz : ∀ s ∈ J, ∀ x ∉ Metric.closedBall (0 : R2) ℓ', H s x = 0 := by
    intro s hs x hx
    rw [hHsum]
    exact Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦
        hpkz n l q s hs x hx
  have hHS' : EnvSmooth J' H := hHS.mono (prod_mono hJ'J le_rfl)
  obtain ⟨hFC, hFid⟩ := corrCoeff_timeRows_aux_int H hHS' ℓ' (fun s hs x hx ↦
      hHz s (hJ'J hs) x hx)
  have hcorr : corrCoeff Pr p R Nprev = fun t ↦ -(∫ x, H t x) := rfl
  refine ⟨by rw [hcorr]; exact hFC.neg, fun j' hj' t ht ↦ ?_⟩
  rw [hcorr, iteratedDerivWithin_fun_neg, hFid j' t ht, abs_neg, one_mul]
  have htJ : t ∈ J := hJ'J ht
  have hj'm : j' ≤ m0β + 1 := by omega
  set D : ℕ → ℕ → Fin 2 → R2 → ℝ :=
    fun n l q x ↦ iteratedDerivWithin j' (fun s ↦ pk n l q s x) J' t with hDdef
  have hpkS' : ∀ n l q, EnvSmooth J' (pk n l q) :=
    fun n l q ↦ (hpkS n l q).mono (prod_mono hJ'J le_rfl)
  have hslice : ∀ n l q (x : R2), ContDiffOn ℝ ∞ (fun s ↦ pk n l q s x) J' := fun n l q x ↦
    (hpkS' n l q).comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hDsum : ∀ x, iteratedDerivWithin j' (fun s ↦ H s x) J' t =
      ∑ n ∈ Finset.range (p.M + 1), ∑ l ∈ Finset.range ((piece Pr p R Nprev n).om.L + 1),
        ∑ q : Fin 2, D n l q x := by
    intro x
    simp only [hHsum]
    rw [(shearDecomp_node_rows_aux_sum ht₁τ _ _ (fun n _ ↦ ContDiffOn.sum fun l _ ↦
        ContDiffOn.sum fun q _ ↦ hslice n l q x) j' _ ht).2]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [(shearDecomp_node_rows_aux_sum ht₁τ _ _ (fun l _ ↦
        ContDiffOn.sum fun q _ ↦ hslice n l q x) j' _ ht).2]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(shearDecomp_node_rows_aux_sum ht₁τ _ _ (fun q _ ↦ hslice n l q x) j' _ ht).2]
  have hDint : ∀ n l q, Integrable (D n l q) volume := by
    intro n l q
    have hDn := phaseLeibniz_rows_aux_dtn ht₁τ j' _ (hpkS' n l q)
    refine (timeRows_recip_aux_slice ht₁τ _ hDn t ht).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : R2) ℓ') fun x hx ↦ ?_)
    by_contra h
    exact hx (corrCoeff_timeRows_aux_zero (pk n l q) ℓ' (fun s hs x hx ↦
        hpkz n l q s (hJ'J hs) x hx) j' t ht x h)
  set T₀ : ℝ := ((p.M + 1 : ℕ) : ℝ) * ((2 ^ p.M + 1 : ℕ) : ℝ) * 2 with hT₀
  set bnd : ℝ := (L + bbar * B.sigma κ) ^ j' * N ^ (-(Kexp : ℝ)) *
      (B.nu κ N * (R.growth t * p.thetaSeed)) / T₀ with hbnd
  have hT₀pos : 0 < T₀ := by positivity
  have hgr : 0 ≤ R.growth t := (hA t htJ).1
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hLb : L ≤ L + bbar * B.sigma κ := le_add_of_nonneg_right (mul_nonneg hbbar hσ0)
  have hbnd0 : 0 ≤ bnd := by positivity
  have hpacket : ∀ n ∈ Finset.range (p.M + 1),
      ∀ l ∈ Finset.range ((piece Pr p R Nprev n).om.L + 1), ∀ q : Fin 2,
      |∫ x, D n l q x| ≤ bnd := by
    intro n hn l hl q
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · have hD0 : D 0 l q = fun _ ↦ 0 := by
        funext x
        have : (fun s ↦ pk 0 l q s x) = fun _ ↦ 0 := by
          funext s; change (Pres2.zero).om.g l q s x * _ = 0; simp [Pres2.zero, Analysis.Pres.zero]
        simp only [hDdef, this, iteratedDerivWithin_const]; simp
      rw [hD0, integral_zero, abs_zero]; exact hbnd0
    rcases Nat.eq_zero_or_pos l with rfl | hl1
    · have hD0 : D n 0 q = fun _ ↦ 0 := by
        funext x
        have h0 := (piece_bands Pr p R Nprev n hn1).2.2.2.2.2.1 q
        have : (fun s ↦ pk n 0 q s x) = fun _ ↦ 0 := by cas
        simp only [hDdef, this, iteratedDerivWithin_const]; simp
      rw [hD0, integral_zero, abs_zero]; exact hbnd0
    have hnM : n ≤ p.M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    set Kt : ℕ := 2 * j' + 2 * Kexp + 4
    have hKt : Kt ≤ imax := by omega
    set Lb := L + bbar * B.sigma κ
    set g : ℝ → R2 → ℝ := fun s x ↦ (piece Pr p R Nprev n).om.g l q s x
    have hET : EnvTimeRows J' g ℓ' (fun n' t ↦
        B.nu κ N * l * (Cω n' * Real.log N ^ Cω n' * Lb ^ n' *
        envScale p R n t * lamPow p n')) (N ^ (2 * p.β)) (N * l) (i + 1) imax :=
      (phaseTimeRows_restrict ht₁τ ht₁0 le_rfl).2 _ _ _ _ _ _ _
        (hω p hpβ hNω R K' Nprev hG hH hA i L hBg hNL bbar hbbar hamp n hn1 hnM l hl1 q).2
    have hBg' : BgTimeData κ p B K' (j' - 1) L := bgTimeData_mono hBg (by omega)
    have hMX : ∀ s ∈ J, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 := Xt_le_gauge p R K' hH hG
    obtain ⟨hXS', hΞ1, hP1, hΘX1, hXr⟩ := (phaseTimeRows_restrict ht₁τ ht₁0 le_rfl).1 _ _ _ _ _ _
      (hXrows p hpβ hNX R K' Nprev hG hH hA (j' - 1) L hBg' _ hMX hL1)
    set Ξ₀ : ℝ := cX * (1 + |p.gauge Cg ^ 2|)
    set P : ℝ := K'.P
    set ΘX : ℝ := rowG cX (j' - 1 + 1) * (L + P ^ 2)
    have hΞ0 : 0 ≤ Ξ₀ := zero_le_one.trans hΞ1
    have hphase := hph p hpβ hNph R K' Nprev hG hH t htJ
    have hℓpos : 0 < ℓ' := hphase.ℓ'_pos
    set V : Set R2 := Metric.ball (0 : R2) (3 / 2 * ℓ')
    have hVopen : IsOpen V := Metric.isOpen_ball
    have hV2 : V ⊆ Metric.ball (0 : R2) (2 * ℓ') := Metric.ball_subset_ball (by linarith)
    have hNl0 : 0 ≤ N * (l : ℝ) := by positivity
    have hPL := fun a (ha : a ≤ j') ↦
        hCPL j' Kt ht₁τ R.X (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (0 : ℝ)) (N * l)
      hXS' contDiffOn_const contDiffOn_const hNl0 a ha
    have hphaseRows : ∀ n', 1 ≤ n' → n' ≤ j' → ∀ s ∈ J', ∀ w : List (Fin 2),
        w.length ≤ Kt → ∀ y ∈ V,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ R.X s x) J' s) y| ≤
            Ξ₀ * P ^ w.length * ΘX ^ n' := by
      intro n' hn' hn'j s hs w _ y hy
      refine (hXr n' hn' (by omega) s hs w y (hV2 hy)).trans ?_
      exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 (Nat.sub_le _ _)) hΞ0)
        (pow_nonneg (zero_le_one.trans hΘX1) _)
    have hTrows : ∀ n' ≤ j', ∀ s ∈ J', ∀ w : List (Fin 2), w.length ≤ Kt → ∀ y ∈ V,
        |iteratedPartialDeriv w (fun _ ↦ iteratedDerivWithin n' (fun _ ↦ (1 : ℝ)) J' s) y| ≤
            1 * P ^ w.length * ΘX ^ n' ∧
        |iteratedPartialDeriv w (fun _ ↦ iteratedDerivWithin n' (fun _ ↦ (0 : ℝ)) J' s) y| ≤
            1 * P ^ w.length * ΘX ^ n' :=
      fun n' _ s _ w _ y _ ↦ ⟨corrCoeff_timeRows_aux_constRows 1 P ΘX (by simp) hP1 hΘX1 n' s w y,
        corrCoeff_timeRows_aux_constRows 0 P ΘX (by simp) hP1 hΘX1 n' s w y⟩
    set Pa : ℕ → R2 → ℝ := fun a ↦
        twistRe J' (N * l) R.X (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (0 : ℝ)) a t
    set Qa : ℕ → R2 → ℝ := fun a ↦
        twistIm J' (N * l) R.X (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (0 : ℝ)) a t
    have hPQs : ∀ a ≤ j', ContDiff ℝ ∞ (Pa a) ∧ ContDiff ℝ ∞ (Qa a) := fun a ha ↦
      ⟨timeRows_recip_aux_slice ht₁τ _ (hPL a ha).1 t ht,
        timeRows_recip_aux_slice ht₁τ _ (hPL a ha).2.1 t ht⟩
    have hPQb : ∀ a ≤ j', ∀ w : List (Fin 2), w.length ≤ Kt → ∀ y ∈ V,
        |iteratedPartialDeriv w (Pa a) y| ≤ CPL j' Kt * (1 + N * l * Ξ₀) ^ a * 1 * P ^ Kt * ΘX ^ a ∧
        |iteratedPartialDeriv w (Qa a) y| ≤ CPL j' Kt * (1 + N * l * Ξ₀) ^ a * 1 * P ^
            Kt * ΘX ^ a := by
      intro a ha w hw y hy
      have h := (hPL a ha).2.2.2.2 V Ξ₀ P ΘX 1 hVopen hΞ0 hP1 hΘX1 zero_le_one hphaseRows
          hTrows t ht w hw y hy
      have hPw : P ^ w.length ≤ P ^ Kt := pow_le_pow_right₀ hP1 hw
      have hc : 0 ≤ CPL j' Kt * (1 + N * l * Ξ₀) ^ a * 1 := by have := hCPL0 j' Kt; positivity
      exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPw hc)
          (pow_nonneg (zero_le_one.trans hΘX1) _)),
        h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPw hc)
          (pow_nonneg (zero_le_one.trans hΘX1) _))⟩
    set ga : ℕ → R2 → ℝ := fun a x ↦ iteratedDerivWithin a (fun s ↦ g s x) J' t with hgadef
    have hga : ∀ a ≤ j', EnvHyp (ga a) ℓ' (B.nu κ N * l * (Cω a * Real.log N ^ Cω a * Lb ^ a *
        envScale p R n t * lamPow p a)) (N ^ (2 * p.β)) (N * l) imax := fun a ha ↦
          hET.2 a (by omega) t ht
    set Gb : ℕ → ℝ := fun a ↦
        B.nu κ N * l * (Cω a * Real.log N ^ Cω a * Lb ^ a * envScale p R n t * N ^ (2 * β * a))
      with hGbdef
    have hGfb : ∀ a, B.nu κ N * l *
        (Cω a * Real.log N ^ Cω a * Lb ^ a * envScale p R n t * lamPow p a) = Gb a := by
      intro a; simp only [hGbdef, lamPow, hpβ, ← hNdef]
    have hlamβ : (N : ℝ) ^ (2 * p.β) = N ^ (2 * β) := by rw [hpβ]
    have hGf0 : ∀ a ≤ j', 0 ≤ Gb a := fun a ha ↦ hGfb a ▸ (hga a ha).G0_nonneg
    have hlam1 : (1 : ℝ) ≤ N ^ (2 * β) := hlamβ ▸ (hga 0 (Nat.zero_le _)).one_le_lam
    have hgab : ∀ a ≤ j', ∀ v : List (Fin 2), v.length ≤ Kt → ∀ y ∈ V,
        |iteratedPartialDeriv v (ga a) y| ≤ Gb a * (N ^ (2 * β)) ^ Kt := by
      intro a ha v hv y _
      have h1 := Analysis.abs_iterPartial_le_of_cnorm_le
          (by have := (hga a ha).G0_nonneg; positivity)
        ((hga a ha).bound v.length (hv.trans hKt)) v le_rfl y
      rw [hGfb a, hlamβ] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam1 hv) (hGf0 a ha))
    set Ac : R2 → ℝ := fun y ↦ ∑ a ∈ Finset.range (j' + 1),
        (j'.choose a : ℝ) * (ga a y * Pa (j' - a) y) with hAcdef
    set As : R2 → ℝ := fun y ↦ ∑ a ∈ Finset.range (j' + 1),
        (j'.choose a : ℝ) * (ga a y * Qa (j' - a) y) with hAsdef
    have hmemr : ∀ {a}, a ∈ Finset.range (j' + 1) → a ≤ j' :=
      fun ha ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hDeq : ∀ y, D n l q y = Ac y * Real.cos (N * l * R.X t y + Analysis.slotPhase q) -
        As y * Real.sin (N * l * R.X t y + Analysis.slotPhase q) := by
      intro y
      have hgy : ContDiffWithinAt ℝ j' (fun s ↦ g s y) J' t :=
        (((hgS n l q).mono (prod_mono hJ'J le_rfl)).comp (contDiffOn_id.prodMk contDiffOn_const)
          (fun s hs ↦ ⟨hs, mem_univ _⟩) t ht).of_le (by exact_mod_cast le_top)
      have hcy : ContDiffWithinAt ℝ j' (fun s ↦ Real.cos (Pres2.phase R.X N l q s y)) J' t :=
        (((hphS l q).mono (prod_mono hJ'J le_rfl)).comp (contDiffOn_id.prodMk contDiffOn_const)
          (fun s hs ↦ ⟨hs, mem_univ _⟩) t ht).of_le (by exact_mod_cast le_top)
      have hmul := iteratedDerivWithin_mul ht hU' hgy hcy
      have hcos : ∀ a ≤ j', iteratedDerivWithin a (fun s ↦
          Real.cos (Pres2.phase R.X N l q s y)) J' t =
          Real.cos (N * l * R.X t y + Analysis.slotPhase q) * Pa a y -
            Real.sin (N * l * R.X t y + Analysis.slotPhase q) * Qa a y := by
        intro a ha
        have := (hPL a ha).2.2.1 (Analysis.slotPhase q) t ht y
        simpa [Pres2.phase] using this
      change iteratedDerivWithin j' (fun s ↦ g s y * Real.cos (Pres2.phase R.X N l q s y)) J' t = _
      rw [show (fun s ↦ g s y * Real.cos (Pres2.phase R.X N l q s y)) =
        (fun s ↦ g s y) * (fun s ↦ Real.cos (Pres2.phase R.X N l q s y)) from rfl, hmul]
      simp only [hAcdef, hAsdef, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hcos (j' - a) (Nat.sub_le _ _)]
      simp only [hgadef]
      ring
    have hPQsj : ∀ a ∈ Finset.range (j' + 1), ContDiff ℝ ∞ (Pa (j' - a)) ∧
        ContDiff ℝ ∞ (Qa (j' - a)) :=
      fun a _ ↦ hPQs (j' - a) (Nat.sub_le _ _)
    have hAcS : ContDiff ℝ (⊤ : ℕ∞) Ac := ContDiff.sum fun a ha ↦
      contDiff_const.mul (((hga a (hmemr ha)).smooth).mul (hPQsj a ha).1)
    have hAsS : ContDiff ℝ (⊤ : ℕ∞) As := ContDiff.sum fun a ha ↦
      contDiff_const.mul (((hga a (hmemr ha)).smooth).mul (hPQsj a ha).2)
    set Kc : Set R2 := ⋃ a ∈ Finset.range (j' + 1), tsupport (ga a)
    have hKcl : IsClosed Kc := isClosed_biUnion_finset fun a _ ↦ isClosed_tsupport _
    have hKball : Kc ⊆ Metric.ball (0 : R2) ℓ' := Set.iUnion₂_subset fun a ha ↦
        (hga a (hmemr ha)).supp
    have hzero : ∀ (F : ℕ → R2 → ℝ) (y : R2), y ∉ Kc →
        (∑ a ∈ Finset.range (j' + 1), (j'.choose a : ℝ) * (ga a y * F a y)) = 0 := by
      intro F y hy
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have : ga a y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (Set.mem_biUnion ha h)
      rw [this, zero_mul, mul_zero]
    have hAcsupp : tsupport Ac ⊆ Metric.ball (0 : R2) ℓ' :=
      (closure_minimal (fun y hy ↦ by
        by_contra h; exact hy (hzero (fun a ↦ Pa (j' - a)) y h)) hKcl).trans hKball
    have hAssupp : tsupport As ⊆ Metric.ball (0 : R2) ℓ' :=
      (closure_minimal (fun y hy ↦ by
        by_contra h; exact hy (hzero (fun a ↦ Qa (j' - a)) y h)) hKcl).trans hKball
    set A : ℝ := ∑ a ∈ Finset.range (j' + 1),
        (j'.choose a : ℝ) * (2 ^ Kt * (Gb a * (N ^ (2 * β)) ^ Kt) *
      (CPL j' Kt * (1 + N * l * Ξ₀) ^ (j' - a) * 1 * P ^ Kt * ΘX ^ (j' - a)))
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun a ha ↦ by
      have := hGf0 a (hmemr ha); have := hCPL0 j' Kt; have := zero_le_one.trans hΘX1; positivity
    have hAmp : ∀ (F : ℕ → R2 → ℝ), (∀ a ≤ j', ContDiff ℝ ∞ (F a)) →
        (∀ a ≤ j', ∀ w : List (Fin 2), w.length ≤ Kt → ∀ y ∈ V,
          |iteratedPartialDeriv w (F a) y| ≤
              CPL j' Kt * (1 + N * l * Ξ₀) ^ a * 1 * P ^ Kt * ΘX ^ a) →
        ∀ v : List (Fin 2), v.length ≤ Kt → ∀ y ∈ V,
          |iteratedPartialDeriv v (fun y ↦ ∑ a ∈ Finset.range (j' + 1),
              (j'.choose a : ℝ) * (ga a y * F (j' - a) y)) y| ≤ A := by
      intro F hFs hFb v hv y hy
      rw [Analysis.iterPartial_finset_sum _ _ (fun a ha ↦ contDiff_const.mul
        (((hga a (hmemr ha)).smooth).mul (hFs (j' - a) (Nat.sub_le _ _)))) v]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
      rw [Analysis.iterPartial_const_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j'.choose a : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact abs_iteratedPartialDeriv_mul_le V Kt (ga a) (F (j' - a)) _ _ (hga a (hmemr ha)).smooth
        (hFs (j' - a) (Nat.sub_le _ _)) (hgab a (hmemr ha))
          (hFb (j' - a) (Nat.sub_le _ _)) v hv y hy
    have hAcb := hAmp (fun a ↦ Pa a) (fun a ha ↦ (hPQs a ha).1) (fun a ha w hw y hy ↦
        (hPQb a ha w hw y hy).1)
    have hAsb := hAmp (fun a ↦ Qa a) (fun a ha ↦ (hPQs a ha).2) (fun a ha w hw y hy ↦
        (hPQb a ha w hw y hy).2)
    have hNl : N * (l : ℝ) ≠ 0 := mul_ne_zero hNpos.ne' (by positivity)
    have htermC :=
      (corrector_small_aux_term Kt (hQt (Kt + 1)) (hsetup (Kt + 1)) hphase hAcS hAcsupp hA0 hAcb hNl
      (Analysis.slotPhase q)).1
    have htermS :=
      (corrector_small_aux_term Kt (hQt (Kt + 1)) (hsetup (Kt + 1)) hphase hAsS hAssupp hA0 hAsb hNl
      (Analysis.slotPhase q)).2
    have hcont : ∀ {f : R2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → tsupport f ⊆ Metric.ball (0 : R2) ℓ' →
        ∀ (φ : R2 → ℝ), Continuous φ → Integrable (fun y ↦ f y * φ y) volume := by
      intro f hf hfs φ hφ
      refine (hf.continuous.mul hφ).integrable_of_hasCompactSupport ?_
      exact (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) ℓ')
        ((subset_tsupport f).trans (hfs.trans Metric.ball_subset_closedBall))).mul_right
    have hXc : Continuous (R.X t) := (timeRows_recip_aux_slice hτ _ hX t htJ).continuous
    have hθc : Continuous fun y ↦ N * l * R.X t y + Analysis.slotPhase q := by fun_prop
    have hI1 : Integrable (fun y ↦
        Ac y * Real.cos (N * l * R.X t y + Analysis.slotPhase q)) volume :=
      hcont hAcS hAcsupp (fun y ↦ Real.cos (N * l * R.X t y + Analysis.slotPhase q))
        (Real.continuous_cos.comp hθc)
    have hI2 : Integrable (fun y ↦
        As y * Real.sin (N * l * R.X t y + Analysis.slotPhase q)) volume :=
      hcont hAsS hAssupp (fun y ↦ Real.sin (N * l * R.X t y + Analysis.slotPhase q))
        (Real.continuous_sin.comp hθc)
    have hsplit : (∫ x, D n l q x) =
        (∫ y, Ac y * Real.cos (N * l * R.X t y + Analysis.slotPhase q)) -
        ∫ y, As y * Real.sin (N * l * R.X t y + Analysis.slotPhase q) := by
      rw [← integral_sub hI1 hI2]
      exact integral_congr_ae (Filter.Eventually.of_forall hDeq)
    rw [hsplit]
    refine (abs_sub _ _).trans ((add_le_add htermC htermS).trans ?_)
    have hT₀eq :
        T₀ = ((((Nat.ceil (1 / β ^ 2) : ℕ) + 1 : ℕ) : ℝ) *
          ((2 ^ (Nat.ceil (1 / β ^ 2) : ℕ) + 1 : ℕ) : ℝ) * 2) := by
      have hM : p.M = Nat.ceil (1 / β ^ 2) := by simp [LayerParams.M, hpβ]
      simp [hT₀, hM]
    have hN1 : (1 : ℝ) ≤ p.N := (Real.one_le_exp zero_le_one).trans hG.N_ge
    obtain ⟨hES0, hES⟩ := corrCoeff_timeRows_aux_envScale p R n t hN1 hn1 (mul_nonneg hgr hΘ.le)
    have hMXle : |p.gauge Cg ^ 2| ≤ (Real.log N ^ Cg) ^ 2 := by
      rw [abs_of_nonneg (by positivity), hNdef]; exact le_rfl
    have hfin := hNar j' hj'm N p.gammaStar K'.CX P L Lb Ξ₀ (p.gauge Cg ^ 2) (B.nu κ N)
        (R.growth t * p.thetaSeed)
      (envScale p R n t) l hNar' hG.N_ge hG.gammaStar hG.CX (zero_le_one.trans hphase.one_le_γ)
        hphase.CX_pos.le
      hP1 hG.P hBg.P2_le hL1 hLb rfl hMXle hν0 (mul_nonneg hgr hΘ.le) hES0 hES
      (by exact_mod_cast hl1)
    rw [← two_mul, hbnd, hT₀eq]
    exact hfin
  rw [funext hDsum, integral_finsetSum _ (fun n _ ↦ integrable_finsetSum _ fun l _ ↦
      integrable_finsetSum _ fun q _ ↦ hDint n l q)]
  have hbands : ∀ n ∈ Finset.range (p.M + 1), ((piece Pr p R Nprev n).om.L + 1 : ℕ) ≤
      2 ^ p.M + 1 := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · change (Pres2.zero).om.L + 1 ≤ 2 ^ p.M + 1
      simp [Pres2.zero, Analysis.Pres.zero]
    · have h1 := (piece_bands Pr p R Nprev n hn1).2.1
      have h2 : 2 ^ n ≤ 2 ^ p.M :=
        Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
      omega
  calc |∑ n ∈ Finset.range (p.M + 1), ∫ x, ∑ l ∈ Finset.range ((piece Pr p R Nprev n).om.L + 1),
        ∑ q : Fin 2, D n l q x|
      ≤ ∑ n ∈ Finset.range (p.M + 1), |∫ x, ∑ l ∈ Finset.range ((piece Pr p R Nprev n).om.L + 1),
        ∑ q : Fin 2, D n l q x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range (p.M + 1), ((2 ^ p.M + 1 : ℕ) : ℝ) * (2 * bnd) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [integral_finsetSum _ (fun l _ ↦ integrable_finsetSum _ fun q _ ↦ hDint n l q)]
        calc |∑ l ∈ Finset.range ((piece Pr p R Nprev n).om.L + 1), ∫ x, ∑ q : Fin 2, D n l q x|
            ≤ ∑ l ∈ Finset.range ((piece Pr p R Nprev n).om.L + 1), |∫ x, ∑ q : Fin 2, D n l q x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ l ∈ Finset.range ((piece Pr p R Nprev n).om.L + 1), 2 * bnd := by
              refine Finset.sum_le_sum fun l hl ↦ ?_
              rw [integral_finsetSum _ (fun q _ ↦ hDint n l q)]
              calc |∑ q : Fin 2, ∫ x, D n l q x| ≤ ∑ q : Fin 2, |∫ x,
                    D n l q x| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _q : Fin 2, bnd := Finset.sum_le_sum fun q _ ↦ hpacket n hn l hl q
                _ = 2 * bnd := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, Nat.cast_ofNat]
          _ = (((piece Pr p R Nprev n).om.L + 1 : ℕ) : ℝ) * (2 * bnd) := by simp
          _ ≤ ((2 ^ p.M + 1 : ℕ) : ℝ) * (2 * bnd) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hbands n hn) (by positivity)
    _ = T₀ * bnd := by simp [hT₀]; ring
    _ = (L + bbar * B.sigma κ) ^ j' * N ^ (-(Kexp : ℝ)) *
        (B.nu κ N * (R.growth t * p.thetaSeed)) := by
        rw [hbnd]; field_simp

/-- For `j' ≤ i + 1` and `i ≤ m0(β)`, the expansion order `K = 2j' + 3` satisfies `2K + 2 ≤ 2M + 3`,
the condition of `shearDecomp_node_rows`. -/
theorem timeRows_shearDecomp_aux_cap {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 80) {j' i : ℕ}
    (hj' : j' ≤ i + 1)
    (hi : i ≤ Nat.floor (1 / (8 * β)) - 10) : 2 * (2 * j' + 3) + 2 ≤
      2 * Nat.ceil (1 / β ^ 2) + 3 := by
  have hiR : (i : ℝ) ≤ 1 / (8 * β) := by
    have h1 : (i : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by exact_mod_cast hi.trans (Nat.sub_le _ _)
    exact h1.trans (Nat.floor_le (by positivity))
  have hjR : (j' : ℝ) ≤ 1 / (8 * β) + 1 := by
    have : (j' : ℝ) ≤ i + 1 := by exact_mod_cast hj'
    linarith
  have hβinv : (80 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ0]; nlinarith
  have hkey : (2 * (2 * j' + 3) + 2 : ℝ) ≤ 2 * (Nat.ceil (1 / β ^ 2) : ℝ) + 3 := by
    have hsq : 1 / β ^ 2 = (1 / β) * (1 / β) := by rw [sq]; field_simp
    have hM : (1 / β) * (1 / β) ≤ (Nat.ceil (1 / β ^ 2) : ℝ) :=
      le_of_eq_of_le hsq.symm (Nat.le_ceil _)
    have hu2 : 80 * (1 / β) ≤ (1 / β) * (1 / β) := by nlinarith [hβinv]
    have h8 : 1 / (8 * β) = (1 / β) / 8 := by field_simp
    rw [h8] at hjR
    linarith [hjR, hM, hu2, hβinv]
  exact_mod_cast hkey

end Layer
end BoussinesqBlowup
