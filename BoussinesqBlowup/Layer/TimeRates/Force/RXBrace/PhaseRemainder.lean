/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.WithinExtension

public import BoussinesqBlowup.Layer.TimeRates.Force.RXBrace.Brace

/-!
# Time rows of the phase remainder

The Taylor remainder `RX` of the advected phase has time rows, bounded from the time rows of the
jets of the background velocity `B.U` and of the phase coefficients `Xt`
(`time_rates_force_good_RX_aux_rows`). The planar and the ring recipes share it.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Time rows of the Taylor remainder `RX` of the advected phase, from time rows of the jets of the
background velocity `B.U` and of the phase coefficients `Xt`. The planar and the ring recipes share
it. -/
theorem time_rates_force_good_RX_aux_rows {B : Background} {M j : ℕ} {Xt : ℝ → Analysis.Poly M}
    {L P MX cX : ℝ}
    (hab : B.tIn < B.τ) (hcX1 : 1 ≤ cX) (hP1 : 1 ≤ P) (hL1 : 1 ≤ L) (hMX0 : 0 ≤ MX)
    (hXtC : ContDiffOn ℝ ∞ Xt (Icc B.tIn B.τ))
    (hXsp : ∀ j' ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ, ∀ ij : Analysis.Idx M,
      |iteratedDerivWithin j' Xt (Icc B.tIn B.τ) t ij| ≤
      rowG cX j' * (L + P ^ 2) ^ j' * P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) * MX)
    (hvj : ∀ (m : Fin 2) (a b : ℕ),
      ContDiffOn ℝ ∞ (fun s ↦ Analysis.vjet (B.U s) m a b) (Icc B.tIn B.τ))
    (hvjb : ∀ (m : Fin 2) (a b : ℕ), a + b ≤ M → ∀ n ≤ j, ∀ t ∈ Icc B.tIn B.τ,
      |iteratedDerivWithin n (fun s ↦ Analysis.vjet (B.U s) m a b) (Icc B.tIn B.τ) t| ≤
          P ^ (M + 1) * L ^ n)
    (hdeg : ∀ s ∈ Icc B.tIn B.τ, ∀ k : Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M,
      ((if ((k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ)) then
          Analysis.vjet (B.U s) k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) /
          ((Nat.factorial (k.2.1.2 : ℕ) : ℝ) *
            (Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) : ℝ)) else 0) *
          (Xt s k.2.2 / ((Nat.factorial (k.2.2.val.1 : ℕ) : ℝ) *
            (Nat.factorial (k.2.2.val.2 : ℕ) : ℝ))) *
          (if k.1 = 0 then ((k.2.2.val.1 : ℕ) : ℝ) else ((k.2.2.val.2 : ℕ) : ℝ))) ≠ 0 →
      (if k.1 = 0 then (k.2.1.2 : ℕ) + ((k.2.2.val.1 : ℕ) - 1) else (k.2.1.2 : ℕ) + (k.2.2.val.1 :
          ℕ)) +
        (if k.1 =
          0 then
          ((k.2.1.1 : ℕ) - k.2.1.2) +
           (k.2.2.val.2 : ℕ) else ((k.2.1.1 : ℕ) - k.2.1.2) + ((k.2.2.val.2 : ℕ) - 1)) ≤
          2 * M - 1)
    (RX : ℝ → R2 → ℝ) (hRXdef : ∀ s x, RX s x = advect (B.PMU M s) (Analysis.Poly.eval (Xt s)) x -
      Analysis.taylorTrunc M (advect (B.PMU M s) (Analysis.Poly.eval (Xt s))) x) :
    EnvSmooth (Icc B.tIn B.τ) RX ∧
    ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ (v : List (Fin 2)), ∀ y ∈ Metric.ball (0 : R2) (2 * ρ),
        |iteratedPartialDeriv v (fun x ↦
            iteratedDerivWithin i (fun s ↦ RX s x) (Icc B.tIn B.τ) t) y| ≤
          2 * (((M : ℝ) + 1) * ((M : ℝ) + 1)) * ((M : ℝ) + 1) ^ 2 *
            (((2 * (M : ℝ)) + 1) ^ (2 * M) * ((2 * (M : ℝ)) + 1) ^ (2 * M) * 2 ^ (2 * M)) *
              ((M : ℝ) + 1) *
            P ^ (2 * M + 1) * rowG (2 * cX) i * (L + P ^ 2) ^ i * MX * ρ ^
              ((M : ℤ) + 1 - v.length) := by
  obtain ⟨K1, hK1⟩ : ∃ x : ℝ, x = ((2 * (M : ℝ)) + 1) ^ (2 * M) * ((2 * (M : ℝ)) + 1) ^ (2 * M) *
      2 ^ (2 * M) := ⟨_, rfl⟩
  obtain ⟨Nι, hNι⟩ : ∃ x : ℝ, x = 2 * (((M : ℝ) + 1) * ((M : ℝ) + 1)) * ((M : ℝ) + 1) ^ 2 :=
    ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  rw [← hK1, ← hNι]
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hLL : L ≤ L + P ^ 2 := le_add_of_nonneg_right (by positivity)
  have hGc : ∀ idx : Analysis.Idx M, ContDiffOn ℝ ∞ (fun s ↦ Xt s idx) (Icc B.tIn B.τ) := fun idx ↦
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Analysis.Idx M ↦ ℝ) idx).contDiff.comp_contDiffOn hXtC
  have hGb : ∀ (idx : Analysis.Idx M), ∀ n ≤ j, ∀ t ∈ Icc B.tIn B.τ,
      |iteratedDerivWithin n (fun s ↦ Xt s idx) (Icc B.tIn B.τ) t| ≤
          rowG cX n * (L + P ^ 2) ^ n * P ^ M * MX := by
    intro idx n hn t ht
    have e : iteratedDerivWithin n (fun s ↦ Xt s idx) (Icc B.tIn B.τ) t =
        iteratedDerivWithin n Xt (Icc B.tIn B.τ) t idx :=
      timeRows_Xt_aux_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Analysis.Idx M ↦ ℝ) idx)
        ((hXtC t ht).of_le (hle n)) hU ht
    rw [e]
    refine (hXsp n (by omega) t ht idx).trans ?_
    have hr0 : 0 ≤ rowG cX n := by unfold rowG; exact pow_nonneg (by linarith) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hP1 (by have := idx.property; omega)) (by positivity)) hMX0
  obtain ⟨f1, hf1⟩ : ∃ f : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℝ → ℝ, f =
      fun k s ↦
      (if ((k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ)) then
        Analysis.vjet (B.U s) k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) /
        ((Nat.factorial (k.2.1.2 : ℕ) : ℝ) * (Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) : ℝ)) else
          0) := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℝ → ℝ, f =
      fun k s ↦
      Xt s k.2.2 / ((Nat.factorial (k.2.2.val.1 : ℕ) : ℝ) * (Nat.factorial (k.2.2.val.2 : ℕ) :
          ℝ)) :=
        ⟨_, rfl⟩
  obtain ⟨f3, hf3⟩ : ∃ f : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℝ, f =
      fun k : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) ↦
      (if k.1 = (0 : Fin 2) then
        (((k.2.2.val.1 : Fin (M + 1)) : ℕ) : ℝ) else (((k.2.2.val.2 : Fin (M + 1)) : ℕ) : ℝ)) :=
        ⟨_, rfl⟩
  obtain ⟨Pf, hPf⟩ : ∃ f : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℕ, f =
      fun k : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) ↦
      (if k.1 = (0 : Fin 2) then
        (k.2.1.2 : ℕ) + ((k.2.2.val.1 : ℕ) - 1) else (k.2.1.2 : ℕ) + (k.2.2.val.1 : ℕ)) := ⟨_, rfl⟩
  obtain ⟨Qf, hQf⟩ : ∃ f : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℕ, f =
      fun k : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) ↦
      (if k.1 = (0 : Fin 2) then
        ((k.2.1.1 : ℕ) - k.2.1.2) +
         (k.2.2.val.2 : ℕ) else ((k.2.1.1 : ℕ) - k.2.1.2) + ((k.2.2.val.2 : ℕ) - 1)) :=
    ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ f : (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) → ℝ → ℝ, f =
      fun k s ↦
      if Pf k + Qf k ≤ M then 0 else f1 k s * f2 k s * f3 k := ⟨_, rfl⟩
  have hRX : ∀ s x, RX s x = ∑ k, C' k s * Analysis.monom (Pf k) (Qf k) x := by
    intro s x
    have hF : advect (Analysis.taylorTruncVec M (B.U s)) (Analysis.Poly.eval (Xt s)) =
        fun x ↦ ∑ k, (f1 k s * f2 k s * f3 k) * Analysis.monom (Pf k) (Qf k) x := by
      funext x
      rw [advect_taylorTruncVec_eq_sum M (B.U s) (Xt s) x]
      simp only [hf1, hf2, hf3, hPf, hQf]
    rw [hRXdef]
    change advect (Analysis.taylorTruncVec M (B.U s)) (Analysis.Poly.eval (Xt s)) x -
      Analysis.taylorTrunc M (advect (Analysis.taylorTruncVec M (B.U s))
        (Analysis.Poly.eval (Xt s))) x = _
    rw [hF, Analysis.LA8_aux1 M _ _ (fun _ _ ↦ Analysis.const_mul_monom_contDiff _ _ _)]
    simp only [Analysis.LA8_aux2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hC']
    split_ifs <;> ring
  have hf1s : ∀ k, ContDiffOn ℝ ∞ (f1 k) (Icc B.tIn B.τ) := by
    intro k; rw [hf1]
    by_cases hji : (k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ)
    · simp only [ite_eq_left hji]; exact (hvj _ _ _).div_const _
    · simp only [ite_eq_right hji]; exact contDiffOn_const
  have hf2s : ∀ k, ContDiffOn ℝ ∞ (f2 k) (Icc B.tIn B.τ) := fun k ↦ by
    rw [hf2]; exact (hGc _).div_const _
  have hCs : ∀ k, ContDiffOn ℝ ∞ (C' k) (Icc B.tIn B.τ) := by
    intro k; rw [hC']
    by_cases hd : Pf k + Qf k ≤ M
    · simp only [ite_eq_left hd]; exact contDiffOn_const
    · simp only [ite_eq_right hd]; exact ((hf1s k).mul (hf2s k)).mul contDiffOn_const
  have hRXs : EnvSmooth (Icc B.tIn B.τ) RX := by
    have e : (fun z : ℝ × R2 ↦ RX z.1 z.2) = fun z ↦
        ∑ k, C' k z.1 * Analysis.monom (Pf k) (Qf k) z.2 := by
      grind
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ RX z.1 z.2) (Icc B.tIn B.τ ×ˢ univ)
    rw [e]
    refine ContDiffOn.sum fun k _ ↦ ?_
    exact ((hCs k).comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1).mul
      ((Analysis.monom_contDiff _ _).comp contDiff_snd).contDiffOn
  refine ⟨hRXs, fun i hi t ht ρ hρ hρ1 v y hy ↦ ?_⟩
  have hslice : (fun x ↦ iteratedDerivWithin i (fun s ↦ RX s x) (Icc B.tIn B.τ) t) =
      fun x ↦ ∑ k, iteratedDerivWithin i (C' k) (Icc B.tIn B.τ) t *
        Analysis.monom (Pf k) (Qf k) x := by
    funext x
    rw [show (fun s ↦ RX s x) = fun s ↦
        ∑ k, C' k s * Analysis.monom (Pf k) (Qf k) x from funext fun s ↦
        hRX s x,
      iteratedDerivWithin_fun_sum ht hU (fun k _ ↦
        ((hCs k t ht).of_le (hle i)).mul contDiffWithinAt_const)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact iteratedDerivWithin_mul_const ht hU ((hCs k t ht).of_le (hle i)) _
  rw [hslice]
  have hfac : ∀ a b : ℕ, (1 : ℝ) ≤ (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) := fun a b ↦ by
    have h1 : (1 : ℝ) ≤ Nat.factorial a := by exact_mod_cast Nat.factorial_pos _
    have h2 : (1 : ℝ) ≤ Nat.factorial b := by exact_mod_cast Nat.factorial_pos _
    nlinarith
  have hf1b : ∀ k, ∀ n ≤ j, |iteratedDerivWithin n (f1 k) (Icc B.tIn B.τ) t| ≤
      P ^ (M + 1) * L ^ n := by
    intro k n hn
    rw [hf1]
    by_cases hji : (k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ)
    · simp only [ite_eq_left hji, div_eq_mul_inv]
      rw [iteratedDerivWithin_mul_const ht hU (((hvj _ _ _) t ht).of_le (hle n)), abs_mul]
      have h1 := hvjb k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) (by omega) n hn t ht
      have h2 : |((Nat.factorial (k.2.1.2 : ℕ) : ℝ) *
          (Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) : ℝ))⁻¹| ≤ 1 := by
        rw [abs_inv, abs_of_pos (lt_of_lt_of_le one_pos (hfac _ _))]
        exact inv_le_one_of_one_le₀ (hfac _ _)
      calc _ ≤ P ^ (M + 1) * L ^ n * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
    · simp only [ite_eq_right hji]
      rw [iteratedDerivWithin_const]
      split_ifs <;> simp only [abs_zero] <;> positivity
  have hf2b : ∀ k, ∀ n ≤ j, |iteratedDerivWithin n (f2 k) (Icc B.tIn B.τ) t| ≤
      rowG cX n * (L + P ^ 2) ^ n * P ^ M * MX := by
    intro k n hn
    rw [hf2]
    simp only [div_eq_mul_inv]
    rw [iteratedDerivWithin_mul_const ht hU (((hGc _) t ht).of_le (hle n)), abs_mul]
    have h2 : |((Nat.factorial (k.2.2.val.1 : ℕ) : ℝ) *
        (Nat.factorial (k.2.2.val.2 : ℕ) : ℝ))⁻¹| ≤ 1 := by
      rw [abs_inv, abs_of_pos (lt_of_lt_of_le one_pos (hfac _ _))]
      exact inv_le_one_of_one_le₀ (hfac _ _)
    have hr0 : 0 ≤ rowG cX n := by unfold rowG; exact pow_nonneg (by linarith) _
    calc _ ≤ rowG cX n * (L + P ^ 2) ^ n * P ^ M * MX * 1 := mul_le_mul (hGb _ n hn t ht) h2
          (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hf3b : ∀ k, |f3 k| ≤ (M : ℝ) + 1 := by
    intro k; simp only [hf3]
    split_ifs
    · rw [Nat.abs_cast]
      have : ((k.2.2.val.1 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : (k.2.2.val.1 : ℕ) ≤ M)
      linarith
    · rw [Nat.abs_cast]
      have : ((k.2.2.val.2 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : (k.2.2.val.2 : ℕ) ≤ M)
      linarith
  have hrG2 : ∀ n, 2 ^ n * rowG cX n ≤ rowG (2 * cX) n := by
    intro n
    unfold rowG
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_)
        (pow_nonneg (by linarith) _)
    nlinarith
  have hKc0 : 0 ≤ rowG (2 * cX) i * (L + P ^ 2) ^ i * P ^ (2 * M + 1) * MX * ((M : ℝ) + 1) := by
    have : 0 ≤ rowG (2 * cX) i := by unfold rowG; exact pow_nonneg (by linarith) _
    positivity
  have hcoef : ∀ k, |iteratedDerivWithin i (fun s ↦ f1 k s * f2 k s * f3 k) (Icc B.tIn B.τ) t| ≤
      rowG (2 * cX) i * (L + P ^ 2) ^ i * P ^ (2 * M + 1) * MX * ((M : ℝ) + 1) := by
    intro k
    have h1c : ContDiffWithinAt ℝ i (f1 k) (Icc B.tIn B.τ) t := ((hf1s k) t ht).of_le (hle i)
    have h2c : ContDiffWithinAt ℝ i (f2 k) (Icc B.tIn B.τ) t := ((hf2s k) t ht).of_le (hle i)
    rw [iteratedDerivWithin_mul_const ht hU (h1c.mul h2c), abs_mul,
      show (fun s ↦ f1 k s * f2 k s) = f1 k * f2 k from rfl, iteratedDerivWithin_mul ht hU h1c h2c]
    have hr2 : 0 ≤ rowG (2 * cX) i := by unfold rowG; exact pow_nonneg (by linarith) _
    refine mul_le_mul ?_ (hf3b k) (abs_nonneg _) (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ a ∈ Finset.range (i + 1),
        |(i.choose a : ℝ) * iteratedDerivWithin a (f1 k) (Icc B.tIn B.τ) t *
        iteratedDerivWithin (i - a) (f2 k) (Icc B.tIn B.τ) t| ≤
        (i.choose a : ℝ) * (rowG cX i * (L + P ^ 2) ^ i * P ^ (2 * M + 1) * MX) := by
      intro a ha
      have hai : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [abs_mul, abs_mul, Nat.abs_cast]
      have h1 := hf1b k a (hai.trans hi)
      have h2 := hf2b k (i - a) (by omega)
      have hr0 : 0 ≤ rowG cX (i - a) := by unfold rowG; exact pow_nonneg (by linarith) _
      have hrm : rowG cX (i - a) ≤ rowG cX i :=
        pow_le_pow_right₀ hcX1 (Nat.pow_le_pow_left (by omega) 2)
      have hLa : L ^ a * (L + P ^ 2) ^ (i - a) ≤ (L + P ^ 2) ^ i := by
        calc L ^ a * (L + P ^ 2) ^ (i - a) ≤ (L + P ^ 2) ^ a * (L + P ^ 2) ^ (i - a) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL0 hLL a) (by positivity)
          _ = (L + P ^ 2) ^ i := by rw [← pow_add, Nat.add_sub_cancel' hai]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc |iteratedDerivWithin a (f1 k) (Icc B.tIn B.τ) t| * |iteratedDerivWithin (i - a) (f2 k)
            (Icc B.tIn B.τ) t|
          ≤ (P ^ (M + 1) * L ^ a) * (rowG cX (i - a) * (L + P ^ 2) ^ (i - a) * P ^ M * MX) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = rowG cX (i - a) * (L ^ a * (L + P ^ 2) ^ (i - a)) *
            (P ^ (M + 1) * P ^ M) * MX := by ring
        _ ≤ rowG cX i * (L + P ^ 2) ^ i * (P ^ (M + 1) * P ^ M) * MX := by
            apply mul_le_mul_of_nonneg_right _ hMX0
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul hrm hLa (by positivity) (hr0.trans hrm)
        _ = rowG cX i * (L + P ^ 2) ^ i * P ^ (2 * M + 1) * MX := by rw [← pow_add]; ring_nf
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    have hr0 : 0 ≤ (L + P ^ 2) ^ i * P ^ (2 * M + 1) * MX := by positivity
    calc (2 : ℝ) ^ i * (rowG cX i * (L + P ^ 2) ^ i * P ^ (2 * M + 1) * MX)
        = (2 ^ i * rowG cX i) * ((L + P ^ 2) ^ i * P ^ (2 * M + 1) * MX) := by ring
      _ ≤ rowG (2 * cX) i * ((L + P ^ 2) ^ i * P ^ (2 * M + 1) * MX) :=
        mul_le_mul_of_nonneg_right (hrG2 i) hr0
      _ = _ := by ring
  have hc : ∀ k, iteratedDerivWithin i (C' k) (Icc B.tIn B.τ) t ≠ 0 →
      |iteratedDerivWithin i (C' k) (Icc B.tIn B.τ) t| ≤ rowG (2 * cX) i * (L + P ^ 2) ^ i * P ^
          (2 * M + 1) * MX * ((M : ℝ) + 1) ∧
        M < Pf k + Qf k ∧ Pf k + Qf k ≤ 2 * M := by
    intro k hk
    by_cases hd : Pf k + Qf k ≤ M
    · exfalso; apply hk
      have : C' k = fun _ ↦ 0 := by funext s; rw [hC']; simp only [ite_eq_left hd]
      rw [this, iteratedDerivWithin_const]; split_ifs <;> rfl
    have hCk : C' k = fun s ↦ f1 k s * f2 k s * f3 k := by
      funext s; rw [hC']; simp only [ite_eq_right hd]
    have hex : ∃ s ∈ Icc B.tIn B.τ, f1 k s * f2 k s * f3 k ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hk
      rw [hCk]
      exact iteratedDerivWithin_eq_zero_of_eqOn_zero ht i hnone
    obtain ⟨s, hs, hne⟩ := hex
    have hne' :
        ((if ((k.2.1.2 : ℕ) ≤ (k.2.1.1 : ℕ)) then
          Analysis.vjet (B.U s) k.1 k.2.1.2 ((k.2.1.1 : ℕ) - k.2.1.2) /
        ((Nat.factorial (k.2.1.2 : ℕ) : ℝ) *
          (Nat.factorial ((k.2.1.1 : ℕ) - k.2.1.2) : ℝ)) else 0) *
        (Xt s k.2.2 / ((Nat.factorial (k.2.2.val.1 : ℕ) : ℝ) * (Nat.factorial (k.2.2.val.2 : ℕ) :
            ℝ))) *
        (if k.1 = 0 then ((k.2.2.val.1 : ℕ) : ℝ) else ((k.2.2.val.2 : ℕ) : ℝ))) ≠ 0 := by grind
    have hle' := hdeg s hs k hne'
    have hle2 : Pf k + Qf k ≤ 2 * M - 1 := by rw [hPf, hQf]; exact hle'
    refine ⟨?_, by omega, by omega⟩
    rw [hCk]; exact hcoef k
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦
      ∑ k, iteratedDerivWithin i (C' k) (Icc B.tIn B.τ) t * Analysis.monom (Pf k) (Qf k) x) :=
    ContDiff.sum fun k _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  rw [Analysis.iterPartial_eq_mixedPartial (hsmooth.of_le (hle v.length)) v le_rfl]
  have hyn : ‖y‖ ≤ 2 * ρ := by
    have : dist y 0 < 2 * ρ := hy
    rw [dist_zero_right] at this
    exact this.le
  have hcnt := PDE.count_zero_add_count_one v
  refine (abs_mixedPartial_sum_monom_le _ Pf Qf M _ ρ hKc0 hρ hρ1 hc
      (v.count 0) (v.count 1) y hyn).trans ?_
  rw [hcnt]
  have hcard : (Fintype.card (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) : ℝ) ≤ Nι := by
    have h1 : Fintype.card (Analysis.Idx M) ≤ (M + 1) ^ 2 := by
      calc Fintype.card (Analysis.Idx M) ≤
            Fintype.card (Fin (M + 1) × Fin (M + 1)) := Fintype.card_subtype_le _
        _ = (M + 1) ^ 2 := by simp [pow_two]
    have h2 : Fintype.card (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) ≤
        2 * ((M + 1) * (M + 1)) * (M + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      rw [mul_assoc 2]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    rw [hNι]
    exact_mod_cast h2
  have hK1p : ((2 * (M : ℝ)) + 1) ^ (2 * M) * ((2 * (M : ℝ)) + 1) ^ (2 * M) * 2 ^ (2 * M) =
      K1 := by rw [hK1]
  have hr0 : 0 ≤ rowG (2 * cX) i := by unfold rowG; exact pow_nonneg (by linarith) _
  calc (Fintype.card (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) : ℝ) *
        (rowG (2 * cX) i * (L + P ^ 2) ^ i * P ^ (2 * M + 1) * MX * ((M : ℝ) + 1) *
          ((2 * (M : ℝ)) + 1) ^ (2 * M) * ((2 * (M : ℝ)) + 1) ^ (2 * M) * 2 ^ (2 * M)) *
        ρ ^ ((M : ℤ) + 1 - (v.length : ℕ))
      = (Fintype.card (Fin 2 × (Fin (M + 1) × Fin (M + 1)) × Analysis.Idx M) : ℝ) *
        ((((2 * (M : ℝ)) + 1) ^ (2 * M) * ((2 * (M : ℝ)) + 1) ^ (2 * M) * 2 ^ (2 * M)) *
          ((M : ℝ) + 1)) *
        (P ^ (2 * M + 1) * rowG (2 * cX) i * (L + P ^ 2) ^ i * MX * ρ ^
          ((M : ℤ) + 1 - (v.length : ℕ))) := by ring
    _ ≤ Nι * (K1 * ((M : ℝ) + 1)) *
        (P ^ (2 * M + 1) * rowG (2 * cX) i * (L + P ^ 2) ^ i * MX * ρ ^
          ((M : ℤ) + 1 - (v.length : ℕ))) := by
        rw [hK1p]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity))
            (by positivity)
    _ = Nι * K1 * ((M : ℝ) + 1) * P ^ (2 * M + 1) * rowG (2 * cX) i * (L + P ^ 2) ^ i * MX *
        ρ ^ ((M : ℤ) + 1 - v.length) := by ring

end Layer
end BoussinesqBlowup
