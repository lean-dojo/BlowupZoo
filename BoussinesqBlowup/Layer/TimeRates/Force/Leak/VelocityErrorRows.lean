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
import BoussinesqBlowup.Layer.Iteration.ExactEquation

public import BoussinesqBlowup.Layer.TimeRates.Force.Corrector
import CAS.CEGA

/-!
# Time rows of the velocity error

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `time_rates_force_good_leak_aux_real_smooth`: The realized vorticity and temperature of a
  presentation with jointly smooth coefficients and phase are jointly smooth, and they vanish
  outside the ball of radius `r` when all coefficients are supported in it.
* `time_rates_force_good_leak_aux_rp_bound`: Arithmetic for the rows of a realized packet with
  geometric envelope rows `a i' t ≤ A0 ρ^i'`: the bound `Crp(i + k) LT (N LT (Γ² + 1))^k Σ_c (N12 LT
  γ (Γ² + 1)(L + P2))^c a(i - c) t` is at most a constant depending on `itop`, `ktop`, `LT` and `Γ`
  times `N^k (N12 L + ρ)^i`.
* `time_rates_force_good_leak_aux_Npow`: Power counting for the leak terms: when `m + j' = m₀ ≤
  1/(8β)` and `M + 1 ≥ 1/β²`, the product `N^m (N^(2β)/N)^(M+1) N^(m+1) N^j' (N N^(-1+β))²` is at
  most `N^(-3)`.
* `time_rates_force_good_leak_aux_Adom`: Dominates the envelope sizes of the pieces by one geometric
  row: `pre (Cωi G^Cωi B^i ϑ N^(2βi)) ≤ pre (Cωm G^Cωm ϑ) (B N^(2β))^i` when `Cωi ≤ Cωm` and `G ≥
  1`.
* `time_rates_force_good_leak_aux_sigma`: Under the gauge hypotheses the growth rate `σ` of the
  background lies between 0 and the gauge `(log N)^Cg`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- A convolution bound: if `f i ≤ A r^i` for `i ≤ n`, then
`Σ_a s^a f(n - a) ≤ (n + 1) A (s + r)^n`. -/
private theorem time_rates_force_good_leak_aux_geo1 (n : ℕ) (f : ℕ → ℝ) (A r s : ℝ) (hA : 0 ≤ A)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hf : ∀ i ≤ n, f i ≤ A * r ^ i) :
    ∑ a ∈ Finset.range (n + 1), s ^ a * f (n - a) ≤ ((n : ℝ) + 1) * A * (s + r) ^ n := by
  have hterm : ∀ a ∈ Finset.range (n + 1), s ^ a * f (n - a) ≤ A * (s + r) ^ n := by
    intro a ha
    have ha' : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    calc s ^ a * f (n - a) ≤ s ^ a * (A * r ^ (n - a)) := mul_le_mul_of_nonneg_left
          (hf _ (Nat.sub_le n a)) (pow_nonneg hs a)
      _ ≤ (s + r) ^ a * (A * (s + r) ^ (n - a)) := by gcongr <;> linarith
      _ = A * (s + r) ^ n := by rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' ha']
  calc ∑ a ∈ Finset.range (n + 1), s ^ a * f (n - a) ≤ ∑ _ ∈ Finset.range (n + 1),
        A * (s + r) ^ n := Finset.sum_le_sum hterm
    _ = ((n : ℝ) + 1) * A * (s + r) ^ n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- The realized vorticity and temperature of a presentation with jointly smooth coefficients and
phase are jointly smooth, and they vanish outside the ball of radius `r` when all coefficients are
supported in it. -/
theorem time_rates_force_good_leak_aux_real_smooth {a b : ℝ} (Xf : ℝ → R2 → ℝ)
    (hX : EnvSmooth (Icc a b) Xf) (N : ℝ) (P : Pres2)
    (hP : ∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc a b) (P.th.g l q) ∧
      EnvSmooth (Icc a b) (P.om.g l q)) :
    (EnvSmooth (Icc a b) (Pres2.realOm Xf N P) ∧ EnvSmooth (Icc a b) (Pres2.realTh Xf N P)) ∧
    ∀ (r : ℝ), (∀ (l : ℕ) (q : Fin 2), ∀ s ∈ Icc a b, tsupport (P.th.g l q s) ⊆
      Metric.ball (0 : R2) r ∧
        tsupport (P.om.g l q s) ⊆ Metric.ball (0 : R2) r) →
      ∀ s ∈ Icc a b, ∀ y, y ∉ Metric.ball (0 : R2) r → Pres2.realOm Xf N P s y = 0 ∧
      Pres2.realTh Xf N P s y = 0 := by
  refine ⟨(time_rates_force_ends_aux_real_smooth Xf N P hX hP).symm, fun r hr s hs y hy ↦ ?_⟩
  have h0 : ∀ (l : ℕ) (q : Fin 2), P.om.g l q s y = 0 ∧ P.th.g l q s y = 0 := fun l q ↦
    ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hy ((hr l q s hs).2 h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hy ((hr l q s hs).1 h)⟩
  simp [Pres2.realOm, Pres2.realTh, h0]

/-- Arithmetic for the rows of a realized packet with geometric envelope rows `a i' t ≤ A0 ρ^i'`:
the bound `Crp(i + k) LT (N LT (Γ² + 1))^k Σ_c (N12 LT γ (Γ² + 1)(L + P2))^c a(i - c) t` is at most
a constant depending on `itop`, `ktop`, `LT` and `Γ` times `N^k (N12 L + ρ)^i`. -/
theorem time_rates_force_good_leak_aux_rp_bound (Crp : ℕ → ℝ) (hCrp1 : ∀ n, 1 ≤ Crp n)
    (hCrpm : ∀ n n', n ≤ n' → Crp n ≤ Crp n') (a : ℕ → ℝ → ℝ) (A0 ρ t : ℝ) (i k itop ktop : ℕ)
    (hi : i ≤ itop) (hk : k ≤ ktop)
    (N N12 LT γ Γ L P2 : ℝ) (hN : 0 < N) (hN12 : 1 ≤ N12) (hLT : 1 ≤ LT) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ Γ) (hΓ : 1 ≤ Γ)
    (hL : 1 ≤ L) (hP2 : 0 ≤ P2) (hP2L : P2 ≤ L) (hρ : 0 ≤ ρ) (hA0 : 0 ≤ A0) (ha0 : ∀ i', 0 ≤ a i' t)
    (ha : ∀ i' ≤ i, a i' t ≤ A0 * ρ ^ i') :
    Crp (i + k) * LT * (N * LT * (Γ ^ 2 + 1)) ^ k *
        ∑ c ∈ Finset.range (i + 1), (N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2)) ^ c * a (i - c) t ≤
      (Crp (itop + ktop) * LT * (2 * LT * Γ ^ 2) ^ k * ((itop : ℝ) + 1) * A0 *
        (4 * Γ ^ 3 * LT) ^ itop) * N ^ k * (N12 * L + ρ) ^ i := by
  have hTph0 : 0 ≤ N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2) := by positivity
  have hsum := time_rates_force_good_leak_aux_geo1 i (fun c ↦ a c t) A0 ρ
      (N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2)) hA0 hρ hTph0 ha
  have hW1 : 1 ≤ 4 * Γ ^ 3 * LT := by
    have h3 : 1 ≤ Γ ^ 3 := one_le_pow₀ hΓ
    have : 1 ≤ Γ ^ 3 * LT := one_le_mul_of_one_le_of_one_le h3 hLT
    linarith
  have hTph : N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2) + ρ ≤ (4 * Γ ^ 3 * LT) * (N12 * L + ρ) := by
    have hΓ21 : 1 ≤ Γ ^ 2 := one_le_pow₀ hΓ
    have h1 : N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2) ≤ N12 * LT * Γ * (2 * Γ ^ 2) * (2 * L) := by
      gcongr
      · linarith
      · linarith
    have h2 : ρ ≤ (4 * Γ ^ 3 * LT) * ρ := le_mul_of_one_le_left hρ hW1
    calc N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2) + ρ ≤ N12 * LT * Γ * (2 * Γ ^ 2) * (2 * L) +
          (4 * Γ ^ 3 * LT) * ρ := add_le_add h1 h2
      _ = (4 * Γ ^ 3 * LT) * (N12 * L + ρ) := by ring
  have hX0 : 0 ≤ N12 * L + ρ := by positivity
  have hpow : (N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2) + ρ) ^ i ≤
      (4 * Γ ^ 3 * LT) ^ itop * (N12 * L + ρ) ^ i :=
    calc (N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2) + ρ) ^ i ≤ ((4 * Γ ^ 3 * LT) * (N12 * L + ρ)) ^ i :=
          pow_le_pow_left₀ (by positivity) hTph i
      _ = (4 * Γ ^ 3 * LT) ^ i * (N12 * L + ρ) ^ i := mul_pow _ _ _
      _ ≤ (4 * Γ ^ 3 * LT) ^ itop * (N12 * L + ρ) ^ i :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hW1 hi) (pow_nonneg hX0 _)
  have hk : (N * LT * (Γ ^ 2 + 1)) ^ k ≤ (2 * LT * Γ ^ 2) ^ k * N ^ k := by
    rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity)
    have hΓ21 : 1 ≤ Γ ^ 2 := one_le_pow₀ hΓ
    have : Γ ^ 2 + 1 ≤ 2 * Γ ^ 2 := by linarith
    calc N * LT * (Γ ^ 2 + 1) ≤
          N * LT * (2 * Γ ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 * LT * Γ ^ 2 * N := by ring
  have hC : Crp (i + k) ≤ Crp (itop + ktop) := hCrpm _ _ (by omega)
  have hi1 : (i : ℝ) + 1 ≤ (itop : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hi
  have hC0 : 0 ≤ Crp (itop + ktop) := le_trans zero_le_one (hCrp1 _)
  calc Crp (i + k) * LT * (N * LT * (Γ ^ 2 + 1)) ^ k *
        ∑ c ∈ Finset.range (i + 1), (N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2)) ^ c * a (i - c) t
      ≤ Crp (itop + ktop) * LT * ((2 * LT * Γ ^ 2) ^ k * N ^ k) *
          (((itop : ℝ) + 1) * A0 * ((4 * Γ ^ 3 * LT) ^ itop * (N12 * L + ρ) ^ i)) := by
        have h0 : 0 ≤ ∑ c ∈ Finset.range (i + 1), (N12 * LT * γ * (Γ ^ 2 + 1) * (L + P2)) ^ c *
            a (i - c) t := by
          exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (pow_nonneg hTph0 _) (ha0 _)
        gcongr
        exact hsum.trans (by gcongr)
    _ = _ := by ring

/-- Power counting for the leak terms: when `m + j' = m₀ ≤ 1/(8β)` and `M + 1 ≥ 1/β²`, the product
`N^m (N^(2β)/N)^(M+1) N^(m+1) N^j' (N N^(-1+β))²` is at most `N^(-3)`. -/
theorem time_rates_force_good_leak_aux_Npow (β : ℝ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 80) (m0 M m j' : ℕ)
    (hmj : m + j' = m0)
    (hm0 : (m0 : ℝ) ≤ 1 / (8 * β)) (hM : 1 / β ^ 2 ≤ (M : ℝ) + 1) (N : ℝ) (hN : 1 ≤ N) :
    N ^ m * (N ^ (2 * β) / N) ^ (M + 1) * N ^ (m + 1) * N ^ j' * (N * N ^ (-1 + β)) *
      (N * N ^ (-1 + β)) ≤ N ^ (-3 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hexpo := two_m0_add_one_sub_le β hβ0 hβ m0 M hm0 hM
  have hq : N ^ (2 * β) / N = N ^ (2 * β - 1) := by rw [Real.rpow_sub_one hN0.ne']
  have hNb : N * N ^ (-1 + β) = N ^ β := by cas
  rw [hNb, hq, ← Real.rpow_mul_natCast hN0.le, ← Real.rpow_natCast N m,
      ← Real.rpow_natCast N (m + 1),
    ← Real.rpow_natCast N j', ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0,
      ← Real.rpow_add hN0,
    ← Real.rpow_add hN0]
  apply Real.rpow_le_rpow_of_exponent_le hN
  have hmr : (m : ℝ) + (j' : ℝ) = m0 := by exact_mod_cast hmj
  push_cast
  linarith

/-- Dominates the envelope sizes of the pieces by one geometric row:
`pre (Cωi G^Cωi B^i ϑ N^(2βi)) ≤ pre (Cωm G^Cωm ϑ) (B N^(2β))^i` when `Cωi ≤ Cωm` and `G ≥ 1`. -/
theorem time_rates_force_good_leak_aux_Adom (p : LayerParams) (pre Cωi Cωm G B ϑ : ℝ) (i : ℕ)
    (hpre : 0 ≤ pre) (hC0 : 0 ≤ Cωi)
    (hC : Cωi ≤ Cωm) (hG : 1 ≤ G) (hB : 0 ≤ B) (hϑ : 0 ≤ ϑ) :
    pre * (Cωi * G ^ Cωi * B ^ i * ϑ * lamPow p i) ≤
      pre * (Cωm * G ^ Cωm * ϑ) * (B * p.N ^ (2 * p.β)) ^ i := by
  have hN0 := p.N_pos.le
  have hlam : lamPow p i = (p.N ^ (2 * p.β)) ^ i := by
    unfold lamPow; rw [← Real.rpow_mul_natCast hN0]
  have hGe : G ^ Cωi ≤ G ^ Cωm := Real.rpow_le_rpow_of_exponent_le hG hC
  rw [hlam, mul_pow]
  have h1 : Cωi * G ^ Cωi ≤ Cωm * G ^ Cωm :=
    mul_le_mul hC hGe (Real.rpow_nonneg (by linarith) _) (hC0.trans hC)
  have h2 : Cωi * G ^ Cωi * B ^ i * ϑ * (p.N ^ (2 * p.β)) ^ i ≤
      Cωm * G ^ Cωm * B ^ i * ϑ * (p.N ^ (2 * p.β)) ^ i :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (pow_nonneg hB _)) hϑ)
      (pow_nonneg (Real.rpow_nonneg hN0 _) _)
  calc pre * (Cωi * G ^ Cωi * B ^ i * ϑ * (p.N ^ (2 * p.β)) ^ i) ≤
        pre * (Cωm * G ^ Cωm * B ^ i * ϑ * (p.N ^ (2 * p.β)) ^ i) :=
        mul_le_mul_of_nonneg_left h2 hpre
    _ = pre * (Cωm * G ^ Cωm * ϑ) * (B ^ i * (p.N ^ (2 * p.β)) ^ i) := by ring

/-- Under the gauge hypotheses the growth rate `σ` of the background lies between 0 and the gauge
`(log N)^Cg`. -/
theorem time_rates_force_good_leak_aux_sigma {κ : ℝ} (p : LayerParams) (B : Background)
    (K : S4Const) (Nprev Cg : ℝ)
    (hG : GaugeHyp κ p B K Nprev Cg) : 0 ≤ B.sigma κ ∧ B.sigma κ ≤ p.gauge Cg := by
  obtain ⟨_, hκ, -⟩ := hG.kappa
  obtain ⟨hA1, hA⟩ := hG.Aflat
  have hΓ0 : 0 ≤ p.gauge Cg := le_trans zero_le_one (le_trans hA1 hA)
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  unfold Background.sigma
  calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) :=
        Real.sqrt_le_sqrt (mul_le_mul hκ hA (le_trans zero_le_one hA1) hΓ0)
    _ = p.gauge Cg := Real.sqrt_mul_self hΓ0

end Layer
end BoussinesqBlowup
