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
import BoussinesqBlowup.Layer.TimeRates.Force.Corrector.RealPacket

public import BoussinesqBlowup.Layer.TimeRates.Force.RXBrace.PhaseRemainder

/-!
# Time rates of the RX term

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `time_rates_force_good_RX_aux_fin`: Final arithmetic for the `RX` term: when
  `1 + β + k - 2β(Mβ + 1) ≤ -3`, `ρ ≤ G N^(-2β)`, the amplitude is `E1 ≤ 2N^(-1+β)` and the
  constants are absorbed by `N^(7/4)`, the temperature contribution and `4 · 2ρ` times the vorticity
  contribution of the `RX` term are each at most `L^j' N^(-1/4) / 16`.
* `time_rates_force_good_RX_aux_absorb`: The polylogarithmic absorption of the constants in the
  bound on the corrected `RX` force: once every gauge factor is bounded by `G' = lg ^ |Cg|`, the
  product of the constants is a fixed power of `lg`.
* `time_rates_force_good_RX_aux_twist`: Envelope rows of the packet pair `P'` whose amplitudes are
  those of `Q` times the phase speed `∓ N l RX`, from the envelope rows of `Q` and the rows of `RX`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Multiplying an envelope by a constant `c` multiplies its size by `|c|`. -/
private theorem time_rates_force_good_RX_aux_envCmul {f : R2 → ℝ} {ℓ' G0 lam Nl : ℝ}
    {imax : ℕ} (c : ℝ)
    (h : EnvHyp f ℓ' G0 lam Nl imax) : EnvHyp (fun x ↦ c * f x) ℓ' (|c| * G0) lam Nl imax := by
  refine ⟨contDiff_const.mul h.smooth, ?_, mul_nonneg (abs_nonneg c) h.G0_nonneg, h.one_le_lam,
      h.lam_le, h.lam_ell,
    fun i hi ↦ ?_⟩
  · exact (tsupport_mul_subset_right (f := fun _ : R2 ↦ c) (g := f)).trans h.supp
  · have hl0 : 0 ≤ G0 * lam ^ i := mul_nonneg h.G0_nonneg
        (pow_nonneg (by linarith [h.one_le_lam]) _)
    rw [← Analysis.cnormOn_univ]
    have h' :=
      Evolution.cnormOn_const_mul_le c ((Analysis.cnormOn_univ i f).le.trans (h.bound i hi))
    refine h'.trans (le_of_eq ?_)
    congr 1; ring

/-- Envelope time rows of a product `g r`: if `g` has envelope time rows `G` and the derivatives of
`∂_t^n r` on the ball of radius `2ℓ'` are at most `Br n t λ^|v|`, then `g r` has envelope time rows
with sizes `2^imax Σ_i C(n, i) G i t Br(n - i) t`. -/
private theorem time_rates_force_good_RX_aux_env {a b : ℝ} (hab : a < b) {g r : ℝ → R2 → ℝ}
    {ℓ' lam Nl : ℝ} {jm imax : ℕ}
    {G Br : ℕ → ℝ → ℝ} (hg : EnvTimeRows (Icc a b) g ℓ' G lam Nl jm imax)
    (hr : EnvSmooth (Icc a b) r)
    (hBr : ∀ n t, 0 ≤ Br n t)
    (hrb : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ (v : List (Fin 2)), v.length ≤ imax →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ r s x) (Icc a b) t) y| ≤
          Br n t * lam ^ v.length) :
    EnvTimeRows (Icc a b) (fun s x ↦ g s x * r s x) ℓ'
      (fun n t ↦ 2 ^ imax * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (G i t * Br (n - i) t))
          lam Nl jm imax := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨hg.1.mul hr, fun n hn t ht ↦ ?_⟩
  have hLeib : (fun x ↦ iteratedDerivWithin n (fun s ↦ g s x * r s x) (Icc a b) t) =
      fun x ↦ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ g s x) (Icc a b) t * iteratedDerivWithin (n - i)
          (fun s ↦ r s x) (Icc a b) t) := by
    funext x
    have hgx : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ g s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab g hg.1 x) t ht).of_le (by exact_mod_cast le_top)
    have hrx : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ r s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab r hr x) t ht).of_le (by exact_mod_cast le_top)
    have hmul := iteratedDerivWithin_mul ht hU hgx hrx
    have hfg : (fun s ↦ g s x * r s x) = (fun s ↦ g s x) * (fun s ↦ r s x) := rfl
    rw [hfg, hmul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hLeib]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      EnvHyp (fun x ↦ (n.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ g s x) (Icc a b) t * iteratedDerivWithin (n - i)
          (fun s ↦ r s x) (Icc a b) t)) ℓ'
        ((n.choose i : ℝ) * (2 ^ imax * G i t * Br (n - i) t)) lam Nl imax := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hEi := hg.2 i (hi'.trans hn) t ht
    have hri : ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin (n - i) (fun s ↦ r s x) (Icc a b) t) :=
      timeRows_mul_fun_aux_xsmooth hab r hr (n - i) t ht
    have hprod := envHyp_mul hEi hri (hBr (n - i) t)
        (hrb (n - i) ((Nat.sub_le n i).trans hn) t ht)
    have h := time_rates_force_good_RX_aux_envCmul (n.choose i : ℝ) hprod
    rwa [Nat.abs_cast] at h
  have href := hg.2 0 (Nat.zero_le _) t ht
  have hsum : ∀ m ≤ n + 1, EnvHyp (fun x ↦ ∑ i ∈ Finset.range m, (n.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ g s x) (Icc a b) t * iteratedDerivWithin (n - i)
          (fun s ↦ r s x) (Icc a b) t)) ℓ'
        (∑ i ∈ Finset.range m, (n.choose i : ℝ) * (2 ^ imax * G i t * Br (n - i) t))
          lam Nl imax := by
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact envHyp_zero href
    | succ m ih =>
      have ih' := ih (by omega)
      simp only [Finset.sum_range_succ]
      exact envHyp_add ih' (hterm m (Finset.mem_range.mpr (by omega)))
  refine envHyp_mono_size (hsum (n + 1) le_rfl) (le_of_eq ?_)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A convolution bound: `Σ_a (L t₀)^a K (L v₀)^(n-a) ≤ (n + 1) K L^n (t₀ v₀)^n` for
`t₀, v₀ ≥ 1`. -/
private theorem time_rates_force_good_RX_aux_mix (n : ℕ) (L t₀ v₀ K : ℝ) (hL : 0 ≤ L) (ht : 1 ≤ t₀)
    (hv : 1 ≤ v₀) (hK : 0 ≤ K) :
    ∑ a ∈ Finset.range (n + 1), (L * t₀) ^ a * (K * (L * v₀) ^ (n - a)) ≤
      ((n : ℝ) + 1) * (K * L ^ n * (t₀ * v₀) ^ n) := by
  have hterm : ∀ a ∈ Finset.range (n + 1), (L * t₀) ^ a * (K * (L * v₀) ^ (n - a)) ≤
      K * L ^ n * (t₀ * v₀) ^ n := by
    intro a ha
    have ha' : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hLn : L ^ a * L ^ (n - a) = L ^ n := by rw [← pow_add, Nat.add_sub_cancel' ha']
    calc (L * t₀) ^ a * (K * (L * v₀) ^ (n - a)) =
          K * (L ^ a * L ^ (n - a)) * (t₀ ^ a * v₀ ^ (n - a)) := by
          ring
      _ ≤ K * L ^ n * (t₀ ^ n * v₀ ^ n) := by
          rw [hLn]
          exact mul_le_mul_of_nonneg_left
              (mul_le_mul (pow_le_pow_right₀ ht ha') (pow_le_pow_right₀ hv (Nat.sub_le _ _))
            (by positivity) (by positivity)) (by positivity)
      _ = K * L ^ n * (t₀ * v₀) ^ n := by rw [mul_pow]
  calc _ ≤ ∑ _ ∈ Finset.range (n + 1), K * L ^ n * (t₀ * v₀) ^ n := Finset.sum_le_sum hterm
    _ = ((n : ℝ) + 1) * (K * L ^ n * (t₀ * v₀) ^ n) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- Final arithmetic for the `RX` term: when `1 + β + k - 2β(Mβ + 1) ≤ -3`, `ρ ≤ G N^(-2β)`, the
amplitude is `E1 ≤ 2N^(-1+β)` and the constants are absorbed by `N^(7/4)`, the temperature
contribution and `4 · 2ρ` times the vorticity contribution of the `RX` term are each at most
`L^j' N^(-1/4) / 16`. -/
theorem time_rates_force_good_RX_aux_fin (k j' Mβ : ℕ) (hj : j' ≤ k)
    (N β G γ P L Lb Lp Lq ρ E1 sq lam r₁ C0 K0 Sθ Sω : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β) (hβ1 : β ≤ 1 / 80)
    (hexpo : 1 + β + (k : ℝ) - 2 * β * ((Mβ : ℝ) + 1) ≤ -3)
    (hγ1 : 1 ≤ γ) (hγG : γ ≤ G) (hP2L : P ^ 2 ≤ L) (hL : 1 ≤ L)
    (hLb1 : 1 ≤ Lb) (hLp0 : 0 ≤ Lp) (hLpb : Lp ≤ Lb) (hLq0 : 0 ≤ Lq) (hLqb : Lq ≤ Lb)
    (hρ0 : 0 < ρ) (hρG : ρ ≤ G * N ^ (-(2 * β))) (hE0 : 0 ≤ E1) (hE : E1 ≤ 2 * N ^ (-1 + β))
    (hsq0 : 0 ≤ sq) (hsqG : sq ≤ G)
    (hlam : lam = N ^ (2 * β)) (hr₁ : 1 ≤ r₁) (hC0 : 0 ≤ C0) (hK0 : 0 ≤ K0)
    (hSθ : Sθ ≤ ∑ a ∈ Finset.range (j' + 1),
      (N ^ (1 - 2 * β) * (Lp + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2)) ^ a *
      ((K0 * (E1 * (N * ρ ^ (Mβ + 1)))) * (L * (2 * r₁ * lam)) ^ (j' - a)))
    (hSω : Sω ≤ ∑ a ∈ Finset.range (j' + 1),
      (N ^ (1 - 2 * β) * (Lq + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2)) ^ a *
      ((K0 * (Lb * (N * sq)) * (E1 * (N * ρ ^ (Mβ + 1)))) * (L * (2 * r₁ * lam)) ^ (j' - a)))
    (hSθ0 : 0 ≤ Sθ) (hSω0 : 0 ≤ Sω)
    (habs : 256 * ((k : ℝ) + 1) * C0 * (Lb + 1) ^ 2 * ((Lb + 1) * (G ^ 2 + 1)) ^ k *
      K0 * G ^ (Mβ + 3) *
      (4 * (Lb + 1) * G * (G ^ 2 + 1) * r₁) ^ k ≤ N ^ (7 / 4 : ℝ)) :
    C0 * (Lp + 1) * (N * (Lp + 1) * (G ^ 2 + 1)) ^ (k - j') * Sθ ≤
      L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 ∧
    4 * (2 * ρ) * (C0 * (Lq + 1) * (N * (Lq + 1) * (G ^ 2 + 1)) ^ (k - j') * Sω) ≤
      L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 := by
  have hG1 : 1 ≤ G := by linarith
  have hN0 : 0 < N := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hγ0 : 0 ≤ γ := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hlam1 : 1 ≤ lam := by rw [hlam]; exact Real.one_le_rpow hN (by positivity)
  have hr₁0 : 0 ≤ r₁ := zero_le_one.trans hr₁
  have hN12 : 1 ≤ N ^ (1 - 2 * β) := Real.one_le_rpow hN (by linarith)
  have hNβ0 : 0 ≤ N ^ (-(2 * β)) := Real.rpow_nonneg hN0.le _
  have hNβ1 : N ^ (-(2 * β)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  have hρG' : ρ ≤ G := hρG.trans (by nlinarith only [hNβ1, hG0, hNβ0])
  have hG21 : (1 : ℝ) ≤ G ^ 2 + 1 := by nlinarith only [hG0]
  set q : ℝ := 4 * (Lb + 1) * G * (G ^ 2 + 1) * r₁ with hq
  have hq1 : 1 ≤ q := by
    rw [hq]
    have h4 : (1 : ℝ) ≤ 4 * (Lb + 1) := by linarith
    exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 hG1) hG21) hr₁
  set t₀ : ℝ := 2 * N ^ (1 - 2 * β) * (Lb + 1) * γ * (G ^ 2 + 1) with ht₀
  have ht₀1 : 1 ≤ t₀ := by
    rw [ht₀]
    have h2 : (1 : ℝ) ≤ 2 * N ^ (1 - 2 * β) := by linarith
    exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 (by linarith)) hγ1) hG21
  have hv₀1 : 1 ≤ 2 * r₁ * lam := by nlinarith only [hr₁, hlam1]
  have htv : t₀ * (2 * r₁ * lam) ≤ N * q := by
    have hNN : N ^ (1 - 2 * β) * lam = N := by
      rw [hlam, ← Real.rpow_add hN0]; norm_num
    have : t₀ * (2 * r₁ * lam) =
        (N ^ (1 - 2 * β) * lam) * (4 * (Lb + 1) * γ * (G ^ 2 + 1) * r₁) := by rw [ht₀]; ring
    rw [this, hNN, hq]
    refine mul_le_mul_of_nonneg_left ?_ hN0.le
    have : 0 ≤ 4 * (Lb + 1) := by linarith
    exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγG this) (by positivity)) hr₁0
  have hsum : ∀ (Lr Kr S : ℝ), 0 ≤ Lr → Lr ≤ Lb → 0 ≤ Kr →
      S ≤ ∑ a ∈ Finset.range (j' + 1),
        (N ^ (1 - 2 * β) * (Lr + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2)) ^ a *
        (Kr * (L * (2 * r₁ * lam)) ^ (j' - a)) →
      S ≤ ((j' : ℝ) + 1) * (Kr * L ^ j' * (N * q) ^ j') := by
    intro Lr Kr S hLr0 hLrb hKr hS
    have hT0 : 0 ≤ N ^ (1 - 2 * β) * (Lr + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2) := by positivity
    have hTle : N ^ (1 - 2 * β) * (Lr + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2) ≤ L * t₀ := by
      rw [ht₀]
      have h1 : L + P ^ 2 ≤ 2 * L := by linarith
      have h2 : Lr + 1 ≤ Lb + 1 := by linarith
      calc N ^ (1 - 2 * β) * (Lr + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2)
          ≤ N ^ (1 - 2 * β) * (Lb + 1) * γ * (G ^ 2 + 1) * (2 * L) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hN12)) hγ0)
                (zero_le_one.trans hG21)) h1
              (by positivity) (by positivity)
        _ = L * (2 * N ^ (1 - 2 * β) * (Lb + 1) * γ * (G ^ 2 + 1)) := by ring
    refine hS.trans ?_
    calc ∑ a ∈ Finset.range (j' + 1),
          (N ^ (1 - 2 * β) * (Lr + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2)) ^ a *
          (Kr * (L * (2 * r₁ * lam)) ^ (j' - a))
        ≤ ∑ a ∈ Finset.range (j' + 1), (L * t₀) ^ a * (Kr * (L * (2 * r₁ * lam)) ^ (j' - a)) :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT0 hTle a) (by positivity)
      _ ≤ ((j' : ℝ) + 1) * (Kr * L ^ j' * (t₀ * (2 * r₁ * lam)) ^ j') :=
          time_rates_force_good_RX_aux_mix j' L t₀ (2 * r₁ * lam) Kr hL0 ht₀1 hv₀1 hKr
      _ ≤ ((j' : ℝ) + 1) * (Kr * L ^ j' * (N * q) ^ j') := by
          have : (t₀ * (2 * r₁ * lam)) ^ j' ≤ (N * q) ^ j' :=
            pow_le_pow_left₀ (by positivity) htv j'
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity))
              (by positivity)
  have hNq : (N * q) ^ j' ≤ N ^ j' * q ^ k := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 hj) (by positivity)
  have hNm : N ^ (k - j') * N ^ j' = N ^ k := by rw [← pow_add, Nat.sub_add_cancel hj]
  have hρM : ρ ^ (Mβ + 1) ≤ G ^ (Mβ + 1) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) := by
    calc ρ ^ (Mβ + 1) ≤ (G * N ^ (-(2 * β))) ^ (Mβ + 1) := pow_le_pow_left₀ hρ0.le hρG _
      _ = G ^ (Mβ + 1) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) := by
          rw [mul_pow, ← Real.rpow_natCast (N ^ (-(2 * β))) (Mβ + 1), ← Real.rpow_mul hN0.le];
              push_cast; ring_nf
  have hNθ : N ^ k * N * (N ^ (-1 + β) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1))) ≤ N ^ (-(4 : ℝ)) := by
    rw [← pow_succ, ← Real.rpow_natCast N (k + 1), ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le hN (by nlinarith only [hexpo])
  have hNω : N ^ k * N * N * (N ^ (-1 + β) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1))) ≤ N ^ (-(3 : ℝ)) := by
    rw [← pow_succ, ← pow_succ, ← Real.rpow_natCast N (k + 1 + 1),
        ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le hN (by nlinarith only [hexpo])
  have hK1 : 0 ≤ K0 * (E1 * (N * ρ ^ (Mβ + 1))) := by positivity
  have hK2 : 0 ≤ K0 * (Lb * (N * sq)) * (E1 * (N * ρ ^ (Mβ + 1))) := by positivity
  have hSθ' := hsum Lp _ Sθ hLp0 hLpb hK1 hSθ
  have hSω' := hsum Lq _ Sω hLq0 hLqb hK2 hSω
  have hjk : (j' : ℝ) + 1 ≤ (k : ℝ) + 1 := by cas
  have hmk : k - j' ≤ k := Nat.sub_le _ _
  set Pl : ℝ := ((k : ℝ) + 1) * C0 * (Lb + 1) * ((Lb + 1) * (G ^ 2 + 1)) ^ k * K0 * q ^ k with hPl
  have hPl0 : 0 ≤ Pl := by positivity
  have hpre : ∀ (Lr : ℝ), 0 ≤ Lr → Lr ≤ Lb →
      C0 * (Lr + 1) * (N * (Lr + 1) * (G ^ 2 + 1)) ^ (k - j') ≤
        C0 * (Lb + 1) * ((Lb + 1) * (G ^ 2 + 1)) ^ k * N ^ (k - j') := by
    intro Lr h0 hb
    have h1 : Lr + 1 ≤ Lb + 1 := by linarith
    have h2 : (N * (Lr + 1) * (G ^ 2 + 1)) ^ (k - j') =
        N ^ (k - j') * ((Lr + 1) * (G ^ 2 + 1)) ^ (k - j') := by
      cas
    have h3 : ((Lr + 1) * (G ^ 2 + 1)) ^ (k - j') ≤ ((Lb + 1) * (G ^ 2 + 1)) ^ k :=
      calc ((Lr + 1) * (G ^ 2 + 1)) ^ (k - j') ≤ ((Lb + 1) * (G ^ 2 + 1)) ^ (k - j') :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (by positivity)) _
        _ ≤ ((Lb + 1) * (G ^ 2 + 1)) ^ k :=
          pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by linarith) hG21) hmk
    rw [h2]
    calc C0 * (Lr + 1) * (N ^ (k - j') * ((Lr + 1) * (G ^ 2 + 1)) ^ (k - j'))
        ≤ C0 * (Lb + 1) * (N ^ (k - j') * ((Lb + 1) * (G ^ 2 + 1)) ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hC0)
            (mul_le_mul_of_nonneg_left h3 (by positivity))
            (by positivity) (by positivity)
      _ = _ := by ring
  have hEρ : E1 * ρ ^ (Mβ + 1) ≤
      2 * G ^ (Mβ + 1) * (N ^ (-1 + β) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1))) := by
    calc E1 * ρ ^ (Mβ + 1) ≤ (2 * N ^ (-1 + β)) *
          (G ^ (Mβ + 1) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1))) :=
          mul_le_mul hE hρM (by positivity) (by positivity)
      _ = _ := by ring
  have hhabs : Pl * (Lb + 1) * G ^ (Mβ + 3) ≤ N ^ (7 / 4 : ℝ) / 256 := by linarith
  have hGM : G ^ (Mβ + 1) ≤ (Lb + 1) * G ^ (Mβ + 3) := by
    calc G ^ (Mβ + 1) = 1 * G ^ (Mβ + 1) := (one_mul _).symm
      _ ≤ (Lb + 1) * G ^ (Mβ + 3) :=
        mul_le_mul (by linarith) (pow_le_pow_right₀ hG1 (by omega)) (by positivity) (by positivity)
  have h94 : N ^ (7 / 4 : ℝ) * N ^ (-(4 : ℝ)) ≤ N ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have h54 : N ^ (7 / 4 : ℝ) * N ^ (-(3 : ℝ)) ≤ N ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hLj : 0 ≤ L ^ j' := pow_nonneg hL0 _
  constructor
  · calc C0 * (Lp + 1) * (N * (Lp + 1) * (G ^ 2 + 1)) ^ (k - j') * Sθ
        ≤ (C0 * (Lb + 1) * ((Lb + 1) * (G ^ 2 + 1)) ^ k * N ^ (k - j')) *
            (((k : ℝ) + 1) * (K0 * (E1 * (N * ρ ^ (Mβ + 1))) * L ^ j' * (N ^ j' * q ^ k))) := by
          refine mul_le_mul (hpre Lp hLp0 hLpb) (hSθ'.trans ?_) hSθ0 (by positivity)
          exact mul_le_mul hjk (mul_le_mul_of_nonneg_left hNq (by positivity)) (by positivity)
              (by positivity)
      _ = Pl * ((N ^ (k - j') * N ^ j') * N * (E1 * ρ ^ (Mβ + 1))) * L ^ j' := by rw [hPl]; ring
      _ ≤ Pl * (N ^ k * N * (2 * G ^ (Mβ + 1) * (N ^ (-1 + β) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1))))) *
          L ^ j' := by
          rw [hNm]
          exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEρ (by positivity)) hPl0) hLj
      _ = 2 * (Pl * G ^ (Mβ + 1)) * (N ^ k * N * (N ^ (-1 + β) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)))) *
          L ^ j' := by ring
      _ ≤ 2 * (Pl * ((Lb + 1) * G ^ (Mβ + 3))) * N ^ (-(4 : ℝ)) * L ^ j' := by
          refine mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGM hPl0)
            (by norm_num)) hNθ (by positivity) (by positivity)) hLj
      _ = 2 * (Pl * (Lb + 1) * G ^ (Mβ + 3)) * N ^ (-(4 : ℝ)) * L ^ j' := by ring
      _ ≤ 2 * (N ^ (7 / 4 : ℝ) / 256) * N ^ (-(4 : ℝ)) * L ^ j' := by
          exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhabs (by norm_num))
            (by positivity)) hLj
      _ = (N ^ (7 / 4 : ℝ) * N ^ (-(4 : ℝ))) * L ^ j' / 128 := by ring
      _ ≤ N ^ (-(1 / 4 : ℝ)) * L ^ j' / 128 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h94 hLj) (by norm_num)
      _ ≤ L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 := by
          rw [mul_comm]
          have : 0 ≤ L ^ j' * N ^ (-(1 / 4 : ℝ)) := by positivity
          linarith
  · calc 4 * (2 * ρ) * (C0 * (Lq + 1) * (N * (Lq + 1) * (G ^ 2 + 1)) ^ (k - j') * Sω)
        ≤ 4 * (2 * ρ) * ((C0 * (Lb + 1) * ((Lb + 1) * (G ^ 2 + 1)) ^ k * N ^ (k - j')) *
            (((k : ℝ) + 1) * (K0 * (Lb * (N * sq)) * (E1 * (N * ρ ^ (Mβ + 1))) * L ^
              j' * (N ^ j' * q ^ k)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul (hpre Lq hLq0 hLqb) (hSω'.trans ?_) hSω0 (by positivity)
          exact mul_le_mul hjk (mul_le_mul_of_nonneg_left hNq (by positivity)) (by positivity)
              (by positivity)
      _ = 8 * Pl * (Lb * (ρ * sq)) * ((N ^ (k - j') * N ^ j') * N * N * (E1 * ρ ^ (Mβ + 1))) * L ^
          j' := by rw [hPl]; ring
      _ ≤ 8 * Pl * ((Lb + 1) * (G * G)) *
            (N ^ k * N * N * (2 * G ^ (Mβ + 1) *
              (N ^ (-1 + β) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1))))) * L ^ j' := by
          rw [hNm]
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul (by linarith) (mul_le_mul hρG' hsqG hsq0 hG0)
              (by positivity) (by positivity)) (by positivity))
            (mul_le_mul_of_nonneg_left hEρ (by positivity)) (by positivity) (by positivity)) hLj
      _ = 16 * (Pl * (Lb + 1) * G ^ (Mβ + 3)) *
          (N ^ k * N * N * (N ^ (-1 + β) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)))) * L ^ j' := by
          ring
      _ ≤ 16 * (N ^ (7 / 4 : ℝ) / 256) * N ^ (-(3 : ℝ)) * L ^ j' := by
          exact mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hhabs (by norm_num)) hNω
            (by positivity) (by positivity)) hLj
      _ = (N ^ (7 / 4 : ℝ) * N ^ (-(3 : ℝ))) * L ^ j' / 16 := by ring
      _ ≤ N ^ (-(1 / 4 : ℝ)) * L ^ j' / 16 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h54 hLj) (by norm_num)
      _ = L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 := by ring

/-- The polylogarithmic absorption of the constants in the bound on the corrected `RX` force: once
every gauge factor is bounded by `G' = lg ^ |Cg|`, the product of the constants is a fixed power of
`lg`.
-/
theorem time_rates_force_good_RX_aux_absorb (k Mβ eA : ℕ)
    (G G' P Lb K0 r₁ CωS CA rA Cbk lg Crpk Cg : ℝ)
    (hG1 : 1 ≤ G) (hGG' : G ≤ G') (hP0 : 0 ≤ P) (hPG : P ≤ G) (hLb0 : 0 ≤ Lb)
    (hLbR' : Lb = (2 : ℝ) ^ Mβ)
    (hK0 : K0 = 2 ^ k * 4 ^ k * (CωS * lg ^ CωS) * (CA * P ^ eA * rA * G ^ 2) * Lb) (hK00 : 0 ≤ K0)
    (hrG1k : 1 ≤ rA) (hCA0 : 0 ≤ CA) (hCωS0 : 0 ≤ CωS) (hr₁0 : 0 ≤ r₁)
    (hr₁le : r₁ ≤ (1 + Cbk) * (lg ^ Cbk * G')) (hlog1 : 1 ≤ lg) (hG' : G' = lg ^ |Cg|)
    (hC0' : 0 ≤ Crpk) :
    256 * ((k : ℝ) + 1) * Crpk * (Lb + 1) ^ 2 * ((Lb + 1) * (G ^ 2 + 1)) ^ k * K0 *
      G ^ (Mβ + 3) * (4 * (Lb + 1) * G * (G ^ 2 + 1) * r₁) ^ k ≤
      (256 * ((k : ℝ) + 1) * Crpk * (((2 : ℝ) ^ Mβ) + 1) ^ 2 * ((((2 : ℝ) ^ Mβ) + 1) * 2) ^ k *
        (2 ^ k * 4 ^ k * CωS * (CA * rA) * ((2 : ℝ) ^ Mβ)) *
          (8 * (((2 : ℝ) ^ Mβ) + 1) * (1 + Cbk)) ^ k) *
        lg ^ (CωS + |Cg| * ((eA : ℝ) + Mβ + 6 * k + 5) + Cbk * k) := by
  have hG0 : 0 ≤ G := zero_le_one.trans hG1
  have hG'1 : 1 ≤ G' := hG1.trans hGG'
  have hlog0 : 0 ≤ lg := zero_le_one.trans hlog1
  have hpowlg : ∀ (a : ℝ) (n : ℕ), (lg ^ a) ^ n = lg ^ (a * n) := fun a n ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
  have hG21 : G ^ 2 + 1 ≤ 2 * G' ^ 2 := by nlinarith only [hGG', hG1, hG'1]
  have hLb1' : (1 : ℝ) ≤ Lb + 1 := by linarith only [hLb0]
  have hPG' : P ≤ G' := hPG.trans hGG'
  have f1 : ((Lb + 1) * (G ^ 2 + 1)) ^ k ≤ ((Lb + 1) * 2) ^ k * G' ^ (2 * k) := by
    calc ((Lb + 1) * (G ^ 2 + 1)) ^ k ≤ ((Lb + 1) * 2 * G' ^ 2) ^ k :=
          pow_le_pow_left₀ (by positivity) (by nlinarith only [hG21, hLb1']) k
      _ = ((Lb + 1) * 2) ^ k * G' ^ (2 * k) := by rw [mul_pow, ← pow_mul]
  have f2 : K0 ≤ (2 ^ k * 4 ^ k * CωS * (CA * rA) * Lb) * lg ^ CωS * G' ^ (eA + 2) := by
    rw [hK0]
    have := hrG1k
    have hPe : P ^ eA ≤ G' ^ eA := pow_le_pow_left₀ hP0 hPG' _
    have hG2 : G ^ 2 ≤ G' ^ 2 := pow_le_pow_left₀ hG0 hGG' 2
    calc 2 ^ k * 4 ^ k * (CωS * lg ^ CωS) * (CA * P ^ eA * rA * G ^ 2) * Lb
        ≤ 2 ^ k * 4 ^ k * (CωS * lg ^ CωS) * (CA * G' ^ eA * rA * G' ^ 2) * Lb :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hPe hCA0) (zero_le_one.trans this)) hG2 (by positivity)
              (by positivity))
            (by positivity)) hLb0
      _ = _ := by rw [pow_add]; ring
  have f3 : G ^ (Mβ + 3) ≤ G' ^ (Mβ + 3) := pow_le_pow_left₀ hG0 hGG' _
  have f4 : (4 * (Lb + 1) * G * (G ^ 2 + 1) * r₁) ^ k ≤
      (8 * (Lb + 1) * (1 + Cbk)) ^ k * (lg ^ Cbk) ^ k * G' ^ (4 * k) := by
    have hb : 4 * (Lb + 1) * G * (G ^ 2 + 1) * r₁ ≤
        (8 * (Lb + 1) * (1 + Cbk)) * (lg ^ Cbk) * G' ^ 4 := by
      calc 4 * (Lb + 1) * G * (G ^ 2 + 1) * r₁
          ≤ 4 * (Lb + 1) * G' * (2 * G' ^ 2) * ((1 + Cbk) * (lg ^ Cbk * G')) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hGG' (by positivity)) hG21
              (by positivity) (by positivity))
              hr₁le hr₁0 (by positivity)
        _ = _ := by ring
    calc (4 * (Lb + 1) * G * (G ^ 2 + 1) * r₁) ^ k
        ≤ ((8 * (Lb + 1) * (1 + Cbk)) * (lg ^ Cbk) * G' ^ 4) ^ k :=
          pow_le_pow_left₀ (by positivity) hb k
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]
  calc 256 * ((k : ℝ) + 1) * Crpk * (Lb + 1) ^ 2 * ((Lb + 1) * (G ^ 2 + 1)) ^ k * K0 *
        G ^ (Mβ + 3) * (4 * (Lb + 1) * G * (G ^ 2 + 1) * r₁) ^ k
      ≤ 256 * ((k : ℝ) + 1) * Crpk * (Lb + 1) ^ 2 * (((Lb + 1) * 2) ^ k * G' ^ (2 * k)) *
        ((2 ^ k * 4 ^ k * CωS * (CA * rA) * Lb) * lg ^ CωS * G' ^ (eA + 2)) *
        G' ^ (Mβ + 3) * ((8 * (Lb + 1) * (1 + Cbk)) ^ k * (lg ^ Cbk) ^ k * G' ^ (4 * k)) :=
        mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left f1 (by positivity)) f2
          hK00 (by positivity))
          f3 (by positivity) (by positivity)) f4 (by positivity) (by positivity)
    _ = (256 * ((k : ℝ) + 1) * Crpk * (Lb + 1) ^ 2 * ((Lb + 1) * 2) ^ k *
          (2 ^ k * 4 ^ k * CωS * (CA * rA) * Lb) * (8 * (Lb + 1) * (1 + Cbk)) ^ k) *
        (lg ^ CωS * (G' ^ (2 * k) * G' ^ (eA + 2) * G' ^ (Mβ + 3) * G' ^ (4 * k)) *
          (lg ^ Cbk) ^ k) := by
        linarith
    _ = (256 * ((k : ℝ) + 1) * Crpk * (((2 : ℝ) ^ Mβ) + 1) ^ 2 * ((((2 : ℝ) ^ Mβ) + 1) * 2) ^ k *
          (2 ^ k * 4 ^ k * CωS * (CA * rA) * ((2 : ℝ) ^ Mβ)) *
            (8 * (((2 : ℝ) ^ Mβ) + 1) * (1 + Cbk)) ^ k) *
        lg ^ (CωS + |Cg| * ((eA : ℝ) + Mβ + 6 * k + 5) + Cbk * k) := by
        have hGp : G' ^ (2 * k) * G' ^ (eA + 2) * G' ^ (Mβ + 3) * G' ^ (4 * k) =
            G' ^ (eA + Mβ + 6 * k + 5) := by
          ring
        rw [hGp, hG', hpowlg, hpowlg, ← Real.rpow_add (by linarith),
            ← Real.rpow_add (by linarith), hLbR']
        push_cast; ring_nf

/-- Envelope rows of the packet pair `P'` whose amplitudes are those of `Q` times the phase speed
`∓ N l RX`, from the envelope rows of `Q` and the rows of `RX`. -/
theorem time_rates_force_good_RX_aux_twist {a b : ℝ} (hab : a < b) (Q : Pres2) (RX : ℝ → R2 → ℝ)
    {ρ Λ N ν : ℝ} {Lb j' k : ℕ} (hj1 : 1 ≤ j') (A BR : ℕ → ℝ → ℝ) (hν0 : 0 ≤ ν)
    (hA0 : ∀ i t, 0 ≤ ((1 : ℕ) : ℝ) * A i t) (hBR0 : ∀ n t, 0 ≤ BR n t)
    (hzP : ∀ (q : Fin 2) (t : ℝ), Q.th.g 0 q t = (fun _ ↦ 0) ∧ Q.om.g 0 q t = (fun _ ↦ 0))
    (hLb : Q.th.L ≤ Lb ∧ Q.om.L ≤ Lb)
    (hEP : ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
      EnvTimeRows (Icc a b) (Q.th.g l q) ρ (fun i t ↦ ((1 : ℕ) : ℝ) * A i t) Λ (N * l) (j' + 1) k ∧
      EnvTimeRows (Icc a b) (Q.om.g l q) ρ (fun i t ↦ ν * (((1 : ℕ) : ℝ) * A i t) * l) Λ
        (N * l) (j' + 1) k)
    (hEsP : ∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc a b) (Q.th.g l q) ∧
      EnvSmooth (Icc a b) (Q.om.g l q))
    (hsuppP : ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc a b,
      tsupport (Q.th.g l q t) ⊆ Metric.ball 0 ρ ∧ tsupport (Q.om.g l q t) ⊆ Metric.ball 0 ρ)
    (hRXs : EnvSmooth (Icc a b) RX)
    (hrows : ∀ (l : ℕ), l ≤ Lb → ∀ (σ : ℝ), σ = 1 ∨ σ = -1 →
      EnvSmooth (Icc a b) (fun s x ↦ σ * (N * l * RX s x)) ∧
      ∀ n ≤ j', ∀ t ∈ Icc a b, ∀ (v : List (Fin 2)), v.length ≤ k →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ρ),
        |iteratedPartialDeriv v (fun x ↦
            iteratedDerivWithin n (fun s ↦ σ * (N * l * RX s x)) (Icc a b) t) y| ≤
          BR n t * Λ ^ v.length)
    (Gθ Gω : ℕ → ℝ → ℝ)
    (hGθdef : Gθ = fun n t ↦ 2 ^ k * ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * ((((1 : ℕ) : ℝ) * A i t) * BR (n - i) t))
    (hGωdef : Gω = fun n t ↦ 2 ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      ((ν * (((1 : ℕ) : ℝ) * A i t) * Lb) * BR (n - i) t))
    (P' : Pres2) (hP' : P' = ⟨⟨Q.om.L, fun l q s x ↦ Q.om.g l q s x * ((-1) * (N * l * RX s x))⟩,
      ⟨Q.th.L, fun l q s x ↦ Q.th.g l q s x * (1 * (N * l * RX s x))⟩⟩) :
    (∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc a b) (P'.th.g l q) ∧ EnvSmooth (Icc a b) (P'.om.g l q)) ∧
    (∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc a b,
      tsupport (P'.th.g l q t) ⊆ Metric.ball 0 ρ ∧ tsupport (P'.om.g l q t) ⊆ Metric.ball 0 ρ) ∧
    ∀ i ≤ j' - 1 + 1, ∀ m ≤ k, ∀ t ∈ Icc a b, ∀ (l : ℕ) (q : Fin 2),
      (l ≤ P'.th.L → Analysis.cnorm m (fun x ↦
            iteratedDerivWithin i (fun s ↦ P'.th.g l q s x) (Icc a b) t) ≤
        ENNReal.ofReal (Gω i t * Λ ^ m)) ∧
      (l ≤ P'.om.L → Analysis.cnorm m (fun x ↦
            iteratedDerivWithin i (fun s ↦ P'.om.g l q s x) (Icc a b) t) ≤
        ENNReal.ofReal (Gθ i t * Λ ^ m)) := by
  subst hP' hGθdef hGωdef
  set P' : Pres2 := ⟨⟨Q.om.L, fun l q s x ↦ Q.om.g l q s x * ((-1) * (N * l * RX s x))⟩,
      ⟨Q.th.L, fun l q s x ↦ Q.th.g l q s x * (1 * (N * l * RX s x))⟩⟩
  set Gθ : ℕ → ℝ → ℝ := fun n t ↦ 2 ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    ((((1 : ℕ) : ℝ) * A i t) * BR (n - i) t)
  set Gω : ℕ → ℝ → ℝ := fun n t ↦ 2 ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    ((ν * (((1 : ℕ) : ℝ) * A i t) * Lb) * BR (n - i) t)
  have hmonoJ : ∀ {g : ℝ → R2 → ℝ} {G : ℕ → ℝ → ℝ} {Nl : ℝ},
      EnvTimeRows (Icc a b) g ρ G Λ Nl (j' + 1) k →
      EnvTimeRows (Icc a b) g ρ G Λ Nl j' k :=
    fun h ↦ ⟨h.1, fun n hn t ht ↦ h.2 n (by omega) t ht⟩
  have hEθ : ∀ (l : ℕ), 1 ≤ l → l ≤ Lb → ∀ q : Fin 2,
      EnvTimeRows (Icc a b) (P'.om.g l q) ρ Gθ Λ (N * l) j' k := by
    intro l hl hlL q
    obtain ⟨hrs, hrb⟩ := hrows l hlL 1 (Or.inl rfl)
    exact time_rates_force_good_RX_aux_env hab (hmonoJ (hEP l hl q).1) hrs hBR0 hrb
  have hEω : ∀ (l : ℕ), 1 ≤ l → l ≤ Lb → ∀ q : Fin 2,
      EnvTimeRows (Icc a b) (P'.th.g l q) ρ Gω Λ (N * l) j' k := by
    intro l hl hlL q
    obtain ⟨hrs, hrb⟩ := hrows l hlL (-1) (Or.inr rfl)
    have hg : EnvTimeRows (Icc a b) (Q.om.g l q) ρ
        (fun i t ↦ ν * (((1 : ℕ) : ℝ) * A i t) * Lb) Λ (N * l) j' k := by
      refine timeRows_rowTh_quad_aux_etrMono (hmonoJ (hEP l hl q).2) fun n _ t _ ↦ ?_
      have hlR : (l : ℝ) ≤ Lb := by exact_mod_cast hlL
      exact mul_le_mul_of_nonneg_left hlR (mul_nonneg hν0 (hA0 n t))
    exact time_rates_force_good_RX_aux_env hab hg hrs hBR0 hrb
  have hPs' : ∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc a b) (P'.th.g l q) ∧
      EnvSmooth (Icc a b) (P'.om.g l q) := by
    intro l q
    exact ⟨(hEsP l q).2.mul (contDiffOn_const.mul (contDiffOn_const.mul hRXs)),
      (hEsP l q).1.mul (contDiffOn_const.mul (contDiffOn_const.mul hRXs))⟩
  have hsupp' : ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc a b,
      tsupport (P'.th.g l q t) ⊆ Metric.ball 0 ρ ∧ tsupport (P'.om.g l q t) ⊆ Metric.ball 0 ρ := by
    intro l q t' ht'
    exact ⟨(tsupport_mul_subset_left (f := Q.om.g l q t')).trans (hsuppP l q t' ht').2,
      (tsupport_mul_subset_left (f := Q.th.g l q t')).trans (hsuppP l q t' ht').1⟩
  have hPr' : ∀ i ≤ j' - 1 + 1, ∀ m ≤ k, ∀ t ∈ Icc a b, ∀ (l : ℕ) (q : Fin 2),
      (l ≤ P'.th.L → Analysis.cnorm m (fun x ↦
        iteratedDerivWithin i (fun s ↦ P'.th.g l q s x) (Icc a b) t) ≤
        ENNReal.ofReal (Gω i t * Λ ^ m)) ∧
      (l ≤ P'.om.L → Analysis.cnorm m (fun x ↦
        iteratedDerivWithin i (fun s ↦ P'.om.g l q s x) (Icc a b) t) ≤
        ENNReal.ofReal (Gθ i t * Λ ^ m)) := by
    intro i hi m hm t' ht' l q
    have hi' : i ≤ j' := by omega
    rcases Nat.eq_zero_or_pos l with hl0 | hl1
    · subst hl0
      have e1 : (fun x ↦ iteratedDerivWithin i (fun s ↦ P'.th.g 0 q s x) (Icc a b) t') =
          fun _ ↦ 0 := by
        funext x
        have : (fun s ↦ P'.th.g 0 q s x) = fun _ ↦ 0 := by
          funext s; change Q.om.g 0 q s x * _ = 0; rw [(hzP q s).2]; simp
        rw [this, iteratedDerivWithin_const]; split_ifs <;> rfl
      have e2 : (fun x ↦ iteratedDerivWithin i (fun s ↦ P'.om.g 0 q s x) (Icc a b) t') =
          fun _ ↦ 0 := by
        funext x
        have : (fun s ↦ P'.om.g 0 q s x) = fun _ ↦ 0 := by
          funext s; change Q.th.g 0 q s x * _ = 0; rw [(hzP q s).1]; simp
        rw [this, iteratedDerivWithin_const]; split_ifs <;> rfl
      rw [e1, e2, Analysis.cnorm_zero]
      exact ⟨fun _ ↦ bot_le, fun _ ↦ bot_le⟩
    · exact ⟨fun hl ↦ ((hEω l hl1 (hl.trans hLb.2) q).2 i hi' t' ht').bound m hm,
        fun hl ↦ ((hEθ l hl1 (hl.trans hLb.1) q).2 i hi' t' ht').bound m hm⟩
  exact ⟨hPs', hsupp', hPr'⟩

end Layer
end BoussinesqBlowup
