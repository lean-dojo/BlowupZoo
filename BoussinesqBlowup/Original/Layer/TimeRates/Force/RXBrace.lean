/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Original.Layer.TimeRates.Force.Corrector.RealPacket

public import BoussinesqBlowup.Original.Layer.TimeRates.Force.RXBrace.PhaseRemainder

/-!
# Time rates of the RX term

The good force of a piece is a sum of six terms. The `RX` term, where the Taylor remainder of the
transported phase multiplies the packet, has bounded time derivatives
(`time_rates_force_good_RX`). The rows of the truncation error of the phase equation and the
envelope rows of the twisted packet pair (`time_rates_force_good_RX_aux_twist`) combine with a
polylogarithmic absorption of the constants (`time_rates_force_good_RX_aux_absorb`). The brace term
is in `BoussinesqBlowup.Layer.TimeRates.Force.RXBrace.Brace` and the rows of the phase remainder
are in `BoussinesqBlowup.Layer.TimeRates.Force.RXBrace.PhaseRemainder`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Time rows of the truncation error `RX` of the phase equation of the recipe. There are constants
`C`, `e`, `c ≥ 1` and a threshold such that, under the gauge, stage and amplitude hypotheses,
background time data of order `j` with rate `L` and a bound `MX` on the phase coefficients, `RX` is
jointly smooth, and for `i ≤ j` and `0 < ρ ≤ 1` the derivatives of `∂_t^i RX` on the ball of radius
`2ρ` are at most `C P^e rowG c i (L + P²)^i MX ρ^(M+1-|v|)`. -/
private theorem time_rates_force_good_RX_aux_dtRX (β Cg : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ (e : ℕ) (c : ℝ), 1 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) →
      EnvSmooth (Icc B.tIn B.τ) R.RX ∧
      ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
        ∀ (v : List (Fin 2)), ∀ y ∈ Metric.ball (0 : R2) (2 * ρ),
          |iteratedPartialDeriv v (fun x ↦
              iteratedDerivWithin i (fun s ↦ R.RX s x) (Icc B.tIn B.τ) t) y| ≤
            C * K.P ^ e * rowG c i * (L + K.P ^ 2) ^ i * MX * ρ ^ ((p.M : ℤ) + 1 - v.length) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, le_rfl, 0, 1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨cX, hcX1, N₁, hXs⟩ := timeRows_Xt_split β Cg
  obtain ⟨c₃, -, N₂, hXt⟩ := timeRows_Xt β Cg
  refine ⟨2 * (((Mβ : ℝ) + 1) * ((Mβ : ℝ) + 1)) * ((Mβ : ℝ) + 1) ^ 2 *
    (((2 * (Mβ : ℝ)) + 1) ^ (2 * Mβ) * ((2 * (Mβ : ℝ)) + 1) ^ (2 * Mβ) * 2 ^ (2 * Mβ)) *
      ((Mβ : ℝ) + 1), by positivity,
    2 * Mβ + 1, 2 * cX, by linarith, max N₁ N₂, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hA j L hBT MX hMX
  have hpN1 : N₁ ≤ p.N := (le_max_left _ _).trans hpN
  have hpN2 : N₂ ≤ p.N := (le_max_right _ _).trans hpN
  have hMp : p.M = Mβ := by rw [hMβ]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  subst hMp
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hBT.P_le
  have hMX0 : 0 ≤ MX := (norm_nonneg _).trans (hMX B.tIn (left_mem_Icc.2 hab.le))
  have hXtC : ContDiffOn ℝ ∞ R.Xt (Icc B.tIn B.τ) :=
    (hXt p hpβ hpN2 R K Nprev hG hS hA j L hBT MX hMX).1
  have hXsp := hXs p hpβ hpN1 R K Nprev hG hS hA j L hBT MX hMX
  have hUc : ∀ m : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ B.U s y m) := fun m ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) m).contDiff.comp_contDiffOn
      ((EuclideanSpace.equiv (Fin 2) ℝ).contDiff.comp_contDiffOn hwf.smoothU)
  have hvj : ∀ (m : Fin 2) (a b : ℕ),
      ContDiffOn ℝ ∞ (fun s ↦ Analysis.vjet (B.U s) m a b) (Icc B.tIn B.τ) :=
    fun m a b ↦ (Kit.iterPartial_slice_contDiffOn (fun s y ↦ B.U s y m) B.tIn B.τ (hUc m) []).2 a b
  have hvjb : ∀ (m : Fin 2) (a b : ℕ), a + b ≤ p.M → ∀ n ≤ j, ∀ t ∈ Icc B.tIn B.τ,
      |iteratedDerivWithin n (fun s ↦ Analysis.vjet (B.U s) m a b) (Icc B.tIn B.τ) t| ≤
          K.P ^ (p.M + 1) * L ^ n := by
    intro m a b hab' n hn t ht
    have hk : a + b ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by
      nlinarith only [hab', Nat.zero_le p.m0, Nat.zero_le p.M]
    have h1 := hBT.dtU' n hn t ht m (a + b) hk
    have h2 := timeRows_Xt_aux_jet hab (fun s y ↦ B.U s y m) (hUc m) n a b (a + b) le_rfl ht
        (by positivity) h1
    exact h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by omega)) (by positivity))
  refine time_rates_force_good_RX_aux_rows hab hcX1 hP1 hL1 hMX0 hXtC hXsp hvj hvjb
      (fun s hs k hk ↦ ?_) R.RX fun _ _ ↦ rfl
  have hVodd : ∀ m : Fin 2, Analysis.IsOdd (fun x ↦ B.U s x m) := by
    intro m x; change B.U s (-x) m = -(B.U s x m); rw [hwf.oddU s hs x, PiLp.neg_apply]
  have hVs : ∀ m : Fin 2, ContDiff ℝ p.M (fun x ↦ B.U s x m) :=
    fun m ↦ contDiff_U_component B hwf s hs m p.M
  have hGe : ∀ ab : Analysis.Idx p.M, Even ((ab.1.1 : ℕ) + ab.1.2) → R.Xt s ab = 0 := by
    intro ab he
    have := congrFun (Xt_homog_even_eq_zero R hwf s hs _ he) ab
    simpa [Analysis.Poly.homog] using this
  exact (advect_term_odd_degree p.M (B.U s) (R.Xt s) hVodd hVs hGe k hk).2.1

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

/-- Final arithmetic for `time_rates_force_good_RX_aux_pos`: when `1 + β + k - 2β(Mβ + 1) ≤ -3`,
`ρ ≤ G N^(-2β)`, the amplitude is `E1 ≤ 2N^(-1+β)` and the constants are absorbed by `N^(7/4)`, the
temperature contribution and `4 · 2ρ` times the vorticity contribution of the `RX` term are each at
most `L^j' N^(-1/4) / 16`. -/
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

/-- Time rows of the `RX` term for at least one time derivative. Above a threshold, under the
hypotheses of Lemma 4.8 and background time data of order `j` with rate `L ≥ Nprev`, for
`1 ≤ j' ≤ j` with `j' ≤ m₀`, each piece `1 ≤ jp ≤ M` and every time of the stage, the `j'`-th time
derivative of the `RX` term has `C^(m₀ - j')` norm plus velocity norm of its vorticity part at most
`L^j' N^(-1/4) / 8`. -/
private theorem time_rates_force_good_RX_aux_pos (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 → 1 ≤ j' →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M →
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              Def46.FgTh_RX R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) +
              velCnorm (p.m0 - j')
                (biotSavart (fun x ↦ iteratedDerivWithin j' (fun s ↦
                  Def46.FgOm_RX R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  set Lb : ℕ := 2 ^ Mβ with hLbdef
  obtain ⟨N₁, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨cX, _, N₆, hXN⟩ := timeRows_X_node β Cg
  obtain ⟨Crp, hCrp1, _, N₂, hrp⟩ := timeRows_realPacket β Cg
  obtain ⟨Cω, hCω0, N₃, hkit⟩ := realPacket_pieces Pr β Cg k
  obtain ⟨Cb, hCb1, hCbm, N₄, hamp⟩ := timeRows_ampGen β Cg
  obtain ⟨CA, hCA0, eA, cA, hcA1, N₅, hdt⟩ := time_rates_force_good_RX_aux_dtRX β Cg
  obtain ⟨CωS, hCωS⟩ : ∃ C : ℝ, C = ∑ a ∈ Finset.range (k + 1), Cω a := ⟨_, rfl⟩
  have hCωS0 : 0 ≤ CωS := by rw [hCωS]; exact Finset.sum_nonneg fun a _ ↦ hCω0 a
  obtain ⟨N₇, hN₇f⟩ := polylog_absorb
    (256 * ((k : ℝ) + 1) * Crp k * (((2 : ℝ) ^ Mβ) + 1) ^ 2 * ((((2 : ℝ) ^ Mβ) + 1) * 2) ^ k *
      (2 ^ k * 4 ^ k * CωS * (CA * rowG cA k) * ((2 : ℝ) ^ Mβ)) *
        (8 * (((2 : ℝ) ^ Mβ) + 1) * (1 + Cb k)) ^ k)
    (CωS + |Cg| * ((eA : ℝ) + Mβ + 6 * k + 5) + Cb k * k) (7 / 4) (by norm_num)
  refine ⟨max (max (max (max N₂ N₃) (max N₄ N₅)) (max N₁ N₆)) N₇, ?_⟩
  intro p hp hN'' κ B R K Nprev hG hS _ hA hP _ _ j L hBT hNL j' hj' hj'm hj1 t ht jp hjp hjpM
  have hN' := le_trans (le_max_left _ _) hN''
  have hN₇ : N₇ ≤ p.N := le_trans (le_max_right _ _) hN''
  have hN := le_trans (le_max_left _ _) hN'
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN'
  have hN₆ : N₆ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN'
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₄ : N₄ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN₅ : N₅ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hm0 : p.m0 = k := by rw [hkdef]; unfold LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold LayerParams.M; rw [hp]
  have hjMβ : jp ≤ Mβ := hM ▸ hjpM
  have hj'k : j' ≤ k := hm0 ▸ hj'm
  have hBT' : BgTimeData κ p B K j' L := bgTimeData_mono hBT hj'
  have hBT'' : BgTimeData κ p B K (j' - 1) L := bgTimeData_mono hBT (by omega)
  have hab : B.tIn < B.τ := hS.wf.tIn_lt
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := by linarith
  have hL1 : 1 ≤ L := hP1.trans hBT.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hG1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hG0 : 0 ≤ p.gauge Cg := by linarith
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Background.nu; positivity
  set bbar : ℝ := Cb j' * Real.log p.N ^ Cb j' * L with hbbar
  have hCb0 : 0 ≤ Cb j' := zero_le_one.trans (hCb1 j')
  have hbbar0 : 0 ≤ bbar := by positivity
  have hB : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    have h := (hamp p hp hN₄ R K Nprev hG hS hA j' L hBT').2 a ha s hs
    have h1 := hCbm a j' ha
    have h2 := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    calc _ ≤ Cb a * Real.log p.N ^ Cb a * L ^ (a + 1) := h
      _ ≤ Cb j' * Real.log p.N ^ Cb j' * L ^ (a + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hCb0)
            (pow_nonneg hL0 _)
      _ = bbar * L ^ a := by rw [hbbar, pow_succ]; ring
  have hMX := Xt_le_gauge p R K hS hG
  obtain ⟨hRXs, hRX⟩ := hdt p hp hN₅ R K Nprev hG hS hA j' L hBT' (p.gauge Cg ^ 2) hMX
  obtain ⟨hΛ1, hΛN, hPcs⟩ := hkit p hp hN₃ R K Nprev hG hS hA j' L hBT' hNL bbar hbbar0 hB
  obtain ⟨hzP, hLP, hEP, hEsP, hsuppP, hGθ0, _, -⟩ :=
    hPcs jp hjp hjpM 1 (pieceFam Pr p R Nprev jp jp) (Or.inl ⟨rfl, rfl⟩)
  set A : ℕ → ℝ → ℝ := fun i t ↦
    Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i * max (envScale p R 1 t) 0 * lamPow p i
  have hPH := hph p hp hN₁ R K Nprev hG hS t ht
  have hρpos : 0 < p.gammaStar * p.ell := hPH.ℓ'_pos
  have hρ1 : p.gammaStar * p.ell ≤ 1 := le_trans hPH.ℓ'_le (min_le_left _ _)
  have hlamell : 1 ≤ p.N ^ (2 * p.β) * (p.gammaStar * p.ell) :=
    (((hEP 1 le_rfl 0).1).2 0 (Nat.zero_le _) t ht).lam_ell
  set BR : ℕ → ℝ → ℝ := fun n _ ↦
    p.N * Lb * (CA * K.P ^ eA * rowG cA n * (L + K.P ^ 2) ^ n * p.gauge Cg ^ 2 *
      (p.gammaStar * p.ell) ^ (Mβ + 1)) with hBRdef
  have hrG0 : ∀ n, 0 ≤ rowG cA n := fun n ↦ by unfold rowG; positivity
  have hBR0 : ∀ n t, 0 ≤ BR n t := fun n t ↦ by rw [hBRdef]; have := hrG0 n; positivity
  have hrows : ∀ (l : ℕ), l ≤ Lb → ∀ (σ : ℝ), σ = 1 ∨ σ = -1 →
      EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ σ * (p.N * l * R.RX s x)) ∧
      ∀ n ≤ j', ∀ t ∈ Icc B.tIn B.τ, ∀ (v : List (Fin 2)), v.length ≤ k →
      ∀ y ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
        |iteratedPartialDeriv v (fun x ↦
            iteratedDerivWithin n (fun s ↦ σ * (p.N * l * R.RX s x)) (Icc B.tIn B.τ) t) y| ≤
          BR n t * (p.N ^ (2 * p.β)) ^ v.length := by
    intro l hl σ hσ
    have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    refine ⟨contDiffOn_const.mul (contDiffOn_const.mul hRXs), fun n hn t' ht' v _ y hy ↦ ?_⟩
    have e1 :
        (fun x ↦ iteratedDerivWithin n (fun s ↦ σ * (p.N * l * R.RX s x)) (Icc B.tIn B.τ) t') =
        fun x ↦ (σ * (p.N * l)) * iteratedDerivWithin n (fun s ↦ R.RX s x) (Icc B.tIn B.τ) t' := by
      funext x
      have : (fun s ↦ σ * (p.N * l * R.RX s x)) = fun s ↦
          (σ * (p.N * l)) * R.RX s x := by funext s; ring
      rw [this]; exact iteratedDerivWithin_const_mul_field _ _
    rw [e1, Analysis.iterPartial_const_mul, abs_mul, abs_mul, hσ1, one_mul,
        abs_of_nonneg (by positivity : 0 ≤ p.N * (l : ℝ))]
    have h1 := hRX n hn t' ht' _ hρpos hρ1 v y hy
    rw [show ((p.M : ℤ)) = (Mβ : ℤ) by exact_mod_cast hM] at h1
    have h2 := zpow_le_pow_mul_pow _ (p.N ^ (2 * p.β)) hρpos hlamell Mβ v.length
    have hlR : (l : ℝ) ≤ Lb := by exact_mod_cast hl
    have hK0 : 0 ≤ CA * K.P ^ eA * rowG cA n * (L + K.P ^ 2) ^ n * p.gauge Cg ^ 2 := by
      have := hrG0 n; positivity
    calc p.N * l * |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin n (fun s ↦ R.RX s x) (Icc B.tIn B.τ) t') y|
        ≤ p.N * Lb * (CA * K.P ^ eA * rowG cA n * (L + K.P ^ 2) ^ n * p.gauge Cg ^ 2 *
            ((p.gammaStar * p.ell) ^ (Mβ + 1) * (p.N ^ (2 * p.β)) ^ v.length)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hlR hNpos.le)
              (h1.trans (mul_le_mul_of_nonneg_left h2 hK0))
            (abs_nonneg _) (by positivity)
      _ = BR n t' * (p.N ^ (2 * p.β)) ^ v.length := by rw [hBRdef]; ring
  set Gθ : ℕ → ℝ → ℝ := fun n t ↦ 2 ^ k * ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ((((1 : ℕ) : ℝ) * A i t) * BR (n - i) t)
    with hGθdef
  set Gω : ℕ → ℝ → ℝ := fun n t ↦ 2 ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      ((B.nu κ p.N * (((1 : ℕ) : ℝ) * A i t) * Lb) * BR (n - i) t) with hGωdef
  have hA0 : ∀ i t, 0 ≤ ((1 : ℕ) : ℝ) * A i t := hGθ0
  have hGθ0' : ∀ n t, 0 ≤ Gθ n t := fun n t ↦ by
    rw [hGθdef]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (by positivity) (mul_nonneg (hA0 i t) (hBR0 _ t)))
  have hGω0' : ∀ n t, 0 ≤ Gω n t := fun n t ↦ by
    rw [hGωdef]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg hν0 (hA0 i t)) (by positivity)) (hBR0 _ t)))
  set P' : Pres2 := ⟨⟨(pieceFam Pr p R Nprev jp jp).om.L, fun l q s x ↦
      (pieceFam Pr p R Nprev jp jp).om.g l q s x * ((-1) * (p.N * l * R.RX s x))⟩,
    ⟨(pieceFam Pr p R Nprev jp jp).th.L, fun l q s x ↦
      (pieceFam Pr p R Nprev jp jp).th.g l q s x * (1 * (p.N * l * R.RX s x))⟩⟩ with hP'def
  have hLb : (pieceFam Pr p R Nprev jp jp).th.L ≤ Lb ∧ (pieceFam Pr p R Nprev jp jp).om.L ≤ Lb :=
    ⟨hLP.1.trans (Nat.pow_le_pow_right (by norm_num) hjMβ),
      hLP.2.trans (Nat.pow_le_pow_right (by norm_num) hjMβ)⟩
  obtain ⟨hPs', hsupp', hPr'⟩ :=
    time_rates_force_good_RX_aux_twist hab _ R.RX hj1 A BR hν0 hA0 hBR0 hzP hLb hEP hEsP
    hsuppP hRXs hrows Gθ Gω hGθdef hGωdef P' hP'def
  obtain ⟨hTh, hOm⟩ := hrp p hp hN₂ R K Nprev hG hS hA (j' - 1) L hBT'' (p.gauge Cg ^ 2) hMX P' k
      (p.N ^ (2 * p.β)) Gω Gθ
    hΛ1 hΛN hGω0' hGθ0' hPs' hPr' hsupp' j' (by omega) (k - j') (by omega) t ht
  have hFθ : ∀ s x, Def46.FgTh_RX R p.N (pieceFam Pr p R Nprev jp) jp s x =
      Pres2.realOm R.X p.N P' s x := by
    intro s x
    change (∑ l ∈ Finset.range ((pieceFam Pr p R Nprev jp jp).th.L + 1), ∑ q : Fin 2,
        (pieceFam Pr p R Nprev jp jp).th.g l q s x * (p.N * l * R.RX s x) *
          Real.cos (Pres2.phase R.X p.N l q s x)) =
      ∑ l ∈ Finset.range ((pieceFam Pr p R Nprev jp jp).th.L + 1), ∑ q : Fin 2,
        (pieceFam Pr p R Nprev jp jp).th.g l q s x * (1 * (p.N * l * R.RX s x)) *
          Real.cos (Pres2.phase R.X p.N l q s x)
    simp only [one_mul]
  have hFω : ∀ s x, Def46.FgOm_RX R p.N (pieceFam Pr p R Nprev jp) jp s x =
      Pres2.realTh R.X p.N P' s x := by
    intro s x
    change -(∑ l ∈ Finset.range ((pieceFam Pr p R Nprev jp jp).om.L + 1), ∑ q : Fin 2,
        (pieceFam Pr p R Nprev jp jp).om.g l q s x * (p.N * l * R.RX s x) *
          Real.sin (Pres2.phase R.X p.N l q s x)) =
      ∑ l ∈ Finset.range ((pieceFam Pr p R Nprev jp jp).om.L + 1), ∑ q : Fin 2,
        (pieceFam Pr p R Nprev jp jp).om.g l q s x * ((-1) * (p.N * l * R.RX s x)) *
          Real.sin (Pres2.phase R.X p.N l q s x)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  have hθfun :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        Def46.FgTh_RX R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦ Pres2.realOm R.X p.N P' s x) (Icc B.tIn B.τ) t := by
    cas
  have hωfun :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        Def46.FgOm_RX R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦ Pres2.realTh R.X p.N P' s x) (Icc B.tIn B.τ) t := by
    cas
  rw [hm0, hθfun, hωfun]
  have hXs : EnvSmooth (Icc B.tIn B.τ) R.X := (hXN p hp hN₆ R K Nprev hG hS hA j' L hBT' _ hMX).1.1
  have hThs : EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Pres2.realTh R.X p.N P' s x) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∑ l ∈ Finset.range (P'.th.L + 1), ∑ q : Fin 2,
      P'.th.g l q z.1 z.2 * Real.sin (Pres2.phase R.X p.N l q z.1 z.2)) (Icc B.tIn B.τ ×ˢ univ)
    refine ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun q _ ↦ ?_
    exact ((hPs' l q).1).mul (timeRows_realPacket_aux_smooth R.X hXs (p.N * l)
        (Analysis.slotPhase q)).1
  have hωsm : ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin j' (fun s ↦ Pres2.realTh R.X p.N P' s x) (Icc B.tIn B.τ) t) :=
    timeRows_mul_fun_aux_xsmooth hab _ hThs j' t ht
  have hρ2 : 0 < 2 * (p.gammaStar * p.ell) := by linarith
  have hωsupp : tsupport (fun x ↦
      iteratedDerivWithin j' (fun s ↦ Pres2.realTh R.X p.N P' s x) (Icc B.tIn B.τ) t) ⊆
      Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)) := by
    have hz : ∀ x, x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
        iteratedDerivWithin j' (fun s ↦ Pres2.realTh R.X p.N P' s x) (Icc B.tIn B.τ) t = 0 := by
      intro x hx
      have h0 : ∀ s ∈ Icc B.tIn B.τ, Pres2.realTh R.X p.N P' s x = 0 := by
        intro s hs
        change (∑ l ∈ Finset.range (P'.th.L + 1), ∑ q : Fin 2,
            P'.th.g l q s x * Real.sin (Pres2.phase R.X p.N l q s x)) = 0
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx ((hsupp' l q s hs).1 h)), zero_mul]
      have hEq : Set.EqOn (fun s ↦ Pres2.realTh R.X p.N P' s x) (fun _ ↦ (0 : ℝ)) (Icc B.tIn B.τ) :=
        fun s hs ↦ h0 s hs
      rw [iteratedDerivWithin_congr hEq ht, iteratedDerivWithin_const]
      split_ifs <;> rfl
    intro x hx
    by_contra hxb
    have hxc : x ∉ closure (Metric.ball (0 : R2) (p.gammaStar * p.ell)) := by
      rw [closure_ball (0 : R2) (ne_of_gt hρpos)]
      intro hx'
      exact hxb (Metric.closedBall_subset_ball (by linarith) hx')
    have hV : IsOpen (closure (Metric.ball (0 : R2) (p.gammaStar * p.ell)))ᶜ :=
      isClosed_closure.isOpen_compl
    have : x ∉ tsupport (fun x ↦
        iteratedDerivWithin j' (fun s ↦ Pres2.realTh R.X p.N P' s x) (Icc B.tIn B.τ) t) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      exact Filter.eventuallyEq_of_mem (hV.mem_nhds hxc) fun y hy ↦ hz y fun hyb ↦
          hy (subset_closure hyb)
    exact this hx
  have hvel := velCnorm_biotSavart_le_cn _ hρ2 _ hωsm hωsupp (k - j')
  have hγ0 : 0 ≤ p.gammaStar := le_trans zero_le_one hPH.one_le_γ
  have hCrp0 : ∀ n, 0 ≤ Crp n := fun n ↦ zero_le_one.trans (hCrp1 n)
  have h0ω : (0 : ℝ) ≤ Crp (j' + (k - j')) * ((P'.th.L : ℝ) + 1) *
      (p.N * ((P'.th.L : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ (k - j') *
      ∑ a ∈ Finset.range (j' + 1),
        (p.N ^ (1 - 2 * p.β) * ((P'.th.L : ℝ) + 1) * p.gammaStar *
          (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gω (j' - a) t :=
    mul_nonneg (mul_nonneg (mul_nonneg (hCrp0 _) (by positivity)) (by positivity))
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg (by positivity) (hGω0' _ _))
  have hcn := ENNReal.toReal_le_of_le_ofReal h0ω hTh
  have hω' :=
    hvel.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hcn (by positivity : (0 : ℝ) ≤ 4 * (2 * (p.gammaStar * p.ell)))))
  have hfin0 : 0 ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16 :=
    div_nonneg (mul_nonneg (pow_nonneg hL0 _) (Real.rpow_nonneg hNpos.le _)) (by norm_num)
  have hgoal : ∀ (x y : ENNReal), x ≤ ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) →
      y ≤ ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) →
      x + y ≤ ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
    intro x y hx hy
    calc x + y ≤ ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) +
          ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) :=
          add_le_add hx hy
      _ = ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
        rw [← ENNReal.ofReal_add hfin0 hfin0]; congr 1; ring
  have hβp : 0 < p.β := p.β_pos
  have hβ80' : p.β ≤ 1 / 80 := by rw [hp]; exact hβ80
  have hexpo' : 1 + p.β + (k : ℝ) - 2 * p.β * ((Mβ : ℝ) + 1) ≤ -3 := by
    rw [hp]; exact one_add_beta_add_m0_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
  have hγ1 : 1 ≤ p.gammaStar := hPH.one_le_γ
  obtain ⟨sq, hsq⟩ : ∃ sq : ℝ, sq = Real.sqrt (κ / B.Aflat) := ⟨_, rfl⟩
  have hsq0 : 0 ≤ sq := by rw [hsq]; exact Real.sqrt_nonneg _
  have hν : B.nu κ p.N = p.N * sq := by rw [hsq]; rfl
  obtain ⟨-, hnuG⟩ := piece_size_om_aux_nu p B K Nprev Cg hG
  have hsqG : sq ≤ p.gauge Cg := by
    have : p.N * sq ≤ p.N * p.gauge Cg := by rw [hν] at hnuG; exact hnuG
    exact le_of_mul_le_mul_left this hNpos
  obtain ⟨E1, hE1def⟩ : ∃ E1 : ℝ, E1 = envScale p R 1 t := ⟨_, rfl⟩
  obtain ⟨hgr0, hgr⟩ := hA t ht
  have hE10 : 0 ≤ E1 := by
    rw [hE1def]; exact (envScale_le_envScale_one p R t hgr0 hN1 1 le_rfl).1
  have hE1 : E1 ≤ 2 * p.N ^ (-1 + p.β) := by
    rw [hE1def]; unfold envScale
    have : p.N ^ (-(2 * p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
    rw [this, mul_one]; exact hgr
  have hmaxE : max (envScale p R 1 t) 0 = E1 := by rw [hE1def] at hE10 ⊢; exact max_eq_left hE10
  have hσ0 : 0 ≤ B.sigma κ := by unfold Background.sigma; exact Real.sqrt_nonneg _
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = 1 + Cb j' * Real.log p.N ^ Cb j' * B.sigma κ := ⟨_, rfl⟩
  have hlc0 : 0 ≤ Real.log p.N ^ Cb j' := Real.rpow_nonneg hlog0 _
  have hr₁1 : 1 ≤ r₁ := by
    have : 0 ≤ Cb j' * Real.log p.N ^ Cb j' * B.sigma κ := mul_nonneg (mul_nonneg hCb0 hlc0) hσ0
    linarith only [this, hr₁]
  have hr₁0 : 0 ≤ r₁ := zero_le_one.trans hr₁1
  have hLr₁ : L + bbar * B.sigma κ = L * r₁ := by rw [hbbar, hr₁]; ring
  have hΛ0 : 0 ≤ p.N ^ (2 * p.β) := zero_le_one.trans hΛ1
  have hLbR : (1 : ℝ) ≤ (Lb : ℝ) := by rw [hLbdef]; exact_mod_cast Nat.one_le_two_pow
  have hLb0 : (0 : ℝ) ≤ (Lb : ℝ) := zero_le_one.trans hLbR
  have hrGk : ∀ n ≤ k, rowG cA n ≤ rowG cA k := fun n hn ↦ by
    unfold rowG; exact pow_le_pow_right₀ hcA1 (Nat.pow_le_pow_left (by omega) 2)
  have hrG1 : ∀ n, 1 ≤ rowG cA n := fun n ↦ one_le_pow₀ hcA1
  have hP2L : K.P ^ 2 ≤ L := hBT.P2_le
  have hAi : ∀ i ≤ k, ((1 : ℕ) : ℝ) * A i t ≤
      (CωS * Real.log p.N ^ CωS * E1) * (L * r₁ * p.N ^ (2 * p.β)) ^ i := by
    intro i hi
    have hCi : Cω i ≤ CωS := by
      rw [hCωS]; exact Finset.single_le_sum (fun a _ ↦ hCω0 a) (Finset.mem_range.mpr (by omega))
    have hlogi : Real.log p.N ^ Cω i ≤ Real.log p.N ^ CωS :=
      Real.rpow_le_rpow_of_exponent_le hlog1 hCi
    have hlp : lamPow p i = (p.N ^ (2 * p.β)) ^ i := by
      unfold lamPow; rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    rw [Nat.cast_one, one_mul]
    change Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i * max (envScale p R 1 t)
        0 * lamPow p i ≤ _
    rw [hmaxE, hLr₁, hlp]
    calc Cω i * Real.log p.N ^ Cω i * (L * r₁) ^ i * E1 * (p.N ^ (2 * p.β)) ^ i
        = (Cω i * Real.log p.N ^ Cω i * E1) * (L * r₁ * p.N ^ (2 * p.β)) ^ i := by
          rw [mul_pow (L * r₁)]; ring
      _ ≤ (CωS * Real.log p.N ^ CωS * E1) * (L * r₁ * p.N ^ (2 * p.β)) ^ i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul hCi hlogi (Real.rpow_nonneg hlog0 _) hCωS0) hE10)
            (pow_nonneg (mul_nonneg (mul_nonneg hL0 hr₁0) hΛ0) _)
  obtain ⟨Bh, hBh⟩ : ∃ Bh : ℝ, Bh =
      p.N * Lb * (CA * K.P ^ eA * rowG cA k * p.gauge Cg ^ 2 * (p.gammaStar * p.ell) ^ (Mβ + 1)) :=
    ⟨_, rfl⟩
  have hBh0 : 0 ≤ Bh := by rw [hBh]; have := hrG1 k; positivity
  have hBRle : ∀ m ≤ k, BR m t ≤ Bh * (2 * L) ^ m := by
    intro m hm
    have h2L : L + K.P ^ 2 ≤ 2 * L := by linarith only [hP2L]
    have hLP0 : 0 ≤ L + K.P ^ 2 := by positivity
    rw [hBRdef, hBh]
    have := hrG1 m
    calc p.N * Lb * (CA * K.P ^ eA * rowG cA m * (L + K.P ^ 2) ^ m * p.gauge Cg ^ 2 *
        (p.gammaStar * p.ell) ^ (Mβ + 1))
        ≤ p.N * Lb * (CA * K.P ^ eA * rowG cA k * (2 * L) ^ m * p.gauge Cg ^ 2 *
          (p.gammaStar * p.ell) ^ (Mβ + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left (hrGk m hm) (by positivity))
              (pow_le_pow_left₀ hLP0 h2L m)
              (pow_nonneg hLP0 _) (by have := hrG1 k; positivity)) (by positivity)) (by positivity))
                (by positivity)
      _ = _ := by ring
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = 2 ^ k * 4 ^ k * (CωS * Real.log p.N ^ CωS) *
      (CA * K.P ^ eA * rowG cA k * p.gauge Cg ^ 2) * Lb :=
    ⟨_, rfl⟩
  have hK00 : 0 ≤ K0 := by rw [hK0]; have := hrG1 k; positivity
  have hconv : ∀ n ≤ j', ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ((((1 : ℕ) : ℝ) * A i t) * BR (n - i) t) ≤
      4 ^ k * ((CωS * Real.log p.N ^ CωS * E1) * Bh) * (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ n := by
    intro n hn
    have hnk : n ≤ k := hn.trans hj'k
    have hxy : L * r₁ * p.N ^ (2 * p.β) + 2 * L ≤ 2 * (L * (2 * r₁ * p.N ^ (2 * p.β))) := by
      have h1 : 1 ≤ r₁ * p.N ^ (2 * p.β) := one_le_mul_of_one_le_of_one_le hr₁1 hΛ1
      nlinarith only [h1, hL0]
    have h24 : (2 : ℝ) ^ n ≤ 4 ^ k :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 4) n).trans
        (pow_le_pow_right₀ (by norm_num) hnk)
    calc _ ≤ (CωS * Real.log p.N ^ CωS * E1) * Bh * (L * r₁ * p.N ^ (2 * p.β) + 2 * L) ^ n :=
          sum_choose_mul_le_mul_add_pow (fun i _ ↦ hBR0 i t) (by positivity) (by positivity)
            (fun i hi ↦ hAi i (hi.trans hnk)) (fun i hi ↦ hBRle i (hi.trans hnk))
      _ ≤ (CωS * Real.log p.N ^ CωS * E1) * Bh *
          (2 ^ n * (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ n) := by
          rw [← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxy n) (by positivity)
      _ ≤ _ := by
          rw [mul_left_comm]
          exact (mul_le_mul_of_nonneg_right h24 (by positivity)).trans_eq (by ring)
  have hKE : 2 ^ k * (4 ^ k * ((CωS * Real.log p.N ^ CωS * E1) * Bh)) =
      K0 * (E1 * (p.N * (p.gammaStar * p.ell) ^ (Mβ + 1))) := by
    rw [hK0, hBh]; ring
  have hGθb : ∀ n ≤ j', Gθ n t ≤ (K0 * (E1 * (p.N * (p.gammaStar * p.ell) ^ (Mβ + 1)))) *
      (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ n := by
    intro n hn
    rw [hGθdef, ← hKE]
    calc 2 ^ k * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ((((1 : ℕ) : ℝ) * A i t) * BR (n - i) t)
        ≤ 2 ^ k * (4 ^ k * ((CωS * Real.log p.N ^ CωS * E1) * Bh) *
          (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ n) :=
          mul_le_mul_of_nonneg_left (hconv n hn) (by positivity)
      _ = _ := by ring
  have hGωb : ∀ n ≤ j', Gω n t ≤
      (K0 * (Lb * (p.N * sq)) * (E1 * (p.N * (p.gammaStar * p.ell) ^ (Mβ + 1)))) *
      (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ n := by
    intro n hn
    have hsum : ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ((B.nu κ p.N * (((1 : ℕ) : ℝ) * A i t) * Lb) * BR (n - i) t) =
        (B.nu κ p.N * Lb) * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ((((1 : ℕ) : ℝ) * A i t) * BR (n - i) t) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hGωdef]
    dsimp only
    rw [hsum, hν]
    calc 2 ^ k * (p.N * sq * Lb * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ((((1 : ℕ) : ℝ) * A i t) * BR (n - i) t))
        ≤ 2 ^ k * (p.N * sq * Lb *
          (4 ^ k * ((CωS * Real.log p.N ^ CωS * E1) * Bh) *
            (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hconv n hn) (by positivity))
            (by positivity)
      _ = (p.N * sq * Lb) * (2 ^ k * (4 ^ k * ((CωS * Real.log p.N ^ CωS * E1) * Bh))) *
          (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ n := by
          linarith
      _ = _ := by rw [hKE]; ring
  have hT0 : ∀ (Lr : ℕ), 0 ≤ p.N ^ (1 - 2 * p.β) * ((Lr : ℝ) + 1) * p.gammaStar *
      (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2) :=
    fun Lr ↦ by positivity
  have hSθb : ∑ a ∈ Finset.range (j' + 1),
      (p.N ^ (1 - 2 * p.β) * ((P'.om.L : ℝ) + 1) * p.gammaStar *
        (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gθ (j' - a) t ≤
      ∑ a ∈ Finset.range (j' + 1),
      (p.N ^ (1 - 2 * p.β) * ((P'.om.L : ℝ) + 1) * p.gammaStar *
        (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a *
        ((K0 * (E1 * (p.N * (p.gammaStar * p.ell) ^ (Mβ + 1)))) *
          (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ (j' - a)) :=
    Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (hGθb (j' - a) (Nat.sub_le _ _)) (pow_nonneg (hT0 _) _)
  have hSωb : ∑ a ∈ Finset.range (j' + 1),
      (p.N ^ (1 - 2 * p.β) * ((P'.th.L : ℝ) + 1) * p.gammaStar *
        (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gω (j' - a) t ≤
      ∑ a ∈ Finset.range (j' + 1),
      (p.N ^ (1 - 2 * p.β) * ((P'.th.L : ℝ) + 1) * p.gammaStar *
        (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a *
        ((K0 * (Lb * (p.N * sq)) * (E1 * (p.N * (p.gammaStar * p.ell) ^ (Mβ + 1)))) *
          (L * (2 * r₁ * p.N ^ (2 * p.β))) ^ (j' - a)) :=
    Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (hGωb (j' - a) (Nat.sub_le _ _)) (pow_nonneg (hT0 _) _)
  have hSθ0 : 0 ≤ ∑ a ∈ Finset.range (j' + 1),
      (p.N ^ (1 - 2 * p.β) * ((P'.om.L : ℝ) + 1) * p.gammaStar *
        (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gθ (j' - a) t :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (pow_nonneg (hT0 _) _) (hGθ0' _ _)
  have hSω0 : 0 ≤ ∑ a ∈ Finset.range (j' + 1),
      (p.N ^ (1 - 2 * p.β) * ((P'.th.L : ℝ) + 1) * p.gammaStar *
        (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2)) ^ a * Gω (j' - a) t :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (pow_nonneg (hT0 _) _) (hGω0' _ _)
  obtain ⟨G', hG'⟩ : ∃ G' : ℝ, G' = Real.log p.N ^ |Cg| := ⟨_, rfl⟩
  have hGG' : p.gauge Cg ≤ G' := by
    rw [hG']; change Real.log p.N ^ Cg ≤ Real.log p.N ^ |Cg|
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (le_abs_self _)
  have hG'1 : 1 ≤ G' := hG1.trans hGG'
  have hCbk : Cb j' ≤ Cb k := hCbm _ _ hj'k
  have hCbk1 : 1 ≤ Cb k := hCb1 k
  have hCbk0 : 0 ≤ Cb k := zero_le_one.trans hCbk1
  have hσG : B.sigma κ ≤ G' := by
    have h1 : κ * B.Aflat ≤ p.gauge Cg * p.gauge Cg :=
      mul_le_mul hG.kappa.2.1 hG.Aflat.2 (zero_le_one.trans hG.Aflat.1) hG0
    have h2 : B.sigma κ ≤ p.gauge Cg := by
      unfold Background.sigma
      calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) := Real.sqrt_le_sqrt h1
        _ = p.gauge Cg := Real.sqrt_mul_self hG0
    exact h2.trans hGG'
  have hlk1 : 1 ≤ Real.log p.N ^ Cb k := Real.one_le_rpow hlog1 hCbk0
  have hlk0 : 0 ≤ Real.log p.N ^ Cb k := zero_le_one.trans hlk1
  have hr₁le : r₁ ≤ (1 + Cb k) * (Real.log p.N ^ Cb k * G') := by
    have h1 : Cb j' * Real.log p.N ^ Cb j' * B.sigma κ ≤ Cb k * (Real.log p.N ^ Cb k * G') := by
      calc Cb j' * Real.log p.N ^ Cb j' * B.sigma κ ≤ Cb k * Real.log p.N ^ Cb k * G' :=
            mul_le_mul (mul_le_mul hCbk
              (Real.rpow_le_rpow_of_exponent_le hlog1 hCbk) hlc0 hCbk0) hσG hσ0
              (mul_nonneg hCbk0 hlk0)
        _ = _ := by ring
    have h2 : (1 : ℝ) ≤ Real.log p.N ^ Cb k * G' := one_le_mul_of_one_le_of_one_le hlk1 hG'1
    rw [hr₁]; nlinarith only [h1, h2, hCbk1]
  have hLbR' : (Lb : ℝ) = (2 : ℝ) ^ Mβ := by rw [hLbdef]; push_cast; rfl
  have hkk : j' + (k - j') = k := by omega
  have habs : 256 * ((k : ℝ) + 1) * Crp (j' + (k - j')) * ((Lb : ℝ) + 1) ^ 2 *
      (((Lb : ℝ) + 1) * (p.gauge Cg ^ 2 + 1)) ^ k * K0 *
      p.gauge Cg ^ (Mβ + 3) * (4 * ((Lb : ℝ) + 1) * p.gauge Cg * (p.gauge Cg ^ 2 + 1) * r₁) ^ k ≤
        p.N ^ (7 / 4 : ℝ) := by
    have h := hN₇f p.N hN₇
    rw [hkk]
    exact (time_rates_force_good_RX_aux_absorb k Mβ eA (p.gauge Cg) G' K.P (Lb : ℝ) K0 r₁ CωS CA
        (rowG cA k) (Cb k)
      (Real.log p.N) (Crp k) Cg hG1 hGG' hP0 hG.P hLb0 hLbR' hK0 hK00 (hrG1 k) hCA0 hCωS0 hr₁0 hr₁le
        hlog1 hG' (hCrp0 k)).trans h
  obtain ⟨hθa, hωa⟩ := time_rates_force_good_RX_aux_fin k j' Mβ hj'k p.N p.β (p.gauge Cg)
      p.gammaStar K.P L (Lb : ℝ)
    ((P'.om.L : ℕ) : ℝ) ((P'.th.L : ℕ) : ℝ) (p.gammaStar * p.ell) E1 sq (p.N ^ (2 * p.β)) r₁
      (Crp (j' + (k - j'))) K0 _ _
    hN1 hβp hβ80' hexpo' hγ1 hG.gammaStar hP2L hL1 hLbR (Nat.cast_nonneg _)
      (by exact_mod_cast hLb.1)
    (Nat.cast_nonneg _) (by exact_mod_cast hLb.2) hρpos
    (by change p.gammaStar * p.N ^ (-(2 * p.β)) ≤
         _; exact mul_le_mul_of_nonneg_right hG.gammaStar (Real.rpow_nonneg hNpos.le _))
    hE10 hE1 hsq0 hsqG rfl hr₁1 (zero_le_one.trans (hCrp1 _)) hK00 hSθb hSωb hSθ0 hSω0 habs
  exact hgoal _ _ (hOm.trans (ENNReal.ofReal_le_ofReal hθa))
      (hω'.trans (ENNReal.ofReal_le_ofReal hωa))

/-- Time rows of the `RX` term, the force left by the truncated phase equation. Above a threshold,
under the hypotheses of Lemma 4.8 and background time data of order `j` with rate `L ≥ Nprev`, for
`j' ≤ j` with `j' ≤ m₀`, each piece `1 ≤ jp ≤ M` and every time of the stage, the `j'`-th time
derivative of the `RX` term has `C^(m₀ - j')` norm plus velocity norm of its vorticity part at most
`L^j' N^(-1/4) / 8`. The case `j' = 0` comes from Lemma 4.8(g), the others from
`time_rates_force_good_RX_aux_pos`. -/
theorem time_rates_force_good_RX (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M →
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              Def46.FgTh_RX R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) +
              velCnorm (p.m0 - j')
                (biotSavart (fun x ↦ iteratedDerivWithin j' (fun s ↦
                  Def46.FgOm_RX R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2)
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨N₀, hg0⟩ := cnorm_phase_remainder_forces_le Pr β Cg
  obtain ⟨N₁, hpos⟩ := time_rates_force_good_RX_aux_pos Pr β Cg
  refine ⟨max (max N₀ 16) N₁, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hGl hA hP hRh hNp j L hBT hNL j' hj' hj'm t ht jp hjp hjpM
  have hN₀ : N₀ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN16 : (16 : ℝ) ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₁ : N₁ ≤ p.N := le_trans (le_max_right _ _) hN
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith
  rcases Nat.eq_zero_or_pos j' with hj0 | hj1
  · subst hj0
    obtain ⟨hθ0, hω0⟩ := hg0 p hp hN₀ R K Nprev hG hS hA hP jp hjp hjpM t ht
    simp only [iteratedDerivWithin_zero, Nat.sub_zero, pow_zero, one_mul]
    have hroom : p.N ^ (-(2 : ℝ)) ≤ p.N ^ (-(1 / 4 : ℝ)) / 16 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
      have h1 : p.N ^ (-(2 : ℝ)) * 16 ≤ p.N ^ (-(2 : ℝ)) * p.N :=
        mul_le_mul_of_nonneg_left hN16 (Real.rpow_nonneg hNpos.le _)
      have h2 : p.N ^ (-(2 : ℝ)) * p.N = p.N ^ (-(1 : ℝ)) := by
        rw [show p.N ^ (-(2 : ℝ)) * p.N = p.N ^ (-(2 : ℝ)) * p.N ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hNpos]
        norm_num
      have h3 : p.N ^ (-(1 : ℝ)) ≤ p.N ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      linarith
    have h0 : 0 ≤ p.N ^ (-(1 / 4 : ℝ)) / 16 := by positivity
    calc Analysis.cnorm p.m0 (fun x ↦ Def46.FgTh_RX R p.N (pieceFam Pr p R Nprev jp) jp t x) +
          velCnorm p.m0 (biotSavart fun x ↦ Def46.FgOm_RX R p.N (pieceFam Pr p R Nprev jp) jp t x)
        ≤ ENNReal.ofReal (p.N ^ (-(1 / 4 : ℝ)) / 16) + ENNReal.ofReal (p.N ^ (-(1 / 4 : ℝ)) / 16) :=
          add_le_add (hθ0.trans (ENNReal.ofReal_le_ofReal hroom))
            (hω0.trans (ENNReal.ofReal_le_ofReal hroom))
      _ = ENNReal.ofReal (p.N ^ (-(1 / 4 : ℝ)) / 8) := by
        rw [← ENNReal.ofReal_add h0 h0]; congr 1; ring
  · exact hpos p hp hN₁ R K Nprev hG hS hGl hA hP hRh hNp j L hBT hNL j' hj' hj'm hj1
        t ht jp hjp hjpM

end Layer
end BoussinesqBlowup
