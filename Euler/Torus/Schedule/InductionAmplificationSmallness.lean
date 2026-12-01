/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductionAmplificationSmallness.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Schedule.InductionBudget
public import Euler.Torus.Schedule.InductionScales

/-!
# The smallness condition (2.5) of the amplification holds at every step of the schedule

The amplification of a later wave needs `C₀ ε ≤ 1` and `C₀ T^C₀ δ ≤ ε` for the ratio `ε` of its
couplings, the scaled length `T` of its interval and the error size `δ`.
`TorusEuler.exists_induction_amplification_step_comparison` derives both, with `T ≥ 2`, from the
bounds of the induction in its hypotheses, for `ε = L⁻²`, `T = 2 r μ^(-1/8) LNext³` and a parent
frequency `μ ≥ N₀`. `Euler.Torus.Amplification.LaterPhysicalAmplification` applies it with `A = 8`
to the window of each later wave.

## Motivation

Does the comparison with the reference system apply to every wave after the first? Lemma 2.5
and Proposition 2.6 of the paper need the smallness condition (2.5): `C₀ ε ≤ 1` and
`C₀ T^{C₀} δ ≤ ε`, where `T` is the length of the interval in scaled time and `δ` is the error
size (2.4). Item 2 of the proof of Theorem 7.1 (Subsection 7.2) verifies it for wave `j ≥ 2`.
With `μ = λ_{j-1}`, the rate satisfies `c μ^(1/8) ≤ r ≤ C μ^(1/8) L_j`, the scaled length
`T = r (S_j - t_j) = 2 r μ^(-1/8) L_{j+1}³` lies between `2` and `C L_{j+1}⁴`, and (6.6) with the
bounds (7.6) for the older gradient gives
`δ ≤ C (ε⁻¹ L_{j+1}³ μ^(-1/16) + μ^(-3/32) + μ^(-1/4))`. By (1.15) the gains are at most
`(log μ)²`, so a negative power of `μ` beats every power of the gains when `N` is large. This
module carries out this scalar arithmetic.

## The idea

Three facts are combined. First, the older gradient lives one frequency step behind the
parent: `‖B‖ ≤ λ_{j-2}⁹` and `‖Bₜ‖ ≤ λ_{j-2}^18`, and `μ = λ_{j-2}^K` with `K ≥ 320`, so
`‖B‖ ≤ μ^(1/32)` and `‖Bₜ‖ ≤ μ^(1/16)`. Second, these bounds, `r ≥ c μ^(1/8)`, `ν ≥ 1`, `η = ν ε`
and `ε = L_j⁻²` turn the right side of (6.6) into the bound for `δ` with the three powers of `μ`
above. Third, a constant times a power of `log μ` is at most any positive power of `μ` when
`μ` is large, and the gains are at most `(log μ)²`. Hence `C₀ T^{C₀} δ / ε` is at most a
constant times `L_{j+1}^(4C₀+7) μ^(-1/16) ≤ 1`. Also `C₀ ε = C₀ L_j⁻² ≤ 1`, because
`L_j ≥ log μ ≥ 1 + C₀`. The lower bound `T ≥ 2` follows from `T ≥ 2c L_{j+1}³` and
`L_{j+1} ≥ 1/c`.

## Main results

In the statements `μ` is the frequency `λ_{j-1}` of the parent, `old` is `λ_{j-2}`, `L` and
`LNext` are the gains `L_j` and `L_{j+1}`, `ε = L⁻²` is the ratio of the couplings, and
`halfTime = μ^(-1/8) LNext³` is the half length `τ_j`.

* **family** `TorusEuler.exists_induction_amplification_step_comparison`: for every natural
  number `C₀` and reals `A ≥ 0`, `c > 0`, `C ≥ 0` there is `N₀ > 1` such that the following
  holds for `μ ≥ N₀`. Let `μ = old^K(q)` with `b ≥ 1` and `old ≥ 1`, `ν ≥ 1`,
  `c μ^(1/8) ≤ r ≤ C μ^(1/8) L`, `log μ ≤ L ≤ LNext ≤ (log μ)²`, `0 ≤ B ≤ old⁹`, `Bt ≤ old^18`,
  `E ≤ μ^(-1/4)` and `δ ≥ 0`. If `δ ≤ A (2 halfTime (B² + Bt)/(ν ε) + B/r + E/ν)`, which is
  (6.6), then `T = 2 r halfTime` satisfies `T ≥ 2`, `C₀ ε ≤ 1` and `C₀ T^{C₀} δ ≤ ε`.
* **family** `TorusEuler.exists_induction_amplification_smallness`: for `C₀`, `C_T ≥ 0` and
  `C_δ ≥ 0` there is `N₀ > 1` such that, for `μ ≥ N₀`, `log μ ≤ L ≤ LNext ≤ (log μ)²`,
  `0 ≤ T ≤ C_T LNext⁴` and `0 ≤ δ ≤ C_δ (L² LNext³ μ^(-1/16) + μ^(-3/32) + μ^(-1/4))`, both
  inequalities of (2.5) hold with `ε = L⁻²`.
* **family** `TorusEuler.induction_comparison_error_budget`: under the bounds for `r`, `B`,
  `Bt` and `E` above, the right side of (6.6) is at most
  `A (5 + c⁻¹) (L² LNext³ μ^(-1/16) + μ^(-3/32) + μ^(-1/4))`.
* **family** `TorusEuler.induction_normalized_comparison_window`: if
  `c μ^(1/8) ≤ r ≤ C μ^(1/8) L` and `L ≤ LNext`, then
  `2c LNext³ ≤ 2 r halfTime ≤ 2C LNext⁴`.
* **family** `TorusEuler.induction_older_gradient_scales`: if `μ = old^K(q)`, `b ≥ 1`,
  `old ≥ 1`, `B ≤ old⁹` and `Bt ≤ old^18`, then `B ≤ μ^(1/32)` and `Bt ≤ μ^(1/16)`.
* **lemma** `TorusEuler.exists_uniform_log_gain_budget`: for finitely many constants `C_k ≥ 0`,
  powers `p_k` and exponents `a_k > 0` there is `N₀ > 1` such that `C_k L^(p_k) ≤ μ^(a_k)` for
  all `k`, all `μ ≥ N₀` and all `0 ≤ L ≤ (log μ)²`.

## Relations

The ratio `ε = L⁻²` is `couplingRatioOfGain` (`Euler.Torus.Schedule.InductionScales`) and the
exponent `K` is `frequencyExponent` (`Euler.Torus.Schedule.FrequencySchedule`). The bound (6.6),
the last hypothesis of the main theorem, is
`MovingWaveVector.amplificationPhysicalError_le_movingFrame`
(`Euler.Torus.Launch.FrameCouplingVariation`), with `A = 8`.

`exists_induction_amplification_step_comparison` is used with `A = 8` by
`exists_frequencySchedule_laterPhysicalWindow`
(`Euler.Torus.Amplification.LaterPhysicalAmplification`), which builds the amplification data
of a later wave. `exists_uniform_log_gain_budget` is also used in
`Euler.Torus.Induction.WaveSwitchBound`, and `induction_normalized_comparison_window` in
`Euler.Torus.Limit.InductiveStages`.

## What stays open

The threshold `N₀` is not computed: it comes from the limit `(log μ)^n / μ^α → 0`. The bounds
for the rate `r` (from the strength (7.3)), for the older gradient (7.6), for the error `E`
(from (T4)), the inequalities `log μ ≤ L ≤ LNext ≤ (log μ)²` (from (1.15)) and the bound (6.6)
itself are hypotheses; the induction supplies them. The number `C₀` is arbitrary here; the
theorems of the amplification ask for `C₀` above an absolute threshold.
-/

@[expose] public section

namespace TorusEuler

open Filter

private theorem eventually_scaled_log_pow_le_rpow (n : ℕ) {C α : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α) :
    ∀ᶠ μ : ℝ in atTop, C * (Real.log μ) ^ n ≤ μ ^ α := by
  have h := ((isLittleO_log_rpow_rpow_atTop (n : ℝ) hα).const_mul_left C).eventuallyLE
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with μ hμ hμ₁
  rw [Real.rpow_natCast, Real.norm_of_nonneg (mul_nonneg hC
    (pow_nonneg (Real.log_nonneg hμ₁) _)), Real.norm_of_nonneg (Real.rpow_nonneg
      (zero_le_one.trans hμ₁) _)] at hμ
  exact hμ

/-- The gain bound (1.15) absorbs any finite family of fixed polynomial
losses in positive powers of the base frequency, with a common threshold. For a finite family
of constants `C k ≥ 0`, natural powers `p k` and exponents `a k > 0` there is `N₀ > 1` such that
`C k * L ^ p k ≤ μ ^ a k` for all `k`, all `μ ≥ N₀` and all `L` with `0 ≤ L ≤ (log μ) ^ 2`. In the
induction `L` is a logarithmic gain, which (1.15) bounds by `(log μ)²`; so every loss of a fixed
power of a gain is below every positive power of the frequency. The proof: `(log μ) ^ n` is
negligible against `μ ^ α` as `μ → ∞`, and finitely many such requirements have a common
threshold. -/
theorem exists_uniform_log_gain_budget {ι : Type*} [Finite ι]
    (C : ι → ℝ) (p : ι → ℕ) (a : ι → ℝ) (hC : ∀ k, 0 ≤ C k) (ha : ∀ k, 0 < a k) :
    ∃ N₀ : ℝ, 1 < N₀ ∧
      ∀ μ ≥ N₀, ∀ L, 0 ≤ L → L ≤ (Real.log μ) ^ 2 → ∀ k, C k * L ^ p k ≤ μ ^ a k := by
  have h : ∀ᶠ μ : ℝ in atTop, ∀ k, C k * (Real.log μ) ^ (2 * p k) ≤ μ ^ a k :=
    eventually_all.mpr fun k => eventually_scaled_log_pow_le_rpow (2 * p k) (hC k) (ha k)
  obtain ⟨R, hR⟩ := eventually_atTop.mp h
  refine ⟨max 2 R, (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _), ?_⟩
  intro μ hμ L hL hLog k
  calc
    C k * L ^ p k ≤ C k * ((Real.log μ) ^ 2) ^ p k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hLog _) (hC k)
    _ = C k * (Real.log μ) ^ (2 * p k) := by rw [pow_mul]
    _ ≤ μ ^ a k := hR μ ((le_max_right _ _).trans hμ) k

/-- Item 2 of the proof of Theorem 7.1 uses the gradient estimates (7.6)
one frequency step behind the parent, then expresses them at the parent scale. If
`μ = old ^ frequencyExponent b q` with `b ≥ 1` and `old ≥ 1`, then `B ≤ old ^ 9` and
`Bt ≤ old ^ 18` give `B ≤ μ ^ (1/32)` and `Bt ≤ μ ^ (1/16)`. In the paper `old = λ_{j-2}`,
`μ = λ_{j-1}`, and `B`, `Bt` bound the older gradient and its time derivative. The proof: the
exponent is at least `320`, and `9 ≤ 320 / 32`, `18 ≤ 320 / 16`. -/
theorem induction_older_gradient_scales {old μ B Bt : ℝ} {b q : ℕ}
    (hb : 1 ≤ b) (hold : 1 ≤ old) (hμ : μ = old ^ frequencyExponent b q)
    (hB : B ≤ old ^ 9) (hBt : Bt ≤ old ^ 18) :
    B ≤ μ ^ (1 / 32 : ℝ) ∧ Bt ≤ μ ^ (1 / 16 : ℝ) := by
  have hK : 320 ≤ frequencyExponent b q := by
    change 320 * 1 * 1 ≤ 320 * b * (q + 1)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 320 hb) (Nat.succ_pos _)
  have hK' : (320 : ℝ) ≤ frequencyExponent b q := by exact_mod_cast hK
  have hpow (n : ℕ) (a : ℝ) (ha : (n : ℝ) ≤ (frequencyExponent b q : ℝ) * a) :
      old ^ n ≤ μ ^ a := by
    rw [hμ, ← Real.rpow_natCast old n, ← Real.rpow_natCast old (frequencyExponent b q),
      ← Real.rpow_mul (zero_le_one.trans hold)]
    exact Real.rpow_le_rpow_of_exponent_le hold ha
  exact ⟨hB.trans (hpow 9 _ (by push_cast; linarith)),
    hBt.trans (hpow 18 _ (by push_cast; linarith))⟩

/-- Substitution of the preceding gradient and residual bounds into (6.6)
gives the three decay powers used in item 2 of the proof of Theorem 7.1.
`B`, `Bt`, and `E` are upper bounds for the three supremum norms. Let `μ ≥ 1`, `ν ≥ 1`,
`r ≥ c * μ ^ (1/8)` with `c > 0`, `L > 0`, `LNext ≥ 0`, `0 ≤ B ≤ μ ^ (1/32)`, `Bt ≤ μ ^ (1/16)` and
`E ≤ μ ^ (-1/4)`. If `δ` is at most `A` times the right side of (6.6), with the half length
`μ ^ (-1/8) * LNext ^ 3` and `η = ν * L⁻²`, then
`δ ≤ A * (5 + c⁻¹) * (L ^ 2 * LNext ^ 3 * μ ^ (-1/16) + μ ^ (-3/32) + μ ^ (-1/4))`. This is the
displayed bound for `δ` in item 2; `exists_induction_amplification_step_comparison` uses it. The
proof estimates the three terms of (6.6) one by one. -/
theorem induction_comparison_error_budget {μ ν r L LNext B Bt E δ A c : ℝ}
    (hμ : 1 ≤ μ) (hν : 1 ≤ ν) (hc : 0 < c) (hr : c * μ ^ (1 / 8 : ℝ) ≤ r)
    (hL : 0 < L) (hLNext : 0 ≤ LNext) (hA : 0 ≤ A) (hB₀ : 0 ≤ B)
    (hB : B ≤ μ ^ (1 / 32 : ℝ)) (hBt : Bt ≤ μ ^ (1 / 16 : ℝ))
    (hE : E ≤ μ ^ (-1 / 4 : ℝ))
    (hδ : δ ≤ A * (2 * (μ ^ (-1 / 8 : ℝ) * LNext ^ 3) * (B ^ 2 + Bt) /
      (ν * couplingRatioOfGain L) + B / r + E / ν)) :
    δ ≤ A * (5 + c⁻¹) *
      (L ^ 2 * LNext ^ 3 * μ ^ (-1 / 16 : ℝ) + μ ^ (-3 / 32 : ℝ) + μ ^ (-1 / 4 : ℝ)) := by
  have hμ₀ : 0 < μ := zero_lt_one.trans_le hμ
  have hν₀ : 0 < ν := zero_lt_one.trans_le hν
  have hr₀ : 0 < r := (mul_pos hc (Real.rpow_pos_of_pos hμ₀ _)).trans_le hr
  have hε : 0 < couplingRatioOfGain L := inv_pos.mpr (pow_pos hL _)
  have hSquare : (μ ^ (1 / 32 : ℝ)) ^ (2 : ℕ) = μ ^ (1 / 16 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμ₀.le]
    norm_num
  -- the sum `B ^ 2 + Bt` is at most `2 * μ ^ (1/16)`
  have hDeriv : B ^ 2 + Bt ≤ 2 * μ ^ (1 / 16 : ℝ) := by
    have h := (pow_le_pow_left₀ hB₀ hB 2)
    rw [hSquare] at h
    linarith
  have hDenom : (couplingRatioOfGain L) ≤ ν * couplingRatioOfGain L :=
    le_mul_of_one_le_left hε.le hν
  -- the three terms of (6.6), one by one
  have h₁ : 2 * (μ ^ (-1 / 8 : ℝ) * LNext ^ 3) * (B ^ 2 + Bt) /
       (ν * couplingRatioOfGain L) ≤ 4 * (L ^ 2 * LNext ^ 3 * μ ^ (-1 / 16 : ℝ)) := by
    calc
      _ ≤ (2 * (μ ^ (-1 / 8 : ℝ) * LNext ^ 3) * (2 * μ ^ (1 / 16 : ℝ))) /
          (ν * couplingRatioOfGain L) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDeriv (by positivity)) (by positivity)
      _ ≤ (2 * (μ ^ (-1 / 8 : ℝ) * LNext ^ 3) * (2 * μ ^ (1 / 16 : ℝ))) /
          couplingRatioOfGain L :=
        div_le_div_of_nonneg_left (by positivity) hε hDenom
      _ = _ := by
        have hPowers : μ ^ (-1 / 8 : ℝ) * μ ^ (1 / 16 : ℝ) = μ ^ (-1 / 16 : ℝ) := by
          rw [← Real.rpow_add hμ₀]
          norm_num
        rw [couplingRatioOfGain, div_inv_eq_mul, ← hPowers]
        ring
  have h₂ : B / r ≤ c⁻¹ * μ ^ (-3 / 32 : ℝ) := by
    calc
      _ ≤ (μ ^ (1 / 32 : ℝ)) / r := div_le_div_of_nonneg_right hB hr₀.le
      _ ≤ (μ ^ (1 / 32 : ℝ)) / (c * μ ^ (1 / 8 : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hr
      _ = _ := by
        rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hμ₀.le]
        rw [mul_left_comm, ← Real.rpow_add hμ₀]
        norm_num
  have h₃ : E / ν ≤ μ ^ (-1 / 4 : ℝ) :=
    (div_le_div_of_nonneg_right hE hν₀.le).trans (div_le_self (by positivity) hν)
  -- add the three terms and enlarge the constants to `5 + c⁻¹`
  have hC4 : 4 ≤ 5 + c⁻¹ := by linarith [inv_nonneg.mpr hc.le]
  have hC1 : 1 ≤ 5 + c⁻¹ := by linarith [inv_nonneg.mpr hc.le]
  have hCr : c⁻¹ ≤ 5 + c⁻¹ := by linarith
  calc
    δ ≤ A * (4 * (L ^ 2 * LNext ^ 3 * μ ^ (-1 / 16 : ℝ)) +
        c⁻¹ * μ ^ (-3 / 32 : ℝ) + μ ^ (-1 / 4 : ℝ)) :=
      hδ.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) hA)
    _ ≤ A * ((5 + c⁻¹) * (L ^ 2 * LNext ^ 3 * μ ^ (-1 / 16 : ℝ)) +
        (5 + c⁻¹) * μ ^ (-3 / 32 : ℝ) + (5 + c⁻¹) * μ ^ (-1 / 4 : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) hA
      · exact mul_le_mul_of_nonneg_right hC4 (by positivity)
      · exact mul_le_mul_of_nonneg_right hCr (by positivity)
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1
          (Real.rpow_nonneg hμ₀.le (-1 / 4 : ℝ))
    _ = _ := by ring

/-- For the two successive gains of item 2 in Theorem 7.1, the bounds on the
normalized window and the error imply both smallness inequalities (2.5)
uniformly above one base frequency. For a natural number `C₀` and reals `C_T ≥ 0`, `C_δ ≥ 0`
there is `N₀ > 1` such that, for all `μ ≥ N₀` and all `L`, `LNext`, `T`, `δ` with
`log μ ≤ L ≤ LNext ≤ (log μ) ^ 2`, `0 ≤ T ≤ C_T * LNext ^ 4` and
`0 ≤ δ ≤ C_δ * (L ^ 2 * LNext ^ 3 * μ ^ (-1/16) + μ ^ (-3/32) + μ ^ (-1/4))`, one has
`C₀ * ε ≤ 1` and `C₀ * T ^ C₀ * δ ≤ ε` with `ε = L⁻²`. These are the two inequalities (2.5) of the
paper for a later wave. The proof bounds `C₀ * T ^ C₀ * δ * L ^ 2` by a constant times
`LNext ^ (4 * C₀ + 7) * μ ^ (-1/16)` and applies `exists_uniform_log_gain_budget`. -/
theorem exists_induction_amplification_smallness (C₀ : ℕ) (C_T C_δ : ℝ)
    (hCT : 0 ≤ C_T) (hCδ : 0 ≤ C_δ) :
    ∃ N₀ : ℝ, 1 < N₀ ∧ ∀ μ ≥ N₀, ∀ L LNext T δ : ℝ,
      Real.log μ ≤ L → L ≤ LNext → LNext ≤ (Real.log μ) ^ 2 →
      0 ≤ T → T ≤ C_T * LNext ^ 4 → 0 ≤ δ →
      δ ≤ C_δ * (L ^ 2 * LNext ^ 3 * μ ^ (-1 / 16 : ℝ) +
        μ ^ (-3 / 32 : ℝ) + μ ^ (-1 / 4 : ℝ)) →
      (C₀ : ℝ) * couplingRatioOfGain L ≤ 1 ∧
        (C₀ : ℝ) * T ^ C₀ * δ ≤ couplingRatioOfGain L := by
  -- the threshold: beyond `N` the number `A * LNext ^ p` is at most `μ ^ (1/16)`
  let p := 4 * C₀ + 7
  let A : ℝ := 3 * (C₀ : ℝ) * C_T ^ C₀ * C_δ
  obtain ⟨N, hN, hBudget⟩ := exists_uniform_log_gain_budget
    (ι := Unit) (fun _ => A) (fun _ => p) (fun _ => 1 / 16)
    (fun _ => by dsimp [A]; positivity) (fun _ => by norm_num)
  let top := max N (Real.exp (1 + (C₀ : ℝ)))
  refine ⟨top, hN.trans_le (le_max_left _ _), ?_⟩
  intro μ hμ L LNext T δ hLogL hLLNext hLNextLog hT₀ hT hδ₀ hδ
  have hμ₁ : 1 ≤ μ := hN.le.trans ((le_max_left _ _).trans hμ)
  have hμ₀ : 0 < μ := zero_lt_one.trans_le hμ₁
  have hLog : 1 + (C₀ : ℝ) ≤ Real.log μ := by
    have h := Real.log_le_log (Real.exp_pos (1 + (C₀ : ℝ)))
      (show Real.exp (1 + (C₀ : ℝ)) ≤ μ from (le_max_right _ _).trans hμ)
    rwa [Real.log_exp] at h
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hLNext₁ : 1 ≤ LNext := hL₁.trans hLLNext
  have hLNext₀ : 0 ≤ LNext := zero_le_one.trans hLNext₁
  have hLsq : L ^ 2 ≤ LNext ^ 2 := pow_le_pow_left₀ hL₀.le hLLNext 2
  have hLNext5 : 1 ≤ LNext ^ (5 : ℕ) := one_le_pow₀ hLNext₁
  have hInv : μ ^ (-1 / 16 : ℝ) ≤ LNext ^ 5 * μ ^ (-1 / 16 : ℝ) :=
    le_mul_of_one_le_left (by positivity) hLNext5
  -- each of the three terms of the bound for `δ` is at most `LNext ^ 5 * μ ^ (-1/16)`
  have hmain : L ^ 2 * LNext ^ 3 * μ ^ (-1 / 16 : ℝ) ≤
      LNext ^ 5 * μ ^ (-1 / 16 : ℝ) := by
    rw [show LNext ^ (5 : ℕ) = LNext ^ 2 * LNext ^ 3 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLsq (by positivity))
      (by positivity)
  have hsecond : μ ^ (-3 / 32 : ℝ) ≤ LNext ^ 5 * μ ^ (-1 / 16 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hμ₁
      (by norm_num : (-3 / 32 : ℝ) ≤ -1 / 16)).trans hInv
  have hthird : μ ^ (-1 / 4 : ℝ) ≤ LNext ^ 5 * μ ^ (-1 / 16 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hμ₁
      (by norm_num : (-1 / 4 : ℝ) ≤ -1 / 16)).trans hInv
  have hδ' : δ ≤ 3 * C_δ * (LNext ^ 5 * μ ^ (-1 / 16 : ℝ)) := by
    exact hδ.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add hmain hsecond) hthird) hCδ).trans_eq
      (by ring))
  have hTPow : T ^ C₀ ≤ (C_T * LNext ^ 4) ^ C₀ := pow_le_pow_left₀ hT₀ hT _
  -- the second inequality of (2.5), multiplied by `L ^ 2`
  have hProd : (C₀ : ℝ) * T ^ C₀ * δ * L ^ 2 ≤ 1 := by
    calc
      _ ≤ (C₀ : ℝ) * ((C_T * LNext ^ 4) ^ C₀) *
          (3 * C_δ * (LNext ^ 5 * μ ^ (-1 / 16 : ℝ))) * LNext ^ 2 := by
        gcongr
      _ = A * LNext ^ p * μ ^ (-1 / 16 : ℝ) := by
        have hP : LNext ^ p = LNext ^ (4 * C₀) * LNext ^ 5 * LNext ^ 2 := by
          dsimp [p]
          rw [show 4 * C₀ + 7 = (4 * C₀ + 5) + 2 by omega, pow_add, pow_add]
        rw [hP, mul_pow, ← pow_mul]
        unfold A
        ring
      _ ≤ μ ^ (1 / 16 : ℝ) * μ ^ (-1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (hBudget μ ((le_max_left _ _).trans hμ) LNext hLNext₀ hLNextLog ()) (by positivity)
      _ = 1 := by rw [← Real.rpow_add hμ₀]; norm_num
  -- the two inequalities, with `ε = L⁻²`
  unfold couplingRatioOfGain
  constructor
  · rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (sq_pos_of_pos hL₀)).mpr
    have hLsq₁ : L ≤ L ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right hL₀.le hL₁
    linarith
  · rw [← one_div]
    exact (le_div_iff₀ (sq_pos_of_pos hL₀)).mpr hProd

/-- Bounds for the length of the normalized comparison window
`2 * r * μ^(-1/8) * LNext^3` used in item 2 of Theorem 7.1. If `μ > 0`, `C ≥ 0`,
`0 ≤ L ≤ LNext` and `c * μ ^ (1/8) ≤ r ≤ C * μ ^ (1/8) * L`, then the scaled length
`T = 2 * r * (μ ^ (-1/8) * LNext ^ 3)` satisfies `2 * c * LNext ^ 3 ≤ T ≤ 2 * C * LNext ^ 4`. In
the paper this is the statement that `r (S_j - t_j)` lies between `2` and `C L_{j+1}⁴`; the
upper bound enters the smallness condition and the lower bound gives `T ≥ 2`. The proof
multiplies the bounds for `r` by the half length. -/
theorem induction_normalized_comparison_window {μ r L LNext c C : ℝ}
    (hμ : 0 < μ) (hC : 0 ≤ C) (hLNext : 0 ≤ LNext) (hL : L ≤ LNext)
    (hrLo : c * μ ^ (1 / 8 : ℝ) ≤ r) (hrHi : r ≤ C * μ ^ (1 / 8 : ℝ) * L) :
    let halfTime := μ ^ (-1 / 8 : ℝ) * LNext ^ 3
    2 * c * LNext ^ 3 ≤ 2 * r * halfTime ∧ 2 * r * halfTime ≤ (2 * C) * LNext ^ 4 := by
  let halfTime := μ ^ (-1 / 8 : ℝ) * LNext ^ 3
  have hhalf : 0 ≤ halfTime := by unfold halfTime; positivity
  have hPowers : μ ^ (1 / 8 : ℝ) * μ ^ (-1 / 8 : ℝ) = 1 := by
    rw [← Real.rpow_add hμ]
    norm_num
  have hCancel : μ ^ (1 / 8 : ℝ) * halfTime = LNext ^ 3 := by
    unfold halfTime
    rw [← mul_assoc, hPowers, one_mul]
  constructor
  · calc
      2 * c * LNext ^ 3 = 2 * (c * μ ^ (1 / 8 : ℝ)) * halfTime := by
        rw [show 2 * (c * μ ^ (1 / 8 : ℝ)) * halfTime =
          (2 * c) * (μ ^ (1 / 8 : ℝ) * halfTime) by ring, hCancel]
      _ ≤ 2 * r * halfTime :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrLo (by norm_num)) hhalf
  · calc
      2 * r * halfTime ≤ 2 * (C * μ ^ (1 / 8 : ℝ) * L) * halfTime :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrHi (by norm_num)) hhalf
      _ = (2 * C) * (L * LNext ^ 3) := by
        rw [show 2 * (C * μ ^ (1 / 8 : ℝ) * L) * halfTime =
          (2 * C) * (L * (μ ^ (1 / 8 : ℝ) * halfTime)) by ring, hCancel]
      _ ≤ _ := by
        rw [pow_succ LNext 3, mul_comm (LNext ^ 3) LNext]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (by positivity)) (by positivity)

/-- The estimates on the older gradient, the preceding strength through
its comparison rate, the residual and the gains give (2.5) on the actual
normalized interval of item 2 in Theorem 7.1. The last hypothesis is the
physical-frame error estimate (6.6). For a natural number `C₀` and reals `A ≥ 0`, `c > 0`,
`C ≥ 0` there is `N₀ > 1` such that the following holds for `μ ≥ N₀`. Let
`μ = old ^ frequencyExponent b q` with `b ≥ 1` and `old ≥ 1`, let `ν ≥ 1`,
`c * μ ^ (1/8) ≤ r ≤ C * μ ^ (1/8) * L`, `log μ ≤ L ≤ LNext ≤ (log μ) ^ 2`, `0 ≤ B ≤ old ^ 9`,
`Bt ≤ old ^ 18`, `E ≤ μ ^ (-1/4)` and `δ ≥ 0`. Put `halfTime = μ ^ (-1/8) * LNext ^ 3`,
`T = 2 * r * halfTime` and `ε = L⁻²`. If
`δ ≤ A * (2 * halfTime * (B ^ 2 + Bt) / (ν * ε) + B / r + E / ν)`, then `2 ≤ T`, `C₀ * ε ≤ 1` and
`C₀ * T ^ C₀ * δ ≤ ε`.

This is item 2 of the proof of Theorem 7.1 of the paper: for a later wave the scaled interval
has length at least two and the smallness condition (2.5) holds, so Lemma 2.5 and
Proposition 2.6 apply. It is used with `A = 8` to build the amplification data of each later
wave. The proof combines the four statements above. -/
theorem exists_induction_amplification_step_comparison (C₀ : ℕ) (A c C : ℝ)
    (hA : 0 ≤ A) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ N₀ : ℝ, 1 < N₀ ∧
      ∀ {old μ ν r L LNext B Bt E δ : ℝ} {b q : ℕ},
        N₀ ≤ μ → 1 ≤ b → 1 ≤ old → μ = old ^ frequencyExponent b q →
        1 ≤ ν → c * μ ^ (1 / 8 : ℝ) ≤ r → r ≤ C * μ ^ (1 / 8 : ℝ) * L →
        Real.log μ ≤ L → L ≤ LNext → LNext ≤ (Real.log μ) ^ 2 →
        0 ≤ B → B ≤ old ^ 9 → Bt ≤ old ^ 18 → E ≤ μ ^ (-1 / 4 : ℝ) → 0 ≤ δ →
        let halfTime := μ ^ (-1 / 8 : ℝ) * LNext ^ 3
        let T := 2 * r * halfTime
        let ε := couplingRatioOfGain L
        δ ≤ A * (2 * halfTime * (B ^ 2 + Bt) / (ν * ε) + B / r + E / ν) →
        2 ≤ T ∧ (C₀ : ℝ) * ε ≤ 1 ∧ (C₀ : ℝ) * T ^ C₀ * δ ≤ ε := by
  obtain ⟨N, hN, hSmall⟩ :=
    exists_induction_amplification_smallness C₀ (2 * C) (A * (5 + c⁻¹)) (by positivity) (by positivity)
  let top := max N (Real.exp (1 + c⁻¹))
  refine ⟨top, hN.trans_le (le_max_left _ _), ?_⟩
  intro old μ ν r L LNext B Bt E δ b q htop hb hold hRec hν hrLo hrHi
    hLogL hLLNext hLNextLog hB₀ hB hBt hE hδ₀ halfTime T ε hδ
  have hLarge : N ≤ μ := (le_max_left _ _).trans htop
  have hμ : 1 ≤ μ := hN.le.trans hLarge
  have hLog : 1 + c⁻¹ ≤ Real.log μ := by
    have h := Real.log_le_log (Real.exp_pos (1 + c⁻¹))
      (show Real.exp (1 + c⁻¹) ≤ μ from (le_max_right _ _).trans htop)
    rwa [Real.log_exp] at h
  have hL : 0 < L := by linarith [inv_nonneg.mpr hc.le]
  have hLNext₁ : 1 ≤ LNext := by linarith [inv_nonneg.mpr hc.le]
  have hLNext₀ := zero_le_one.trans hLNext₁
  have hInv : c⁻¹ ≤ LNext ^ (3 : ℕ) := (show c⁻¹ ≤ LNext by linarith).trans
    (le_self_pow₀ hLNext₁ (by decide))
  have hClock : 2 ≤ 2 * c * LNext ^ (3 : ℕ) := by
    have h := mul_le_mul_of_nonneg_left hInv hc.le
    rw [mul_inv_cancel₀ hc.ne'] at h
    linarith
  obtain ⟨hTLo, hTHi⟩ := induction_normalized_comparison_window (zero_lt_one.trans_le hμ) hC
    hLNext₀ hLLNext hrLo hrHi
  have hT₂ : 2 ≤ T := hClock.trans hTLo
  obtain ⟨hBG, hBtG⟩ := induction_older_gradient_scales hb hold hRec hB hBt
  have hError := induction_comparison_error_budget hμ hν hc hrLo hL hLNext₀ hA hB₀ hBG hBtG hE hδ
  exact ⟨hT₂, hSmall μ hLarge L LNext T δ hLogL hLLNext hLNextLog
    ((by norm_num : (0 : ℝ) ≤ 2).trans hT₂) hTHi hδ₀ hError⟩

end TorusEuler
