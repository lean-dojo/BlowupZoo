/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.TowerData.Schedule
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Escalation of `β`

The rule that decides, stage by stage, whether the next layer keeps the parent's `β` or halves it.
`Esc` is the escalation condition (equation (9.13) of the book): the stage ratio must pay for the
logarithmic terms of the next gap law instance and for the frequency threshold of `β`. `HalvingRule`
halves `β` whenever `Esc` holds for the halved value.

`esc_gap` turns `Esc` and the growth record `MoveOut` of a stage into the next instance of the gap
law, `esc_available` shows that `Esc` for the current `β` always passes to the next stage, and
`beta_tendsto_zero` shows that under the gap law the halvings happen infinitely often, so `β → 0`
and `m0 β → ∞`. Chapters 09 and 10 use these facts.
-/

public section

noncomputable section
open Real Set Filter Topology Finset

namespace BoussinesqBlowup
namespace SolutionConstruction
namespace Escalation

open Tower.Schedule

/-- The order `m0 = ⌊1 / (8 β)⌋ - 10` of a layer with parameter `β`. -/
@[expose] def m0 (β : ℝ) : ℕ := Nat.floor (1 / (8 * β)) - 10
/-- The fraction `q_β = β / (m0 + β)` of the log growth that goes into `β log N`. -/
@[expose] def qβ (β : ℝ) : ℝ := β / (m0 β + β)

/-- The escalation condition at stage `n` for `β`:
`(5 n + 1) log frakA n + 4 |log κ| + 104 ≤ q_β rho n^(1/2)` and `log NStar β ≤ 5.07 β rho n^(1/2)`.
-/
structure Esc (NStar : ℝ → ℝ) (κ : ℝ) (frakA rho : ℕ → ℝ) (n : ℕ) (β : ℝ) : Prop where
  /-- The ratio pays for the logarithms of the next gap law instance. -/
  a : (5 * (n : ℝ) + 1) * Real.log (frakA n) + 4 * |Real.log κ| + 104 ≤ qβ β * rho n ^ (1 / 2 : ℝ)
  /-- The ratio pays for the frequency threshold of `β`. -/
  b : Real.log (NStar β) ≤ 5.07 * β * rho n ^ (1 / 2 : ℝ)

/-- The growth record of stage `n`: positivity, `N (n + 1) > 1`, `β (n + 1) < 1/2`, the stretch
`gammaHat ≥ 3.2`, the steering in `(0, 0.45]`, `β log N = q_β Λ`, the gain `Λ ≥ 0.634 rho n^(1/2)`,
the lower bound on the next ratio from the growth, and `frakA (n + 1) = frakA n rho (n + 1)`. -/
structure MoveOut (κ : ℝ) (frakA rho N Λ β steer gammaHat : ℕ → ℝ) (n : ℕ) : Prop where
  /-- The buoyancy constant is positive. -/
  κ_pos : 0 < κ
  /-- The amplitude `𝔄_n` is positive. -/
  frakA_pos : 0 < frakA n
  /-- The next frequency exceeds `1`. -/
  N_gt : 1 < N (n + 1)
  /-- The next `β` lies in `(0, 1/2)`. -/
  beta_range : 0 < β (n + 1) ∧ β (n + 1) < 1 / 2
  /-- The stretch `γ̂` is at least `3.2`. -/
  gammaHat_ge : 3.2 ≤ gammaHat (n + 1)
  /-- The steering constant is at most `0.45`. -/
  steer_le : steer (n + 1) ≤ 0.45
  /-- The steering constant is positive. -/
  steer_pos : 0 < steer (n + 1)
  /-- `β log N = q_β Λ`. -/
  logN : β (n + 1) * Real.log (N (n + 1)) = qβ (β (n + 1)) * Λ (n + 1)
  /-- The gain `Λ ≥ 0.634 ρ_n^{1/2}`. -/
  Λ_ge : 0.634 * rho n ^ (1 / 2 : ℝ) ≤ Λ (n + 1)
  /-- The next ratio `ρ_{n+1}` is at least the growth bound. -/
  rho_next : gammaHat (n + 1) * (steer (n + 1) * frakA n ^ (-(1 / 3 : ℝ)))⁻¹ *
    N (n + 1) ^ β (n + 1) /
      (2.19 * (frakA n / κ)) ≤ rho (n + 1)
  /-- `𝔄_{n+1} = 𝔄_n ρ_{n+1}`. -/
  mult : frakA (n + 1) = frakA n * rho (n + 1)

/-- `log (3.2 / (0.45 · 2.19)) ≥ 1.07` and `e^67 ≥ 1e10`. -/
private theorem esc_gap_num_aux : (1.07 : ℝ) ≤ Real.log (3.2 / (0.45 * 2.19)) ∧
    (1e10 : ℝ) ≤ Real.exp 67 := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 := Real.exp_one_lt_d9
    have h2 := Real.exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 0.07) (by norm_num)
    rw [show (1.07 : ℝ) = 1 + 0.07 by norm_num, Real.exp_add]
    have : Real.exp 1 * Real.exp 0.07 ≤ 2.7182818286 * (1 / (1 - 0.07)) :=
      mul_le_mul h1.le h2.le (Real.exp_pos _).le (by norm_num)
    refine this.trans ?_
    norm_num
  · have h1 := Real.exp_one_gt_d9
    have h2 : (2 : ℝ) ^ 67 ≤ Real.exp 1 ^ 67 := pow_le_pow_left₀ (by norm_num) (by linarith) 67
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2 ⊢
    linarith

/-- `q_β ≥ 0` for `β > 0`. -/
private theorem esc_gap_q_nonneg_aux (β : ℝ) (hβ : 0 < β) : 0 ≤ qβ β := by
  unfold qβ; positivity

/-- The escalation condition and the growth record of stage `n` give the next gap law instance:
`67 + (2.5 + 3.17 (n - 1)) log frakA n + 1.5 |log κ| ≤ log rho (n + 1)`, hence
`rho (n + 1) ≥ e^67 frakA n^(2.5 + 3.17 (n - 1))`, `rho (n + 1) ≥ 1e10` and
`frakA (n + 1) ≤ rho (n + 1)^1.4`. -/
theorem esc_gap (NStar : ℝ → ℝ) (κ : ℝ) (frakA rho N Λ β steer gammaHat : ℕ → ℝ)
    (n : ℕ) (hn : 1 ≤ n)
    (hA : 1 ≤ frakA n) (hM : MoveOut κ frakA rho N Λ β steer gammaHat n)
    (hE : Esc NStar κ frakA rho n (β (n + 1))) :
    67 + (2.5 + 3.17 * ((n : ℝ) - 1)) * Real.log (frakA n) + 1.5 * |Real.log κ| ≤
      Real.log (rho (n + 1)) ∧
    Real.exp 67 * frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) ≤ rho (n + 1) ∧
    (1e10 : ℝ) ≤ rho (n + 1) ∧
    frakA (n + 1) ≤ rho (n + 1) ^ (1.4 : ℝ) := by
  obtain ⟨hnum, he67⟩ := esc_gap_num_aux
  have hκ := hM.κ_pos
  have hAp := hM.frakA_pos
  have hN := hM.N_gt
  have hNpos : 0 < N (n + 1) := by linarith
  obtain ⟨hβ0, hβ1⟩ := hM.beta_range
  have hγ := hM.gammaHat_ge
  have hγpos : 0 < gammaHat (n + 1) := by linarith
  have hθ := hM.steer_le
  have hθpos := hM.steer_pos
  have hlogA : 0 ≤ Real.log (frakA n) := Real.log_nonneg hA
  have hq0 : 0 ≤ qβ (β (n + 1)) := esc_gap_q_nonneg_aux _ hβ0
  have hA3 : 0 < frakA n ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hAp _
  have hNβ : 0 < N (n + 1) ^ β (n + 1) := Real.rpow_pos_of_pos hNpos _
  have hLB : gammaHat (n + 1) * (steer (n + 1) * frakA n ^ (-(1 / 3 : ℝ)))⁻¹ *
      N (n + 1) ^ β (n + 1) /
      (2.19 * (frakA n / κ)) =
      (gammaHat (n + 1) * κ * N (n + 1) ^ β (n + 1) * frakA n ^ (1 / 3 : ℝ)) /
        (steer (n + 1) * 2.19 * frakA n) := by
    rw [Real.rpow_neg hAp.le]
    field_simp
  have hLBpos : 0 < (gammaHat (n + 1) * κ * N (n + 1) ^ β (n + 1) * frakA n ^ (1 / 3 : ℝ)) /
      (steer (n + 1) * 2.19 * frakA n) := by positivity
  have hρ : (gammaHat (n + 1) * κ * N (n + 1) ^ β (n + 1) * frakA n ^ (1 / 3 : ℝ)) /
      (steer (n + 1) * 2.19 * frakA n) ≤ rho (n + 1) := by rw [← hLB]; exact hM.rho_next
  have hρpos : 0 < rho (n + 1) := lt_of_lt_of_le hLBpos hρ
  have hlogLB : Real.log ((gammaHat (n + 1) * κ * N (n + 1) ^ β (n + 1) * frakA n ^ (1 / 3 : ℝ)) /
      (steer (n + 1) * 2.19 * frakA n)) =
      Real.log (gammaHat (n + 1)) + Real.log κ + β (n + 1) * Real.log (N (n + 1)) +
        (1 / 3 : ℝ) * Real.log (frakA n) -
        (Real.log (steer (n + 1)) + Real.log 2.19 + Real.log (frakA n)) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hA3.ne',
      Real.log_mul (by positivity) hNβ.ne', Real.log_mul hγpos.ne' hκ.ne', Real.log_rpow hNpos,
      Real.log_rpow hAp, Real.log_mul (by positivity) hAp.ne', Real.log_mul hθpos.ne' (by norm_num)]
  have h1 : Real.log ((gammaHat (n + 1) * κ * N (n + 1) ^ β (n + 1) * frakA n ^ (1 / 3 : ℝ)) /
      (steer (n + 1) * 2.19 * frakA n)) ≤ Real.log (rho (n + 1)) := Real.log_le_log hLBpos hρ
  have hc : 1.07 ≤ Real.log (gammaHat (n + 1)) - Real.log (steer (n + 1)) - Real.log 2.19 := by
    have e : Real.log (3.2 / (0.45 * 2.19)) = Real.log 3.2 - Real.log 0.45 - Real.log 2.19 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]; ring
    have hg : Real.log 3.2 ≤ Real.log (gammaHat (n + 1)) := Real.log_le_log (by norm_num) hγ
    have hs : Real.log (steer (n + 1)) ≤ Real.log 0.45 := Real.log_le_log hθpos hθ
    linarith
  have hκabs : -|Real.log κ| ≤ Real.log κ := neg_abs_le _
  have hβN : 0.634 * (qβ (β (n + 1)) * rho n ^ (1 / 2 : ℝ)) ≤ β (n + 1) * Real.log (N (n + 1)) := by
    rw [hM.logN]
    have := mul_le_mul_of_nonneg_left hM.Λ_ge hq0
    linarith
  have hEa := hE.a
  have hmain : 67 + (2.5 + 3.17 * ((n : ℝ) - 1)) * Real.log (frakA n) + 1.5 * |Real.log κ| ≤
      Real.log (rho (n + 1)) := by linarith [abs_nonneg (Real.log κ)]
  have hexp : (2.5 : ℝ) ≤ 2.5 + 3.17 * ((n : ℝ) - 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hgap : Real.exp 67 * frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) ≤ rho (n + 1) := by
    have h2 : 67 + (2.5 + 3.17 * ((n : ℝ) - 1)) * Real.log (frakA n) ≤ Real.log (rho (n + 1)) := by
      linarith [abs_nonneg (Real.log κ)]
    have h3 := Real.exp_le_exp.2 h2
    rw [Real.exp_add, Real.exp_log hρpos] at h3
    rw [Real.rpow_def_of_pos hAp, mul_comm (Real.log (frakA n))]
    exact h3
  refine ⟨hmain, hgap, ?_, ?_⟩
  · have h1' : (1 : ℝ) ≤ frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) := Real.one_le_rpow hA (by linarith)
    have := mul_le_mul he67 h1' (by norm_num) (Real.exp_pos _).le
    linarith
  · rw [hM.mult, show (1.4 : ℝ) = 0.4 + 1 by norm_num, Real.rpow_add hρpos, Real.rpow_one]
    refine mul_le_mul_of_nonneg_right ?_ hρpos.le
    have h3 : frakA n ≤ (Real.exp 67 * frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1))) ^ (0.4 : ℝ) := by
      have ha : frakA n = (frakA n ^ (2.5 : ℝ)) ^ (0.4 : ℝ) := by
        rw [← Real.rpow_mul hAp.le]; norm_num
      have hb : frakA n ^ (2.5 : ℝ) ≤ Real.exp 67 * frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) :=
        le_trans (Real.rpow_le_rpow_of_exponent_le hA hexp)
          (le_mul_of_one_le_left (Real.rpow_nonneg hAp.le _) (Real.one_le_exp (by norm_num)))
      calc frakA n = (frakA n ^ (2.5 : ℝ)) ^ (0.4 : ℝ) := ha
        _ ≤ (Real.exp 67 * frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1))) ^ (0.4 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hAp.le _) hb (by norm_num)
    exact h3.trans (Real.rpow_le_rpow (by positivity) hgap (by norm_num))

/-- `q_b ≥ 8 b^2` for `0 < b ≤ 1/80`. -/
theorem esc_available_q_aux (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1 / 80) : 8 * b ^ 2 ≤ qβ b := by
  unfold qβ m0
  have h8 : (10 : ℝ) ≤ 1 / (8 * b) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hfl : 10 ≤ Nat.floor (1 / (8 * b)) := Nat.le_floor (by exact_mod_cast h8)
  have hD : ((Nat.floor (1 / (8 * b)) - 10 : ℕ) : ℝ) + b ≤ 1 / (8 * b) := by
    rw [Nat.cast_sub hfl]
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / (8 * b))
    push_cast; linarith
  have hDpos : 0 < ((Nat.floor (1 / (8 * b)) - 10 : ℕ) : ℝ) + b := by positivity
  calc 8 * b ^ 2 = b / (1 / (8 * b)) := by field_simp
    _ ≤ b / (((Nat.floor (1 / (8 * b)) - 10 : ℕ) : ℝ) + b) :=
      div_le_div_of_nonneg_left hb.le hDpos hD

/-- The exponential beats the polynomial `800 ((0.0653 w + 6)(1.4 (2.06 w)) + 224)` for `w ≥ 76.6`.
-/
private theorem esc_available_exp_aux (w : ℝ) (hw : 76.6 ≤ w) :
    800 * ((0.0653 * w + 6) * (1.4 * (2.06 * w)) + 224) ≤ Real.exp w := by
  have hw0 : 0 ≤ w := by linarith
  have h5 := Real.pow_div_factorial_le_exp w hw0 5
  have hfac : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hfac] at h5
  have h3 : (76.6 : ℝ) ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (by norm_num) hw 3
  have h32 := mul_le_mul_of_nonneg_left h3 (sq_nonneg w)
  have h21 := mul_le_mul_of_nonneg_left hw hw0
  have hpoly : 800 * ((0.0653 * w + 6) * (1.4 * (2.06 * w)) + 224) ≤ w ^ 5 / 120 := by linarith
  exact hpoly.trans h5

/-- Keeping `β` is always affordable: under the gap instance and a nondecreasing ratio, `Esc` at
stage `n` for `β (n + 1)` gives `Esc` at stage `n + 1` for the same `β`. -/
theorem esc_available (NStar : ℝ → ℝ) (κ : ℝ) (frakA rho N Λ β steer gammaHat : ℕ → ℝ) (n : ℕ)
    (hn : 1 ≤ n) (hκ : |Real.log κ| ≤ 30) (hA : 67 * (n : ℝ) - 32.5 ≤ Real.log (frakA n))
    (hβ : (2 : ℝ) ^ (-((n : ℝ) - 1)) / 80 ≤ β (n + 1) ∧ β (n + 1) ≤ 1 / 80)
    (hM : MoveOut κ frakA rho N Λ β steer gammaHat n) (hE : Esc NStar κ frakA rho n (β (n + 1)))
    (hgap : 67 + (2.5 + 3.17 * ((n : ℝ) - 1)) * Real.log (frakA n) + 1.5 * |Real.log κ| ≤
      Real.log (rho (n + 1))) (hρmono : rho n ≤ rho (n + 1)) :
    Esc NStar κ frakA rho (n + 1) (β (n + 1)) := by
  obtain ⟨hβlo, hβhi⟩ := hβ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hκpos := hM.κ_pos
  have hAp := hM.frakA_pos
  have hNpos : 0 < N (n + 1) := by linarith [hM.N_gt]
  obtain ⟨hβ0, -⟩ := hM.beta_range
  have hγpos : 0 < gammaHat (n + 1) := by linarith [hM.gammaHat_ge]
  have hθpos := hM.steer_pos
  have hρpos : 0 < rho (n + 1) := by
    have hLB : 0 < gammaHat (n + 1) * (steer (n + 1) * frakA n ^ (-(1 / 3 : ℝ)))⁻¹ *
        N (n + 1) ^ β (n + 1) /
        (2.19 * (frakA n / κ)) := by positivity
    exact lt_of_lt_of_le hLB hM.rho_next
  have hlnA0 : 0 ≤ Real.log (frakA n) := by linarith only [hA, hn1]
  have hE25 : (2.5 : ℝ) ≤ 2.5 + 3.17 * ((n : ℝ) - 1) := by linarith only [hn1]
  have hx67 : 67 + 2.5 * Real.log (frakA n) ≤ Real.log (rho (n + 1)) := by
    have := mul_le_mul_of_nonneg_right hE25 hlnA0
    linarith only [this, hgap, abs_nonneg (Real.log κ)]
  have hxn : 167.5 * (n : ℝ) - 14.25 ≤ Real.log (rho (n + 1)) := by linarith only [hx67, hA]
  have hlnA1 : Real.log (frakA (n + 1)) = Real.log (frakA n) + Real.log (rho (n + 1)) := by
    rw [hM.mult, Real.log_mul hAp.ne' hρpos.ne']
  have hw : 76.6 * (n : ℝ) ≤ Real.log (rho (n + 1)) / 2 - 2 * ((n : ℝ) - 1) := by
    linarith only [hxn, hn1]
  have hw1 : (76.6 : ℝ) ≤ Real.log (rho (n + 1)) / 2 - 2 * ((n : ℝ) - 1) := by
    nlinarith only [hw, hn1]
  have hexp := esc_available_exp_aux _ hw1
  have hLHS : (5 * ((n + 1 : ℕ) : ℝ) + 1) * Real.log (frakA (n + 1)) + 4 * |Real.log κ| + 104 ≤
      (0.0653 * (Real.log (rho (n + 1)) / 2 - 2 * ((n : ℝ) - 1)) + 6) *
        (1.4 * (2.06 * (Real.log (rho (n + 1)) / 2 - 2 * ((n : ℝ) - 1)))) + 224 := by
    have hx0 : 0 ≤ Real.log (rho (n + 1)) := by linarith
    have h1 : Real.log (frakA (n + 1)) ≤ 1.4 * Real.log (rho (n + 1)) := by rw [hlnA1]; linarith
    have h2 : (5 * ((n + 1 : ℕ) : ℝ) + 1) ≤
        0.0653 * (Real.log (rho (n + 1)) / 2 - 2 * ((n : ℝ) - 1)) + 6 := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hw, hn1]
    have h3 : 1.4 * Real.log (rho (n + 1)) ≤
        1.4 * (2.06 * (Real.log (rho (n + 1)) / 2 - 2 * ((n : ℝ) - 1))) := by
      linarith
    have h5n : 0 ≤ (5 * ((n + 1 : ℕ) : ℝ) + 1) := by positivity
    calc (5 * ((n + 1 : ℕ) : ℝ) + 1) * Real.log (frakA (n + 1)) + 4 * |Real.log κ| + 104
        ≤ (5 * ((n + 1 : ℕ) : ℝ) + 1) * (1.4 * Real.log (rho (n + 1))) + 4 * 30 + 104 := by
          have := mul_le_mul_of_nonneg_left h1 h5n
          linarith
      _ ≤ (0.0653 * (Real.log (rho (n + 1)) / 2 - 2 * ((n : ℝ) - 1)) + 6) *
            (1.4 * (2.06 * (Real.log (rho (n + 1)) / 2 - 2 * ((n : ℝ) - 1)))) + 224 := by
          have := mul_le_mul h2 h3 (by positivity) (by positivity)
          linarith
  have hq := esc_available_q_aux (β (n + 1)) hβ0 hβhi
  have ht0 : 0 < (2 : ℝ) ^ (-((n : ℝ) - 1)) := Real.rpow_pos_of_pos (by norm_num) _
  have ht : Real.exp (-((n : ℝ) - 1)) ≤ (2 : ℝ) ^ (-((n : ℝ) - 1)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hl2 := Real.log_two_lt_d9
    nlinarith
  have hβsq : (Real.exp (-((n : ℝ) - 1))) ^ 2 / 800 ≤ qβ (β (n + 1)) := by
    have h1 : (Real.exp (-((n : ℝ) - 1))) ^ 2 ≤ ((2 : ℝ) ^ (-((n : ℝ) - 1))) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le ht 2
    have h2 : ((2 : ℝ) ^ (-((n : ℝ) - 1))) ^ 2 / 800 ≤ 8 * β (n + 1) ^ 2 := by
      have h80 : (2 : ℝ) ^ (-((n : ℝ) - 1)) ≤ 80 * β (n + 1) := by linarith only [hβlo]
      have := pow_le_pow_left₀ ht0.le h80 2
      rw [div_le_iff₀ (by norm_num)]; linarith only [this]
    linarith only [div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 800), h2, hq]
  have hsqrt : rho (n + 1) ^ (1 / 2 : ℝ) = Real.exp (Real.log (rho (n + 1)) / 2) := by
    rw [Real.rpow_def_of_pos hρpos]; ring_nf
  have hew : Real.exp (Real.log (rho (n + 1)) / 2 - 2 * ((n : ℝ) - 1)) =
      (Real.exp (-((n : ℝ) - 1))) ^ 2 * Real.exp (Real.log (rho (n + 1)) / 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  have hRHS : Real.exp (Real.log (rho (n + 1)) / 2 - 2 * ((n : ℝ) - 1)) / 800 ≤
      qβ (β (n + 1)) * rho (n + 1) ^ (1 / 2 : ℝ) := by
    rw [hsqrt, hew]
    have he0 : 0 ≤ Real.exp (Real.log (rho (n + 1)) / 2) := (Real.exp_pos _).le
    calc (Real.exp (-((n : ℝ) - 1))) ^ 2 * Real.exp (Real.log (rho (n + 1)) / 2) / 800
        = (Real.exp (-((n : ℝ) - 1))) ^ 2 / 800 * Real.exp (Real.log (rho (n + 1)) / 2) := by ring
      _ ≤ qβ (β (n + 1)) * Real.exp (Real.log (rho (n + 1)) / 2) :=
        mul_le_mul_of_nonneg_right hβsq he0
  refine ⟨?_, ?_⟩
  · have := hLHS.trans ((div_le_div_of_nonneg_right hexp (by norm_num : (0 : ℝ) ≤ 800)).trans' ?_)
    · exact this.trans hRHS
    · rw [mul_div_cancel_left₀ _ (by norm_num : (800 : ℝ) ≠ 0)]
  · have hb := hE.b
    refine hb.trans ?_
    have h507 : 0 ≤ 5.07 * β (n + 1) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ h507
    rcases le_or_gt 0 (rho n) with hρn | hρn
    · exact Real.rpow_le_rpow hρn hρmono (by norm_num)
    · rw [Real.rpow_def_of_neg hρn, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring,
          Real.cos_pi_div_two,
        mul_zero]
      exact Real.rpow_nonneg hρpos.le _

/-- The halving rule: `β 1 = β 2 = 1/80`, and from then on `β` is halved exactly when `Esc` holds
for the halved value. -/
@[expose] def HalvingRule (NStar : ℝ → ℝ) (κ : ℝ) (frakA rho β : ℕ → ℝ) : Prop :=
  β 1 = 1 / 80 ∧ β 2 = 1 / 80 ∧
  ∀ n, 1 ≤ n → (Esc NStar κ frakA rho (n + 1) (β (n + 1) / 2) → β (n + 2) = β (n + 1) / 2) ∧
    (¬ Esc NStar κ frakA rho (n + 1) (β (n + 1) / 2) → β (n + 2) = β (n + 1))

/-- Eventually `c log r ^ a ≤ r^(1/2)`. -/
private theorem beta_tendsto_zero_evt_aux (a c : ℝ) (hc : 0 < c) :
    ∀ᶠ r : ℝ in Filter.atTop, c * Real.log r ^ a ≤ r ^ (1 / 2 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop a (by norm_num : (0 : ℝ) < 1 / 2)).def
      (show (0 : ℝ) < c⁻¹ by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with r hr hr1
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hr
  calc c * Real.log r ^ a ≤ c * (c⁻¹ * r ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hr hc.le
    _ = r ^ (1 / 2 : ℝ) := by field_simp

/-- Under the gap law `frakA n ≥ n + 1`, `frakA n ≤ rho (n + 1)`,
`log frakA n ≤ 0.4 log rho (n + 1)` and `log rho (n + 1) ≥ 34.87 (n - 1)`. -/
theorem beta_tendsto_zero_growth_aux (frakA rho : ℕ → ℝ) (hgl : GapLaw frakA rho) :
    (∀ n : ℕ, (n : ℝ) + 1 ≤ frakA n) ∧
    ∀ n : ℕ, 1 ≤ n → 0 < rho (n + 1) ∧ frakA n ≤ rho (n + 1) ∧
      Real.log (frakA n) ≤ 0.4 * Real.log (rho (n + 1)) ∧
      34.87 * ((n : ℝ) - 1) ≤ Real.log (rho (n + 1)) := by
  obtain ⟨hfloor, hgrow, -, -, -, -⟩ := steer_small_facts_aux frakA rho hgl
  have hA := hgl.frakA_pos
  have hlin : ∀ n : ℕ, (n : ℝ) + 1 ≤ frakA n := by
    intro n
    induction n with
    | zero => have := hfloor 0; push_cast; linarith
    | succ k ih =>
      have := hgrow (k + 1) (by omega)
      rw [Nat.add_sub_cancel] at this
      push_cast; nlinarith
  refine ⟨hlin, fun n hn ↦ ?_⟩
  have hAn := hA n
  have hA1 : (1 : ℝ) ≤ frakA n := le_trans (by norm_num) (hfloor n)
  have hgap := hgl.gap n hn
  have hE : 0 < Real.exp 67 * frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) := by positivity
  have hρ : 0 < rho (n + 1) := lt_of_lt_of_le hE hgap
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp1 : (1 : ℝ) ≤ 2.5 + 3.17 * ((n : ℝ) - 1) := by linarith
  have h1 : frakA n ≤ rho (n + 1) := by
    calc frakA n = frakA n ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) := Real.rpow_le_rpow_of_exponent_le hA1 hexp1
      _ ≤ Real.exp 67 * frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hAn.le _) (Real.one_le_exp (by norm_num))
      _ ≤ rho (n + 1) := hgap
  have hlog : 67 + (2.5 + 3.17 * ((n : ℝ) - 1)) * Real.log (frakA n) ≤ Real.log (rho (n + 1)) := by
    have := Real.log_le_log hE hgap
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hAn _).ne', Real.log_exp,
      Real.log_rpow hAn] at this
  have hlogA : 0 ≤ Real.log (frakA n) := Real.log_nonneg hA1
  have h11 : (11 : ℝ) ≤ Real.log (frakA n) := by
    rw [Real.le_log_iff_exp_le hAn]
    have he := Real.exp_one_lt_d9
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 11
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith [hfloor n]
  refine ⟨hρ, h1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right (show (2.5 : ℝ) ≤
        2.5 + 3.17 * ((n : ℝ) - 1) by linarith) hlogA
    linarith
  · have := mul_le_mul_of_nonneg_left h11 (by positivity : (0 : ℝ) ≤ 3.17 * ((n : ℝ) - 1))
    nlinarith

/-- For every `b > 0` and every `m` there is a stage `n ≥ m` at which `Esc` holds for `b / 2`. -/
theorem beta_tendsto_zero_esc_aux (NStar : ℝ → ℝ) (κ : ℝ) (frakA rho : ℕ → ℝ)
    (hgl : GapLaw frakA rho)
    (b : ℝ) (hb : 0 < b) (m : ℕ) : ∃ n, m ≤ n ∧ Esc NStar κ frakA rho (n + 1) (b / 2) := by
  obtain ⟨hlin, hgr⟩ := beta_tendsto_zero_growth_aux frakA rho hgl
  have hA := hgl.frakA_pos
  have hq : 0 < qβ (b / 2) := by unfold qβ; positivity
  have F1 := beta_tendsto_zero_evt_aux 2 (3 * 0.201 / qβ (b / 2)) (by positivity)
  have F2 := beta_tendsto_zero_evt_aux 1 (3 * 15.4 / qβ (b / 2)) (by positivity)
  have F3 := beta_tendsto_zero_evt_aux 0 (3 * (4 * |Real.log κ| + 104) / qβ (b / 2)) (by positivity)
  have F4 := beta_tendsto_zero_evt_aux 0 (max 0 (Real.log (NStar (b / 2))) / (5.07 * (b / 2)) + 1)
    (by positivity)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 (F1.and (F2.and (F3.and F4)))
  obtain ⟨n, hnm, hn1, hnR⟩ : ∃ n : ℕ, m ≤ n ∧ 1 ≤ n ∧ R ≤ (n : ℝ) := by
    refine ⟨max (max m 1) (Nat.ceil R), ?_, ?_, ?_⟩
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact (Nat.le_ceil R).trans (by exact_mod_cast le_max_right _ _)
  obtain ⟨hρ, hAρ, hlA, hnlog⟩ := hgr n hn1
  have hr : R ≤ rho (n + 1) := by linarith [hlin n]
  obtain ⟨f1, f2, f3, f4⟩ := hR _ hr
  refine ⟨n, hnm, ?_, ?_⟩
  · have hL0 : 0 ≤ Real.log (rho (n + 1)) := by
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have hlogA1 : Real.log (frakA (n + 1)) = Real.log (frakA n) + Real.log (rho (n + 1)) := by
      rw [hgl.mult (n + 1) (by omega), Nat.add_sub_cancel, Real.log_mul (hA n).ne' hρ.ne']
    have h14 : Real.log (frakA (n + 1)) ≤ 1.4 * Real.log (rho (n + 1)) := by rw [hlogA1]; linarith
    have h5n : (5 * ((n + 1 : ℕ) : ℝ) + 1) ≤ 0.1434 * Real.log (rho (n + 1)) + 11 := by
      push_cast; linarith
    have hlogA10 : 0 ≤ Real.log (frakA (n + 1)) :=
      Real.log_nonneg (by have := hlin (n + 1); push_cast at this; linarith)
    rw [Real.rpow_two] at f1
    rw [Real.rpow_one] at f2
    rw [Real.rpow_zero, mul_one] at f3
    have hsum : 0.201 * Real.log (rho (n + 1)) ^ 2 + 15.4 * Real.log (rho (n + 1)) +
        (4 * |Real.log κ| + 104) ≤ qβ (b / 2) * rho (n + 1) ^ (1 / 2 : ℝ) := by
      have g1 := mul_le_mul_of_nonneg_left f1 (by positivity : (0 : ℝ) ≤ qβ (b / 2) / 3)
      have g2 := mul_le_mul_of_nonneg_left f2 (by positivity : (0 : ℝ) ≤ qβ (b / 2) / 3)
      have g3 := mul_le_mul_of_nonneg_left f3 (by positivity : (0 : ℝ) ≤ qβ (b / 2) / 3)
      have e1 : qβ (b / 2) / 3 * (3 * 0.201 / qβ (b / 2) * Real.log (rho (n + 1)) ^ 2) =
          0.201 * Real.log (rho (n + 1)) ^ 2 := by field_simp
      have e2 : qβ (b / 2) / 3 * (3 * 15.4 / qβ (b / 2) * Real.log (rho (n + 1))) =
          15.4 * Real.log (rho (n + 1)) := by field_simp
      have e3 : qβ (b / 2) / 3 * (3 * (4 * |Real.log κ| + 104) / qβ (b / 2)) =
          4 * |Real.log κ| + 104 := by
        grind
      rw [e1] at g1; rw [e2] at g2; rw [e3] at g3
      linarith
    calc (5 * ((n + 1 : ℕ) : ℝ) + 1) * Real.log (frakA (n + 1)) + 4 * |Real.log κ| + 104
        ≤ (0.1434 * Real.log (rho (n + 1)) + 11) * (1.4 * Real.log (rho (n + 1))) +
          (4 * |Real.log κ| + 104) := by
          have := mul_le_mul h5n h14 hlogA10 (by positivity)
          linarith
      _ ≤ 0.201 * Real.log (rho (n + 1)) ^ 2 + 15.4 * Real.log (rho (n + 1)) +
          (4 * |Real.log κ| + 104) := by
          nlinarith [hL0]
      _ ≤ qβ (b / 2) * rho (n + 1) ^ (1 / 2 : ℝ) := hsum
  · rw [Real.rpow_zero, mul_one] at f4
    have h1 : max 0 (Real.log (NStar (b / 2))) / (5.07 * (b / 2)) ≤ rho (n + 1) ^ (1 / 2 : ℝ) := by
      linarith
    rw [div_le_iff₀ (by positivity)] at h1
    calc Real.log (NStar (b / 2)) ≤ max 0 (Real.log (NStar (b / 2))) := le_max_right _ _
      _ ≤ rho (n + 1) ^ (1 / 2 : ℝ) * (5.07 * (b / 2)) := h1
      _ = 5.07 * (b / 2) * rho (n + 1) ^ (1 / 2 : ℝ) := by ring

/-- Under the gap law and the halving rule, `β → 0` and `m0 β → ∞`. -/
theorem beta_tendsto_zero (NStar : ℝ → ℝ) (κ : ℝ) (frakA rho β : ℕ → ℝ)
    (hgl : GapLaw frakA rho) (hH : HalvingRule NStar κ frakA rho β) :
    Tendsto β atTop (𝓝 0) ∧ Tendsto (fun n ↦ (m0 (β n) : ℝ)) atTop atTop := by
  obtain ⟨hβ1, hβ2, hrule⟩ := hH
  have hdich : ∀ n, 1 ≤ n → β (n + 2) = β (n + 1) / 2 ∨ β (n + 2) = β (n + 1) := by
    intro n hn
    by_cases hE : Esc NStar κ frakA rho (n + 1) (β (n + 1) / 2)
    · exact Or.inl ((hrule n hn).1 hE)
    · exact Or.inr ((hrule n hn).2 hE)
  have hpos : ∀ k, 1 ≤ k → 0 < β (k + 1) ∧ β (k + 1) ≤ 1 / 80 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [hβ2]; norm_num
    | succ j hj ih =>
      rcases hdich j hj with h | h
      · rw [show j + 1 + 1 = j + 2 by ring, h]; constructor <;> linarith [ih.1, ih.2]
      · rw [show j + 1 + 1 = j + 2 by ring, h]; exact ih
  have hpos' : ∀ k, 0 < β (k + 1) ∧ β (k + 1) ≤ 1 / 80 := by
    intro k
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · subst h0; rw [hβ1]; norm_num
    · exact hpos k hk
  have hstep : ∀ k, 1 ≤ k → β (k + 2) ≤ β (k + 1) := by
    intro k hk
    rcases hdich k hk with h | h
    · rw [h]; linarith [(hpos k hk).1]
    · rw [h]
  have hanti : ∀ k, 1 ≤ k → ∀ m', k ≤ m' → β (m' + 1) ≤ β (k + 1) := by
    intro k hk m' hm'
    induction m', hm' using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (hstep j (le_trans hk hj)).trans ih
  have hinf : ∀ m, 1 ≤ m → ∃ n, m ≤ n ∧ β (n + 2) = β (n + 1) / 2 := by
    intro m hm
    by_contra hno
    push Not at hno
    have hconst : ∀ n, m ≤ n → β (n + 1) = β (m + 1) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ j hj ih =>
        rcases hdich j (le_trans hm hj) with h | h
        · exact absurd h (hno j hj)
        · rw [show j + 1 + 1 = j + 2 by ring, h, ih]
    obtain ⟨n, hmn, hEsc⟩ := beta_tendsto_zero_esc_aux NStar κ frakA rho hgl (β (m + 1))
        (hpos m hm).1 m
    have hb : β (n + 1) = β (m + 1) := hconst n hmn
    rw [← hb] at hEsc
    have := (hrule n (le_trans hm hmn)).1 hEsc
    exact hno n hmn this
  have hK : ∀ K : ℕ, ∃ n₀, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → β (n + 1) ≤ (1 / 80) / 2 ^ K := by
    intro K
    induction K with
    | zero => exact ⟨1, le_rfl, fun n hn ↦ by simpa using (hpos n hn).2⟩
    | succ K ih =>
      obtain ⟨n₀, hn₀, hbd⟩ := ih
      obtain ⟨n, hn, hhalf⟩ := hinf n₀ hn₀
      refine ⟨n + 1, by omega, fun n' hn' ↦ ?_⟩
      have h1 : β (n' + 1) ≤ β (n + 2) := hanti (n + 1) (by omega) n' hn'
      have h2 : β (n + 2) ≤ (1 / 80) / 2 ^ K / 2 := by rw [hhalf]; linarith [hbd n hn]
      rw [pow_succ, ← div_div]
      exact h1.trans h2
  have hT : Tendsto β atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hKε⟩ : ∃ K : ℕ, (1 / 80) / 2 ^ K < ε := by
      obtain ⟨K, hK'⟩ := exists_nat_gt (1 / (80 * ε))
      refine ⟨K, ?_⟩
      have h2K : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast (Nat.lt_two_pow_self).le
      rw [div_lt_iff₀ (by positivity)]
      have : 1 / (80 * ε) < 2 ^ K := lt_of_lt_of_le hK' h2K
      rw [div_lt_iff₀ (by positivity)] at this
      nlinarith
    obtain ⟨n₀, hn₀, hbd⟩ := hK K
    refine ⟨n₀ + 1, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := hbd k (by omega)
    have h2 := (hpos' k).1
    rw [Real.dist_eq, sub_zero, abs_of_pos h2]
    linarith
  refine ⟨hT, ?_⟩
  rw [Filter.tendsto_atTop]
  intro M
  have hε : (0 : ℝ) < 1 / (8 * ((Nat.ceil M : ℝ) + 12)) := by positivity
  have hev := (Metric.tendsto_atTop.1 hT) _ hε
  obtain ⟨n₁, hn₁⟩ := hev
  rw [Filter.eventually_atTop]
  refine ⟨n₁ + 1, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hβk := (hpos' k).1
  have hd := hn₁ (k + 1) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_pos hβk] at hd
  have h8 : ((Nat.ceil M : ℝ) + 12) ≤ 1 / (8 * β (k + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hd
    linarith
  have hfl : Nat.ceil M + 12 ≤ Nat.floor (1 / (8 * β (k + 1))) :=
    Nat.le_floor (by exact_mod_cast h8)
  unfold m0
  have : Nat.ceil M + 2 ≤ Nat.floor (1 / (8 * β (k + 1))) - 10 := by omega
  calc M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    _ ≤ ((Nat.floor (1 / (8 * β (k + 1))) - 10 : ℕ) : ℝ) := by exact_mod_cast (by omega)

end Escalation
end SolutionConstruction
end BoussinesqBlowup
