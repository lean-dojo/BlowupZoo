/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Core.Elab
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Core.Init
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The schedule of the staircase

The steering constant `steerR`, the tilt `psi0R` and the slow rate `varpiR` of each manoeuvre,
computed from the scaled flat values `frakA` and the stage ratios `rho` (equation (9.3) of the
book), and the gap law `GapLaw` that those sequences obey (equation (9.2)).

Under the gap law the steering constants are small and decreasing (`steer_small`), the slow rates
separate (`varpi_ratio`), the stage times sum (`Lm_le`) and the stages from the second on take at
most `0.06` in total (`tail_time_le`), which bounds the blowup time in chapter 09.
-/

public section

noncomputable section
open Real Set Filter Topology Finset

namespace BoussinesqBlowup
namespace Tower
namespace Schedule

/-- The steering constant of layer `m`: `0.45 / sqrt 2` for `m ≤ 2` and `55.2 frakA (m - 1)^(1/3)
rho (m - 1)^(-1/2)` after that. -/
@[expose] def steerR (frakA rho : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m ≤
    2 then 0.45 / Real.sqrt 2 else 55.2 * frakA (m - 1) ^ (1 / 3 : ℝ) * rho (m - 1) ^ (-(1 / 2 : ℝ))

/-- The tilt `psi0 m = steer m · frakA (m - 1)^(-1/3)` of the manoeuvre that builds layer `m`. -/
@[expose]
def psi0R (frakA : ℕ → ℝ) (steer : ℕ → ℝ) (m : ℕ) : ℝ := steer m * frakA (m - 1) ^ (-(1 / 3 : ℝ))

/-- The slow rate `varpi n = steer (n + 1) · frakA n^(1/6)` of the manoeuvre of stage `n`. -/
@[expose]
def varpiR (frakA : ℕ → ℝ) (steer : ℕ → ℝ) (n : ℕ) : ℝ := steer (n + 1) * frakA n ^ (1 / 6 : ℝ)

/-- The gap law of the staircase: positive sizes from `frakA 0 ≥ 1e5`, the recursion `frakA n =
frakA (n - 1) rho n`, ratios at least `1e10`, a first ratio at least `2.8e23` at the base
normalisation, and `rho (n + 1) ≥ e^67 frakA n^(2.5 + 3.17 (n - 1))` for `n ≥ 1`. -/
structure GapLaw (frakA rho : ℕ → ℝ) : Prop where
  /-- The scaled flat values are positive. -/
  frakA_pos : ∀ n, 0 < frakA n
  /-- The base value is at least `1e5`. -/
  frakA0 : (1e5 : ℝ) ≤ frakA 0
  /-- Each scaled flat value is the previous one times the stage ratio. -/
  mult : ∀ n, 1 ≤ n → frakA n = frakA (n - 1) * rho n
  /-- Every stage ratio is at least `1e10`. -/
  rho_floor : ∀ n, 1 ≤ n → (1e10 : ℝ) ≤ rho n
  /-- The first stage ratio is at least `2.8e23 (frakA 0 / 1e5)^2`. -/
  rho1 : (2.8e23 : ℝ) * (frakA 0 / 1e5) ^ 2 ≤ rho 1
  /-- The gap itself, `rho (n + 1) ≥ e^67 frakA n^(2.5 + 3.17 (n - 1))` for `n ≥ 1`. -/
  gap : ∀ n, 1 ≤ n → Real.exp 67 * frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) ≤ rho (n + 1)

/-- With `a0 ≥ 1e5`, a first ratio `rho1 ≥ 2.8e23 (a0 / 1e5)^2` and a clock `c0 ∈ [0, 2.76]`, the
sweep separation of the base stage, `c0 a0^(1/3) rho1^(-1/6) / (0.45 / sqrt 2)`, is at most `0.05`.
-/
theorem eps2_le (a0 rho1 c0 : ℝ) (ha0 : (1e5 : ℝ) ≤ a0) (hc0 : 0 ≤ c0) (hc : c0 ≤ 2.76)
    (hrho : (2.8e23 : ℝ) * (a0 / 1e5) ^ 2 ≤ rho1) :
    c0 * a0 ^ (1 / 3 : ℝ) * rho1 ^ (-(1 / 6 : ℝ)) / (0.45 / Real.sqrt 2) ≤ 0.05 := by
  have hs2 : Real.sqrt 2 ≤ 1.41422 := by cas
  have hs2pos : 0 < Real.sqrt 2 := by positivity
  have hupos : 0 < a0 / 1e5 := by positivity
  have hR : 0 < (2.8e23 : ℝ) * (a0 / 1e5) ^ 2 := by positivity
  have hrho1 : 0 < rho1 := lt_of_lt_of_le hR hrho
  have h1 : (1e5 : ℝ) ^ (1 / 3 : ℝ) ≤ 46.416 := by cega
  have h2 : (8088 : ℝ) ≤ (2.8e23 : ℝ) ^ (1 / 6 : ℝ) := by cega
  have h3 : rho1 ^ (-(1 / 6 : ℝ)) ≤ ((2.8e23 : ℝ) * (a0 / 1e5) ^ 2) ^ (-(1 / 6 : ℝ)) := by
    rw [Real.rpow_neg hrho1.le, Real.rpow_neg hR.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hR _) (Real.rpow_le_rpow hR.le hrho (by norm_num))
  have h4 : ((2.8e23 : ℝ) * (a0 / 1e5) ^ 2) ^ (-(1 / 6 : ℝ)) =
      (2.8e23 : ℝ) ^ (-(1 / 6 : ℝ)) * (a0 / 1e5) ^ (-(1 / 3 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hupos.le]; norm_num
  have h5 : a0 ^ (1 / 3 : ℝ) = (1e5 : ℝ) ^ (1 / 3 : ℝ) * (a0 / 1e5) ^ (1 / 3 : ℝ) := by cas
  have h6 : (a0 / 1e5) ^ (1 / 3 : ℝ) * (a0 / 1e5) ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [Real.rpow_neg hupos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hupos _).ne']
  have h7 : (2.8e23 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 / 8088 := by cega
  have hθ : (0 : ℝ) < 0.45 / Real.sqrt 2 := by positivity
  rw [div_le_iff₀ hθ]
  have p1 : (1e5 : ℝ) ^ (1 / 3 : ℝ) * (2.8e23 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 46.416 * (1 / 8088) :=
    mul_le_mul h1 h7 (Real.rpow_nonneg (by norm_num) _) (by norm_num)
  have p2 : c0 * ((1e5 : ℝ) ^ (1 / 3 : ℝ) * (2.8e23 : ℝ) ^ (-(1 / 6 : ℝ))) ≤
      2.76 * (46.416 * (1 / 8088)) :=
    mul_le_mul hc p1 (by positivity) (by norm_num)
  have p3 : (2.76 : ℝ) * (46.416 * (1 / 8088)) ≤ 0.05 * (0.45 / Real.sqrt 2) := by cega
  calc c0 * a0 ^ (1 / 3 : ℝ) * rho1 ^ (-(1 / 6 : ℝ))
      ≤ c0 * a0 ^ (1 / 3 : ℝ) * ((2.8e23 : ℝ) * (a0 / 1e5) ^ 2) ^ (-(1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = c0 * ((1e5 : ℝ) ^ (1 / 3 : ℝ) * (2.8e23 : ℝ) ^ (-(1 / 6 : ℝ))) *
          ((a0 / 1e5) ^ (1 / 3 : ℝ) * (a0 / 1e5) ^ (-(1 / 3 : ℝ))) := by rw [h4, h5]; ring
    _ = c0 * ((1e5 : ℝ) ^ (1 / 3 : ℝ) * (2.8e23 : ℝ) ^ (-(1 / 6 : ℝ))) := by rw [h6, mul_one]
    _ ≤ 0.05 * (0.45 / Real.sqrt 2) := p2.trans p3

/-- The basic consequences of the gap law used by the steering estimates: every `frakA n ≥ 1e5`,
consecutive sizes grow by at least `1e10`, the closed form and the decay bound of `steerR (k + 1)`
for `k ≥ 2`, the bound `steerR (k + 1) ≤ 1e-3` and nonnegativity. -/
theorem steer_small_facts_aux (frakA rho : ℕ → ℝ) (h : GapLaw frakA rho) :
    (∀ n, (1e5 : ℝ) ≤ frakA n) ∧
    (∀ n, 1 ≤ n → (1e10 : ℝ) * frakA (n - 1) ≤ frakA n) ∧
    (∀ k, 2 ≤ k → steerR frakA rho (k + 1) =
      55.2 * frakA (k - 1) ^ (1 / 3 : ℝ) * rho k ^ (-(1 / 6 : ℝ))) ∧
    (∀ k, 2 ≤ k → steerR frakA rho (k + 1) ≤
      55.2 * Real.exp (-(67 / 6)) * frakA (k - 1) ^ (-(1 / 12 : ℝ))) ∧
    (∀ k, 2 ≤ k → steerR frakA rho (k + 1) ≤ 1e-3) ∧
    (∀ k, 0 ≤ steerR frakA rho k) := by
  have hA := h.frakA_pos
  have hρ : ∀ n, 1 ≤ n → (1e10 : ℝ) ≤ rho n := h.rho_floor
  have hρpos : ∀ n, 1 ≤ n → 0 < rho n := fun n hn ↦ lt_of_lt_of_le (by norm_num) (hρ n hn)
  have hgrow : ∀ n, 1 ≤ n → (1e10 : ℝ) * frakA (n - 1) ≤ frakA n := by
    intro n hn
    rw [h.mult n hn, mul_comm (frakA (n - 1))]
    exact mul_le_mul_of_nonneg_right (hρ n hn) (hA _).le
  have hfloor : ∀ n, (1e5 : ℝ) ≤ frakA n := by
    intro n
    induction n with
    | zero => exact h.frakA0
    | succ k ih =>
      have := hgrow (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at this
      nlinarith [hA k]
  have hform : ∀ k, 2 ≤ k → steerR frakA rho (k + 1) =
      55.2 * frakA (k - 1) ^ (1 / 3 : ℝ) * rho k ^ (-(1 / 6 : ℝ)) := by
    intro k hk
    unfold steerR
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, h.mult k (by omega),
      Real.mul_rpow (hA _).le (hρpos k (by omega)).le]
    rw [show -(1 / 6 : ℝ) = 1 / 3 + -(1 / 2) by norm_num, Real.rpow_add (hρpos k (by omega))]
    ring
  have hbound : ∀ k, 2 ≤ k → steerR frakA rho (k + 1) ≤
      55.2 * Real.exp (-(67 / 6)) * frakA (k - 1) ^ (-(1 / 12 : ℝ)) := by
    intro k hk
    rw [hform k hk]
    have hAk := hA (k - 1)
    have hA1 : (1 : ℝ) ≤ frakA (k - 1) := le_trans (by norm_num) (hfloor _)
    have hgap := h.gap (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hgap
    have hexp : (2.5 : ℝ) ≤ 2.5 + 3.17 * (((k - 1 : ℕ) : ℝ) - 1) := by
      have : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
      nlinarith
    have hρk : Real.exp 67 * frakA (k - 1) ^ (2.5 : ℝ) ≤ rho k :=
      le_trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hA1 hexp) (Real.exp_pos _).le)
        hgap
    have hL : 0 < Real.exp 67 * frakA (k - 1) ^ (2.5 : ℝ) := by positivity
    have h1 : rho k ^ (-(1 / 6 : ℝ)) ≤ (Real.exp 67 * frakA (k - 1) ^ (2.5 : ℝ)) ^
        (-(1 / 6 : ℝ)) := by
      rw [Real.rpow_neg (hρpos k (by omega)).le, Real.rpow_neg hL.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hL _) (Real.rpow_le_rpow hL.le hρk (by norm_num))
    have h2 : (Real.exp 67 * frakA (k - 1) ^ (2.5 : ℝ)) ^ (-(1 / 6 : ℝ)) =
        Real.exp (-(67 / 6)) * frakA (k - 1) ^ (-(5 / 12 : ℝ)) := by
      rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hAk.le _), ← Real.exp_mul,
        ← Real.rpow_mul hAk.le]
      norm_num
    have h3 : frakA (k - 1) ^ (1 / 3 : ℝ) * frakA (k - 1) ^ (-(5 / 12 : ℝ)) =
        frakA (k - 1) ^ (-(1 / 12 : ℝ)) := by
      rw [← Real.rpow_add hAk]; norm_num
    calc 55.2 * frakA (k - 1) ^ (1 / 3 : ℝ) * rho k ^ (-(1 / 6 : ℝ))
        ≤ 55.2 * frakA (k - 1) ^ (1 / 3 : ℝ) * (Real.exp 67 * frakA (k - 1) ^ (2.5 : ℝ)) ^
          (-(1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 55.2 * Real.exp (-(67 / 6)) *
          (frakA (k - 1) ^ (1 / 3 : ℝ) * frakA (k - 1) ^ (-(5 / 12 : ℝ))) := by
          grind
      _ = 55.2 * Real.exp (-(67 / 6)) * frakA (k - 1) ^ (-(1 / 12 : ℝ)) := by rw [h3]
  have hexp11 : (59000 : ℝ) ≤ Real.exp (67 / 6) := by cega
  have hsmall : ∀ k, 2 ≤ k → steerR frakA rho (k + 1) ≤ 1e-3 := by
    intro k hk
    refine (hbound k hk).trans ?_
    have hA1 : (1 : ℝ) ≤ frakA (k - 1) := le_trans (by norm_num) (hfloor _)
    have h1 : frakA (k - 1) ^ (-(1 / 12 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hA1 (by norm_num)
    have h2 : Real.exp (-(67 / 6)) ≤ 1 / 59000 := by cega
    calc 55.2 * Real.exp (-(67 / 6)) * frakA (k - 1) ^ (-(1 / 12 : ℝ))
        ≤ 55.2 * (1 / 59000) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h1 (Real.rpow_nonneg (hA _).le _)
            (by positivity)
      _ ≤ 1e-3 := by norm_num
  have hnn : ∀ k, 0 ≤ steerR frakA rho k := by
    intro k
    unfold steerR
    split_ifs with hk
    · positivity
    · have : 1 ≤ k - 1 := by omega
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (hA _).le _))
        (Real.rpow_nonneg (hρpos _ this).le _)
  exact ⟨hfloor, hgrow, hform, hbound, hsmall, hnn⟩

/-- Under the gap law the steering constants from layer `3` on are at most `1e-3` and decrease,
every tilt `psi0 (n + 1)` is at most `0.01`, and the cubes of the steering constants sum to at most
`0.0645`. -/
theorem steer_small (frakA rho : ℕ → ℝ) (h : GapLaw frakA rho) :
    (∀ n, 2 ≤ n → steerR frakA rho (n + 1) ≤ 1e-3) ∧
    (∀ n, 1 ≤ n → steerR frakA rho (n + 2) ≤ steerR frakA rho (n + 1)) ∧
    (∀ n, psi0R frakA (steerR frakA rho) (n + 1) ≤ 0.01) ∧
    Summable (fun n ↦ steerR frakA rho (n + 1) ^ 3) ∧
    ∑' n, steerR frakA rho (n + 1) ^ 3 ≤ 0.0645 := by
  obtain ⟨hfloor, hgrow, hform, hbound, hsmall, hnn⟩ := steer_small_facts_aux frakA rho h
  have hA := h.frakA_pos
  have hρpos : ∀ n, 1 ≤ n → 0 < rho n := fun n hn ↦ lt_of_lt_of_le (by norm_num) (h.rho_floor n hn)
  have hs2 : (1.41421 : ℝ) ≤ Real.sqrt 2 := by cega
  have hs2u : Real.sqrt 2 ≤ 1.41422 := by cas
  have hs2pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hθ12 : ∀ m, m ≤ 2 → steerR frakA rho m = 0.45 / Real.sqrt 2 := by
    intro m hm; unfold steerR; rw [ite_eq_left hm]
  have hθ2le : 0.45 / Real.sqrt 2 ≤ (0.3183 : ℝ) := by cega
  refine ⟨hsmall, ?_, ?_, ?_⟩
  · intro n hn
    rcases eq_or_lt_of_le hn with h1 | h2'
    · subst h1
      rw [hθ12 2 le_rfl]
      refine (hsmall 2 le_rfl).trans ?_
      rw [le_div_iff₀ hs2pos]; norm_num at hs2u ⊢; linarith
    · have hn2 : 2 ≤ n := h2'
      rw [show n + 2 = (n + 1) + 1 by ring, hform (n + 1) (by omega), hform n hn2,
          Nat.add_sub_cancel,
        h.mult n (by omega), Real.mul_rpow (hA _).le (hρpos n (by omega)).le]
      have hA1 : (1 : ℝ) ≤ frakA (n - 1) := le_trans (by norm_num) (hfloor _)
      have hρ1 : (1 : ℝ) ≤ rho n := le_trans (by norm_num) (h.rho_floor n (by omega))
      have hρn := hρpos n (by omega)
      have hρn1 := hρpos (n + 1) (by omega)
      have hgap := h.gap n (by omega)
      have hAn1 : (1 : ℝ) ≤ frakA n := le_trans (by norm_num) (hfloor _)
      have hexp3 : (3 : ℝ) ≤ 2.5 + 3.17 * ((n : ℝ) - 1) := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        nlinarith
      have hρ3 : rho n ^ (3 : ℝ) ≤ rho (n + 1) := by
        have h1 : rho n ≤ frakA n := by
          rw [h.mult n (by omega)]; exact le_mul_of_one_le_left hρn.le hA1
        have h1' : rho n ^ (3 : ℝ) ≤ frakA n ^ (3 : ℝ) := Real.rpow_le_rpow hρn.le h1 (by norm_num)
        have h2 : frakA n ^ (3 : ℝ) ≤ frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) :=
          Real.rpow_le_rpow_of_exponent_le hAn1 hexp3
        have h3 : frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) ≤
            Real.exp 67 * frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) :=
          le_mul_of_one_le_left (Real.rpow_nonneg (hA _).le _) (Real.one_le_exp (by norm_num))
        linarith
      have hkey : rho (n + 1) ^ (-(1 / 6 : ℝ)) ≤ rho n ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hρn1.le, Real.rpow_neg hρn.le]
        refine inv_anti₀ (Real.rpow_pos_of_pos hρn _) ?_
        calc rho n ^ (1 / 2 : ℝ) = (rho n ^ (3 : ℝ)) ^ (1 / 6 : ℝ) := by cas
          _ ≤ rho (n + 1) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) hρ3 (by norm_num)
      have e1 : rho n ^ (1 / 3 : ℝ) * rho n ^ (-(1 / 2 : ℝ)) = rho n ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add hρn]; norm_num
      have hpos : 0 ≤ 55.2 * (frakA (n - 1) ^ (1 / 3 : ℝ) * rho n ^ (1 / 3 : ℝ)) := by positivity
      calc 55.2 * (frakA (n - 1) ^ (1 / 3 : ℝ) * rho n ^ (1 / 3 : ℝ)) * rho (n + 1) ^ (-(1 / 6 : ℝ))
          ≤ 55.2 * (frakA (n - 1) ^ (1 / 3 : ℝ) * rho n ^ (1 / 3 : ℝ)) * rho n ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hkey hpos
        _ = 55.2 * frakA (n - 1) ^ (1 / 3 : ℝ) *
            (rho n ^ (1 / 3 : ℝ) * rho n ^ (-(1 / 2 : ℝ))) := by ring
        _ = 55.2 * frakA (n - 1) ^ (1 / 3 : ℝ) * rho n ^ (-(1 / 6 : ℝ)) := by rw [e1]
  · intro n
    unfold psi0R
    rw [Nat.add_sub_cancel]
    have hAn := hA n
    have hA5 := hfloor n
    have h46 : (46.4 : ℝ) ≤ frakA n ^ (1 / 3 : ℝ) := by
      have h : (46.4 : ℝ) ^ (3 : ℕ) ≤ frakA n := le_trans (by norm_num) hA5
      calc (46.4 : ℝ) = ((46.4 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by norm_num
        _ ≤ frakA n ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) h (by norm_num)
    have hinv : frakA n ^ (-(1 / 3 : ℝ)) ≤ 1 / 46.4 := by
      rw [Real.rpow_neg hAn.le]; simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 46.4) h46
    have hinv1 : frakA n ^ (-(1 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_trans (by norm_num) hA5) (by norm_num)
    have hinv0 : 0 ≤ frakA n ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hAn.le _
    rcases le_or_gt (n + 1) 2 with hle | hgt
    · rw [hθ12 (n + 1) hle]
      calc 0.45 / Real.sqrt 2 * frakA n ^ (-(1 / 3 : ℝ)) ≤ 0.3183 * (1 / 46.4) :=
            mul_le_mul hθ2le hinv hinv0 (by norm_num)
        _ ≤ 0.01 := by norm_num
    · have := hsmall n (by omega)
      calc steerR frakA rho (n + 1) * frakA n ^ (-(1 / 3 : ℝ)) ≤ 1e-3 * 1 :=
            mul_le_mul this hinv1 hinv0 (by norm_num)
        _ ≤ 0.01 := by norm_num
  · have htail : ∀ n, steerR frakA rho (n + 3) ^ 3 ≤
        1e-9 * ((1e10 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (n + 1) := by
      intro n
      have hb := hbound (n + 2) (by omega)
      rw [show n + 2 + 1 = n + 3 by ring, show n + 2 - 1 = n + 1 by omega] at hb
      have h0 := hnn (n + 3)
      have hAlow : ((1e10 : ℝ) ^ (n + 1)) ≤ frakA (n + 1) := by
        have : ∀ j : ℕ, (1e10 : ℝ) ^ j * frakA 0 ≤ frakA j := by
          intro j
          induction j with
          | zero => simp
          | succ i ih =>
            have := hgrow (i + 1) (by omega)
            rw [Nat.add_sub_cancel] at this
            calc (1e10 : ℝ) ^ (i + 1) * frakA 0 = 1e10 * ((1e10 : ℝ) ^ i * frakA 0) := by ring
              _ ≤ 1e10 * frakA i := mul_le_mul_of_nonneg_left ih (by norm_num)
              _ ≤ frakA (i + 1) := this
        have h5 := hfloor 0
        have := this (n + 1)
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1e10) (n + 1)]
      have hApos := hA (n + 1)
      have hq : frakA (n + 1) ^ (-(1 / 12 : ℝ)) ≤ ((1e10 : ℝ) ^ (n + 1)) ^ (-(1 / 12 : ℝ)) := by
        rw [Real.rpow_neg hApos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hAlow (by norm_num))
      have hθle : steerR frakA rho (n + 3) ≤ 1e-3 * ((1e10 : ℝ) ^ (n + 1)) ^ (-(1 / 12 : ℝ)) := by
        refine hb.trans ?_
        have h2 : Real.exp (-(67 / 6)) ≤ 1 / 59000 := by cega
        calc 55.2 * Real.exp (-(67 / 6)) * frakA (n + 1) ^ (-(1 / 12 : ℝ))
            ≤ 55.2 * (1 / 59000) * ((1e10 : ℝ) ^ (n + 1)) ^ (-(1 / 12 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hq
                (Real.rpow_nonneg hApos.le _) (by positivity)
          _ ≤ 1e-3 * ((1e10 : ℝ) ^ (n + 1)) ^ (-(1 / 12 : ℝ)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by positivity) _)
      have hcube := pow_le_pow_left₀ h0 hθle 3
      refine hcube.trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast (((1e10 : ℝ) ^ (n + 1)) ^ (-(1 / 12 : ℝ))) 3,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (1e10 : ℝ) (n + 1),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((1e10 : ℝ) ^ (-(1 / 4 : ℝ))) (n + 1),
        ← Real.rpow_mul (by norm_num)]
      norm_num
      ring_nf
    have hq0 : 0 ≤ (1e10 : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by norm_num) _
    have hq1 : (1e10 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by cega
    have hgeo : Summable (fun n : ℕ ↦ (1e-9 : ℝ) * ((1e10 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (n + 1)) := by
      have := (summable_geometric_of_lt_one hq0 (by linarith)).mul_left
          (1e-9 * (1e10 : ℝ) ^ (-(1 / 4 : ℝ)))
      refine this.congr fun n ↦ ?_
      ring
    have htail_s : Summable (fun n ↦ steerR frakA rho (n + 3) ^ 3) :=
      Summable.of_nonneg_of_le (fun n ↦ pow_nonneg (hnn _) 3) htail hgeo
    have hsum : Summable (fun n ↦ steerR frakA rho (n + 1) ^ 3) := by
      rw [← summable_nat_add_iff 2]
      exact htail_s
    refine ⟨hsum, ?_⟩
    rw [← hsum.sum_add_tsum_nat_add 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hθ12 1 (by norm_num), hθ12 2 le_rfl]
    have hcube2 : (0.45 / Real.sqrt 2) ^ 3 ≤ 0.032218 := by cega
    have htail_le : ∑' n, steerR frakA rho (n + 1 + 2) ^ 3 ≤ 2e-9 := by
      have h1 : ∑' n, steerR frakA rho (n + 1 + 2) ^ 3 ≤
          ∑' n : ℕ, (1e-9 : ℝ) * ((1e10 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (n + 1) :=
        Summable.tsum_le_tsum (fun n ↦ by rw [show n + 1 + 2 = n + 3 by ring]; exact htail n)
          (by simpa [show ∀ n, n + 1 + 2 = n + 3 from fun n ↦ by ring] using htail_s) hgeo
      refine h1.trans ?_
      have h2 : ∑' n : ℕ, (1e-9 : ℝ) * ((1e10 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (n + 1) =
          1e-9 * (1e10 : ℝ) ^ (-(1 / 4 : ℝ)) * ∑' n : ℕ, ((1e10 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n := by
        rw [← tsum_mul_left]; congr 1; funext n; ring
      rw [h2, tsum_geometric_of_lt_one hq0 (by linarith)]
      have h3 : (1 - (1e10 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ ≤ 2 := by cega
      calc 1e-9 * (1e10 : ℝ) ^ (-(1 / 4 : ℝ)) * (1 - (1e10 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹
          ≤ 1e-9 * (1 / 2) * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hq1 (by norm_num)) h3
              (inv_nonneg.2 (by linarith)) (by positivity)
        _ ≤ 2e-9 := by norm_num
    norm_num at hcube2 htail_le ⊢
    linarith

/-- For `k ≥ 2` the slow rate collapses to `varpi k = 55.2 frakA (k - 1)^(1/2)`, the step of
`varpi_ratio` that handles the later stages. -/
private theorem varpi_ratio_form_aux (frakA rho : ℕ → ℝ) (h : GapLaw frakA rho)
    (k : ℕ) (hk : 2 ≤ k) :
    varpiR frakA (steerR frakA rho) k = 55.2 * frakA (k - 1) ^ (1 / 2 : ℝ) := by
  obtain ⟨-, -, hform, -, -, -⟩ := steer_small_facts_aux frakA rho h
  have hA := h.frakA_pos
  have hρ : 0 < rho k := lt_of_lt_of_le (by norm_num) (h.rho_floor k (by omega))
  unfold varpiR
  rw [hform k hk, h.mult k (by omega), Real.mul_rpow (hA _).le hρ.le]
  have e1 : rho k ^ (-(1 / 6 : ℝ)) * rho k ^ (1 / 6 : ℝ) = 1 := by cas
  have e2 : frakA (k - 1) ^ (1 / 3 : ℝ) * frakA (k - 1) ^ (1 / 6 : ℝ) =
      frakA (k - 1) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add (hA _)]; norm_num
  calc 55.2 * frakA (k - 1) ^ (1 / 3 : ℝ) * rho k ^ (-(1 / 6 : ℝ)) *
        (frakA (k - 1) ^ (1 / 6 : ℝ) * rho k ^ (1 / 6 : ℝ))
      = 55.2 * (frakA (k - 1) ^ (1 / 3 : ℝ) * frakA (k - 1) ^ (1 / 6 : ℝ)) *
          (rho k ^ (-(1 / 6 : ℝ)) * rho k ^ (1 / 6 : ℝ)) := by ring
    _ = 55.2 * frakA (k - 1) ^ (1 / 2 : ℝ) := by rw [e1, e2, mul_one]

/-- Consecutive slow rates separate: `varpi (m - 1) / varpi m ≤ 1.9e-4` for `m ≥ 1`. -/
theorem varpi_ratio (frakA rho : ℕ → ℝ) (h : GapLaw frakA rho) (m : ℕ) (hm : 1 ≤ m) :
    varpiR frakA (steerR frakA rho) (m - 1) / varpiR frakA (steerR frakA rho) m ≤ 1.9e-4 := by
  obtain ⟨hfloor, -, _, -, -, -⟩ := steer_small_facts_aux frakA rho h
  have hA := h.frakA_pos
  have hs2 : (1.41421 : ℝ) ≤ Real.sqrt 2 := by cega
  have hθ12 : ∀ m', m' ≤ 2 → steerR frakA rho m' = 0.45 / Real.sqrt 2 := by
    intro m' hm'; unfold steerR; rw [ite_eq_left hm']
  rcases lt_trichotomy m 2 with h1 | h2 | h3
  · have hm1 : m = 1 := by omega
    subst hm1
    have hρ1 : (2.8e23 : ℝ) ≤ rho 1 := by
      have ha := hfloor 0
      have hu : (1 : ℝ) ≤ (frakA 0 / 1e5) ^ 2 :=
        one_le_pow₀ (by rw [le_div_iff₀ (by norm_num)]; linarith)
      have := h.rho1
      nlinarith
    have hρpos : 0 < rho 1 := by linarith
    have h8 : (8088 : ℝ) ≤ rho 1 ^ (1 / 6 : ℝ) := by
      have hh : (8088 : ℝ) ^ (6 : ℕ) ≤ rho 1 := le_trans (by norm_num) hρ1
      calc (8088 : ℝ) = ((8088 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by norm_num
        _ ≤ rho 1 ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by norm_num) hh (by norm_num)
    change varpiR frakA (steerR frakA rho) 0 / varpiR frakA (steerR frakA rho) 1 ≤ _
    unfold varpiR
    rw [hθ12 1 (by norm_num), hθ12 2 le_rfl, h.mult 1 le_rfl, Nat.sub_self,
      Real.mul_rpow (hA 0).le hρpos.le]
    have hA0 : 0 < frakA 0 ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (hA 0) _
    rw [show 0.45 / Real.sqrt 2 * frakA 0 ^ (1 / 6 : ℝ) /
        (0.45 / Real.sqrt 2 * (frakA 0 ^ (1 / 6 : ℝ) * rho 1 ^ (1 / 6 : ℝ))) =
          (rho 1 ^ (1 / 6 : ℝ))⁻¹ by
      field_simp]
    calc (rho 1 ^ (1 / 6 : ℝ))⁻¹ ≤ (8088 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h8
      _ ≤ 1.9e-4 := by norm_num
  · subst h2
    change varpiR frakA (steerR frakA rho) 1 / varpiR frakA (steerR frakA rho) 2 ≤ _
    rw [varpi_ratio_form_aux frakA rho h 2 le_rfl]
    unfold varpiR
    rw [hθ12 2 le_rfl]
    change 0.45 / Real.sqrt 2 * frakA 1 ^ (1 / 6 : ℝ) / (55.2 * frakA (2 - 1) ^ (1 / 2 : ℝ)) ≤ _
    rw [show (2 - 1 : ℕ) = 1 by norm_num]
    have hA1 := hA 1
    have h46 : (46.4 : ℝ) ≤ frakA 1 ^ (1 / 3 : ℝ) := by
      have hh : (46.4 : ℝ) ^ (3 : ℕ) ≤ frakA 1 := le_trans (by norm_num) (hfloor 1)
      calc (46.4 : ℝ) = ((46.4 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by norm_num
        _ ≤ frakA 1 ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hh (by norm_num)
    have e1 : frakA 1 ^ (1 / 2 : ℝ) = frakA 1 ^ (1 / 6 : ℝ) * frakA 1 ^ (1 / 3 : ℝ) := by cas
    rw [e1, show 0.45 / Real.sqrt 2 * frakA 1 ^ (1 / 6 : ℝ) /
        (55.2 * (frakA 1 ^ (1 / 6 : ℝ) * frakA 1 ^ (1 / 3 : ℝ))) =
        0.45 / (Real.sqrt 2 * (55.2 * frakA 1 ^ (1 / 3 : ℝ))) by field_simp]
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul hs2 (mul_le_mul_of_nonneg_left h46 (by norm_num : (0 : ℝ) ≤ 55.2))
      (by positivity) (by positivity)
    norm_num at this ⊢
    linarith
  · rw [varpi_ratio_form_aux frakA rho h (m - 1) (by omega),
        varpi_ratio_form_aux frakA rho h m (by omega),
      h.mult (m - 1) (by omega), show m - 1 - 1 = m - 2 by omega]
    have hA2 := hA (m - 2)
    have hρ : (1e10 : ℝ) ≤ rho (m - 1) := h.rho_floor (m - 1) (by omega)
    have hρpos : 0 < rho (m - 1) := by linarith
    rw [Real.mul_rpow hA2.le hρpos.le]
    rw [show 55.2 * frakA (m - 2) ^ (1 / 2 : ℝ) /
        (55.2 * (frakA (m - 2) ^ (1 / 2 : ℝ) * rho (m - 1) ^ (1 / 2 : ℝ))) =
          (rho (m - 1) ^ (1 / 2 : ℝ))⁻¹ by
      field_simp]
    have h5 : (1e5 : ℝ) ≤ rho (m - 1) ^ (1 / 2 : ℝ) := by
      have hh : (1e5 : ℝ) ^ (2 : ℕ) ≤ rho (m - 1) := le_trans (by norm_num) hρ
      calc (1e5 : ℝ) = ((1e5 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by norm_num
        _ ≤ rho (m - 1) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hh (by norm_num)
    calc (rho (m - 1) ^ (1 / 2 : ℝ))⁻¹ ≤ (1e5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h5
      _ ≤ 1.9e-4 := by norm_num

/-- From stage `2` on, the sweep separation `c frakA (n - 1)^(1/3) rho n^(-1/6) / steerR (n + 1)`
equals `c / 55.2` under the gap law. -/
theorem sweepSep_eq (frakA rho : ℕ → ℝ) (h : GapLaw frakA rho) (c : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    c * frakA (n - 1) ^ (1 / 3 : ℝ) * rho n ^ (-(1 / 6 : ℝ)) / steerR frakA rho (n + 1) =
      c / 55.2 := by
  have hA := h.frakA_pos
  have hAn1 := hA (n - 1)
  have hρ : 0 < rho n := lt_of_lt_of_le (by norm_num) (h.rho_floor n (by omega))
  have hmult := h.mult n (by omega)
  have hθ : steerR frakA rho (n + 1) =
      55.2 * (frakA (n - 1) ^ (1 / 3 : ℝ) * rho n ^ (-(1 / 6 : ℝ))) := by
    unfold steerR
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, hmult, Real.mul_rpow hAn1.le hρ.le]
    rw [show -(1 / 6 : ℝ) = 1 / 3 + -(1 / 2) by norm_num, Real.rpow_add hρ]
    ring
  rw [hθ]
  field_simp

/-- The ratio `r`, the largest of the floor `1e10`, the first ratio bound and the gap bound at the
size `a`, meets all three and keeps `a r` positive. It is the ratio `GapLaw.extend` uses past `K`.
-/
private theorem GapLaw.extend_step_aux (a0 a : ℝ) (n : ℕ) (ha : 0 < a) :
    let r := max (1e10 : ℝ) (max ((2.8e23 : ℝ) * (a0 / 1e5) ^ 2)
      (Real.exp 67 * a ^ (2.5 + 3.17 * ((n : ℝ) - 1))))
    (1e10 : ℝ) ≤ r ∧ (2.8e23 : ℝ) * (a0 / 1e5) ^ 2 ≤ r ∧
      Real.exp 67 * a ^ (2.5 + 3.17 * ((n : ℝ) - 1)) ≤ r ∧ 0 < a * r := by
  intro r
  have h1 : (1e10 : ℝ) ≤ r := le_max_left _ _
  have h2 : (2.8e23 : ℝ) * (a0 / 1e5) ^ 2 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : Real.exp 67 * a ^ (2.5 + 3.17 * ((n : ℝ) - 1)) ≤ r :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨h1, h2, h3, mul_pos ha (lt_of_lt_of_le (by norm_num) h1)⟩

/-- Finite sequences that satisfy the gap law up to stage `K` extend to whole sequences satisfying
`GapLaw` and agreeing with them up to `K`. -/
theorem GapLaw.extend (K : ℕ) (frakA rho : ℕ → ℝ) (hpos : ∀ n ≤ K, 0 < frakA n)
    (h0 : (1e5 : ℝ) ≤ frakA 0)
    (hmult : ∀ n, 1 ≤ n → n ≤ K → frakA n = frakA (n - 1) * rho n)
    (hfloor : ∀ n, 1 ≤ n → n ≤ K → (1e10 : ℝ) ≤ rho n)
    (hrho1 : 1 ≤ K → (2.8e23 : ℝ) * (frakA 0 / 1e5) ^ 2 ≤ rho 1)
    (hgap : ∀ n, 1 ≤ n → n + 1 ≤ K →
      Real.exp 67 * frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) ≤ rho (n + 1)) :
    ∃ frakA' rho' : ℕ → ℝ, GapLaw frakA' rho' ∧ (∀ n ≤ K, frakA' n = frakA n) ∧
    (∀ n ≤ K, rho' n = rho n) := by
  let R : ℕ → ℝ → ℝ := fun n a ↦ max (1e10 : ℝ) (max ((2.8e23 : ℝ) * (frakA 0 / 1e5) ^ 2)
    (Real.exp 67 * a ^ (2.5 + 3.17 * ((n : ℝ) - 1))))
  let P : ℕ → ℝ × ℝ := fun n ↦ Nat.rec (motive := fun _ ↦ ℝ × ℝ) (frakA 0, rho 0)
    (fun k p ↦ if k + 1 ≤ K then (frakA (k + 1), rho (k + 1)) else (p.1 * R k p.1, R k p.1)) n
  have hP0 : P 0 = (frakA 0, rho 0) := rfl
  have hPs : ∀ k, P (k + 1) = (if k + 1 ≤ K then (frakA (k + 1), rho (k + 1))
      else ((P k).1 * R k (P k).1, R k (P k).1)) := fun k ↦ rfl
  have hagree : ∀ n ≤ K, P n = (frakA n, rho n) := by
    intro n hn
    cases n with
    | zero => exact hP0
    | succ k => rw [hPs k, ite_eq_left hn]
  refine ⟨fun n ↦ (P n).1, fun n ↦ (P n).2, ?_, fun n hn ↦ by
    change (P n).1 = frakA n; rw [hagree n hn],
    fun n hn ↦ by change (P n).2 = rho n; rw [hagree n hn]⟩
  have hApos : ∀ n, 0 < (P n).1 := by
    intro n
    induction n with
    | zero => rw [hP0]; exact hpos 0 (Nat.zero_le _)
    | succ k ih =>
      rw [hPs k]
      split_ifs with hk
      · exact hpos (k + 1) hk
      · exact (GapLaw.extend_step_aux (frakA 0) (P k).1 k ih).2.2.2
  have hR : ∀ k, (1e10 : ℝ) ≤ R k (P k).1 ∧ (2.8e23 : ℝ) * (frakA 0 / 1e5) ^ 2 ≤ R k (P k).1 ∧
      Real.exp 67 * (P k).1 ^ (2.5 + 3.17 * ((k : ℝ) - 1)) ≤ R k (P k).1 := by
    intro k
    obtain ⟨h1, h2, h3, -⟩ := GapLaw.extend_step_aux (frakA 0) (P k).1 k (hApos k)
    exact ⟨h1, h2, h3⟩
  refine ⟨hApos, by rw [hP0]; exact h0, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, hPs k]
    split_ifs with hk
    · simp only
      rw [hmult (k + 1) (by omega) hk, Nat.add_sub_cancel, hagree k (by omega)]
    · rfl
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hPs k]
    split_ifs with hk
    · exact hfloor (k + 1) (by omega) hk
    · exact (hR k).1
  · change (2.8e23 : ℝ) * ((P 0).1 / 1e5) ^ 2 ≤ (P (0 + 1)).2
    rw [hP0, hPs 0]
    split_ifs with hk
    · exact hrho1 hk
    · exact (hR 0).2.1
  · intro n hn
    rw [hPs n]
    split_ifs with hk
    · simp only
      rw [hagree n (by omega)]
      exact hgap n hn hk
    · exact (hR n).2.2

/-- The steering constant, tilt and slow rate of layer `m ≤ K + 1` depend only on `frakA` and `rho`
up to index `K`. -/
theorem steerR_congr (frakA frakA' rho rho' : ℕ → ℝ) (K : ℕ) (hA : ∀ n ≤ K, frakA' n = frakA n)
    (hρ : ∀ n ≤ K, rho' n = rho n) (m : ℕ) (hm : m ≤ K + 1) :
    steerR frakA' rho' m = steerR frakA rho m ∧ psi0R frakA' (steerR frakA' rho') m =
      psi0R frakA (steerR frakA rho) m ∧
    (m ≤ K → varpiR frakA' (steerR frakA' rho') m = varpiR frakA (steerR frakA rho) m) := by
  have hst : ∀ m', m' ≤ K + 1 → steerR frakA' rho' m' = steerR frakA rho m' := by
    intro m' hm'
    unfold steerR
    rw [hA (m' - 1) (by omega), hρ (m' - 1) (by omega)]
  refine ⟨hst m hm, ?_, fun hmK ↦ ?_⟩
  · unfold psi0R; rw [hst m hm, hA (m - 1) (by omega)]
  · unfold varpiR; rw [hst (m + 1) (by omega), hA m hmK]

/-- The stage time `1.09 frakA (k - 1)^(-1/2) + 3.8 steer (k + 1)^(-1) frakA k^(-1/6)` of stage `k`,
written for arbitrary sequences. -/
@[expose] def varsigmaR (frakA : ℕ → ℝ) (steer : ℕ → ℝ) (k : ℕ) : ℝ :=
  1.09 * frakA (k - 1) ^ (-(1 / 2 : ℝ)) + 3.8 * (steer (k + 1))⁻¹ * frakA k ^ (-(1 / 6 : ℝ))

/-- A nonnegative sequence with `f (j + 1) ≤ q f j` and `q < 1` is summable with sum at most `f 0 /
(1 - q)`, the geometric comparison behind `Lm_le` and `tail_time_le`. -/
private theorem Lm_le_geom_aux (f : ℕ → ℝ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hf0 : ∀ j, 0 ≤ f j)
    (hstep : ∀ j, f (j + 1) ≤ q * f j) :
    Summable f ∧ ∑' j, f j ≤ f 0 / (1 - q) := by
  have hle : ∀ j, f j ≤ f 0 * q ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ i ih =>
      calc f (i + 1) ≤ q * f i := hstep i
        _ ≤ q * (f 0 * q ^ i) := mul_le_mul_of_nonneg_left ih hq0
        _ = f 0 * q ^ (i + 1) := by ring
  have hgeo : Summable (fun j ↦ f 0 * q ^ j) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (f 0)
  have hs : Summable f := Summable.of_nonneg_of_le hf0 hle hgeo
  refine ⟨hs, ?_⟩
  calc ∑' j, f j ≤ ∑' j, f 0 * q ^ j := Summable.tsum_le_tsum hle hs hgeo
    _ = f 0 * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ = f 0 / (1 - q) := by rw [div_eq_mul_inv]

/-- Under the gap law every steering constant and every slow rate is positive. -/
theorem Lm_le_pos_aux (frakA rho : ℕ → ℝ) (h : GapLaw frakA rho) :
    (∀ k, 0 < steerR frakA rho k) ∧ (∀ n, 0 < varpiR frakA (steerR frakA rho) n) := by
  have hA := h.frakA_pos
  have hθ : ∀ k, 0 < steerR frakA rho k := by
    intro k
    unfold steerR
    split_ifs with hk
    · positivity
    · have hρ : 0 < rho (k - 1) := lt_of_lt_of_le (by norm_num) (h.rho_floor (k - 1) (by omega))
      exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hA _) _))
          (Real.rpow_pos_of_pos hρ _)
  exact ⟨hθ, fun n ↦ mul_pos (hθ _) (Real.rpow_pos_of_pos (hA _) _)⟩

/-- Under the gap law the stage times after stage `m` are summable, with sum at most `1.091 frakA
m^(-1/2) + 3.93 steerR (m + 2)^(-1) frakA (m + 1)^(-1/6)`. -/
theorem Lm_le (frakA rho : ℕ → ℝ) (h : GapLaw frakA rho) (m : ℕ) :
    Summable (fun j ↦ varsigmaR frakA (steerR frakA rho) (m + 1 + j)) ∧
    ∑' j, varsigmaR frakA (steerR frakA rho) (m + 1 + j) ≤
      1.091 * frakA m ^ (-(1 / 2 : ℝ)) +
        3.93 * (steerR frakA rho (m + 2))⁻¹ * frakA (m + 1) ^ (-(1 / 6 : ℝ)) := by
  have hA := h.frakA_pos
  obtain ⟨hθpos, hϖpos⟩ := Lm_le_pos_aux frakA rho h
  have hρ : ∀ n, 1 ≤ n → (1e10 : ℝ) ≤ rho n := h.rho_floor
  have hsplit : (fun j ↦ varsigmaR frakA (steerR frakA rho) (m + 1 + j)) =
      fun j ↦ 1.09 * frakA (m + j) ^ (-(1 / 2 : ℝ)) +
        3.8 * (varpiR frakA (steerR frakA rho) (m + j + 1))⁻¹ := by
    funext j
    unfold varsigmaR varpiR
    rw [show m + 1 + j - 1 = m + j by omega, show m + 1 + j + 1 = m + j + 1 + 1 by ring,
      show m + 1 + j = m + j + 1 by ring, mul_inv, Real.rpow_neg (hA (m + j + 1)).le]
    ring
  have h1 := Lm_le_geom_aux (fun j ↦ 1.09 * frakA (m + j) ^ (-(1 / 2 : ℝ))) 1e-5 (by norm_num)
    (by norm_num) (fun j ↦ mul_nonneg (by norm_num) (Real.rpow_nonneg (hA _).le _)) (fun j ↦ by
      show 1.09 * frakA (m + (j + 1)) ^ (-(1 / 2 : ℝ)) ≤
          1e-5 * (1.09 * frakA (m + j) ^ (-(1 / 2 : ℝ)))
      rw [show m + (j + 1) = m + j + 1 by ring, h.mult (m + j + 1) (by omega), Nat.add_sub_cancel]
      have hρn : 0 < rho (m + j + 1) := lt_of_lt_of_le (by norm_num) (hρ _ (by omega))
      rw [Real.mul_rpow (hA _).le hρn.le]
      have hr : rho (m + j + 1) ^ (-(1 / 2 : ℝ)) ≤ 1e-5 := by
        rw [Real.rpow_neg hρn.le]
        have h5 : (1e5 : ℝ) ≤ rho (m + j + 1) ^ (1 / 2 : ℝ) := by
          have hh : (1e5 : ℝ) ^ (2 : ℕ) ≤ rho (m + j + 1) :=
            le_trans (by norm_num) (hρ _ (by omega))
          calc (1e5 : ℝ) = ((1e5 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by norm_num
            _ ≤ rho (m + j + 1) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hh (by norm_num)
        calc (rho (m + j + 1) ^ (1 / 2 : ℝ))⁻¹ ≤ (1e5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h5
          _ = 1e-5 := by norm_num
      have h0 : 0 ≤ 1.09 * frakA (m + j) ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (hA _).le _)
      calc 1.09 * (frakA (m + j) ^ (-(1 / 2 : ℝ)) * rho (m + j + 1) ^ (-(1 / 2 : ℝ)))
          = (1.09 * frakA (m + j) ^ (-(1 / 2 : ℝ))) * rho (m + j + 1) ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ (1.09 * frakA (m + j) ^ (-(1 / 2 : ℝ))) * 1e-5 := mul_le_mul_of_nonneg_left hr h0
        _ = _ := by ring)
  have h2 := Lm_le_geom_aux (fun j ↦ 3.8 * (varpiR frakA (steerR frakA rho) (m + j + 1))⁻¹) 1.9e-4
    (by norm_num) (by norm_num) (fun j ↦
      mul_nonneg (by norm_num) (inv_nonneg.2 (hϖpos _).le)) (fun j ↦ by
      show 3.8 * (varpiR frakA (steerR frakA rho) (m + (j + 1) + 1))⁻¹ ≤
        1.9e-4 * (3.8 * (varpiR frakA (steerR frakA rho) (m + j + 1))⁻¹)
      have hv := varpi_ratio frakA rho h (m + j + 2) (by omega)
      rw [show m + j + 2 - 1 = m + j + 1 by omega] at hv
      have hp1 := hϖpos (m + j + 1)
      have hp2 := hϖpos (m + j + 2)
      rw [show m + (j + 1) + 1 = m + j + 2 by ring]
      have : (varpiR frakA (steerR frakA rho) (m + j + 2))⁻¹ ≤
          (varpiR frakA (steerR frakA rho) (m + j + 1))⁻¹ * 1.9e-4 :=
        calc (varpiR frakA (steerR frakA rho) (m + j + 2))⁻¹
            = (varpiR frakA (steerR frakA rho) (m + j + 1))⁻¹ *
                (varpiR frakA (steerR frakA rho) (m + j + 1) /
                  varpiR frakA (steerR frakA rho) (m + j + 2)) := by
              grind
          _ ≤ (varpiR frakA (steerR frakA rho) (m + j + 1))⁻¹ * 1.9e-4 :=
              mul_le_mul_of_nonneg_left hv (inv_nonneg.2 hp1.le)
      linarith)
  rw [hsplit]
  refine ⟨h1.1.add h2.1, ?_⟩
  rw [h1.1.tsum_add h2.1]
  have b1 : ∑' j, 1.09 * frakA (m + j) ^ (-(1 / 2 : ℝ)) ≤
      1.09 * frakA m ^ (-(1 / 2 : ℝ)) / (1 - 1e-5) := by
    grind
  have e0' : (3.8 : ℝ) * (varpiR frakA (steerR frakA rho) (m + 1))⁻¹ =
      3.8 * (steerR frakA rho (m + 2))⁻¹ * frakA (m + 1) ^ (-(1 / 6 : ℝ)) := by
    unfold varpiR
    rw [mul_inv, Real.rpow_neg (hA (m + 1)).le]
    ring
  have b2 : ∑' j, 3.8 * (varpiR frakA (steerR frakA rho) (m + j + 1))⁻¹ ≤
      3.8 * (steerR frakA rho (m + 2))⁻¹ * frakA (m + 1) ^ (-(1 / 6 : ℝ)) / (1 - 1.9e-4) := by grind
  have hx : 0 ≤ 1.09 * frakA m ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (hA _).le _)
  have hy : 0 ≤ 3.8 * (steerR frakA rho (m + 2))⁻¹ * frakA (m + 1) ^ (-(1 / 6 : ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.2 (hθpos _).le)) (Real.rpow_nonneg (hA _).le _)
  have c1 : 1.09 * frakA m ^ (-(1 / 2 : ℝ)) / (1 - 1e-5) ≤ 1.091 * frakA m ^ (-(1 / 2 : ℝ)) := by
    rw [div_le_iff₀ (by norm_num)]; linarith only [hx]
  have c2 : 3.8 * (steerR frakA rho (m + 2))⁻¹ * frakA (m + 1) ^ (-(1 / 6 : ℝ)) / (1 - 1.9e-4) ≤
      3.93 * (steerR frakA rho (m + 2))⁻¹ * frakA (m + 1) ^ (-(1 / 6 : ℝ)) := by
    rw [div_le_iff₀ (by norm_num)]; linarith only [hy]
  linarith

/-- Any nonnegative sequence of stage lengths with `d n ≤ 1.2 frakA (n - 1)^(-1/2)` for `n ≥ 2` is
summable from index `2` on, with sum at most `0.06` (equation (9.5) of the book). -/
theorem tail_time_le (frakA rho : ℕ → ℝ) (h : GapLaw frakA rho) (d : ℕ → ℝ)
    (hd0 : ∀ n, 0 ≤ d n) (hd : ∀ n, 2 ≤ n → d n ≤ 1.2 * frakA (n - 1) ^ (-(1 / 2 : ℝ))) :
    Summable (fun j ↦ d (j + 2)) ∧ ∑' j, d (j + 2) ≤ 0.06 := by
  have hA := h.frakA_pos
  have hρ : ∀ n, 1 ≤ n → (1e10 : ℝ) ≤ rho n := h.rho_floor
  have hg := Lm_le_geom_aux (fun j ↦ 1.2 * frakA (j + 1) ^ (-(1 / 2 : ℝ))) 1e-5 (by norm_num)
    (by norm_num) (fun j ↦ mul_nonneg (by norm_num) (Real.rpow_nonneg (hA _).le _)) (fun j ↦ by
      show 1.2 * frakA (j + 1 + 1) ^ (-(1 / 2 : ℝ)) ≤ 1e-5 * (1.2 * frakA (j + 1) ^ (-(1 / 2 : ℝ)))
      rw [h.mult (j + 1 + 1) (by omega), Nat.add_sub_cancel]
      have hρn : 0 < rho (j + 1 + 1) := lt_of_lt_of_le (by norm_num) (hρ _ (by omega))
      rw [Real.mul_rpow (hA _).le hρn.le]
      have hr : rho (j + 1 + 1) ^ (-(1 / 2 : ℝ)) ≤ 1e-5 := by
        rw [Real.rpow_neg hρn.le]
        have h5 : (1e5 : ℝ) ≤ rho (j + 1 + 1) ^ (1 / 2 : ℝ) := by
          have hh : (1e5 : ℝ) ^ (2 : ℕ) ≤ rho (j + 1 + 1) :=
            le_trans (by norm_num) (hρ _ (by omega))
          calc (1e5 : ℝ) = ((1e5 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by norm_num
            _ ≤ rho (j + 1 + 1) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hh (by norm_num)
        calc (rho (j + 1 + 1) ^ (1 / 2 : ℝ))⁻¹ ≤ (1e5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h5
          _ = 1e-5 := by norm_num
      have h0 : 0 ≤ 1.2 * frakA (j + 1) ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (hA _).le _)
      calc 1.2 * (frakA (j + 1) ^ (-(1 / 2 : ℝ)) * rho (j + 1 + 1) ^ (-(1 / 2 : ℝ)))
          = (1.2 * frakA (j + 1) ^ (-(1 / 2 : ℝ))) * rho (j + 1 + 1) ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ (1.2 * frakA (j + 1) ^ (-(1 / 2 : ℝ))) * 1e-5 := mul_le_mul_of_nonneg_left hr h0
        _ = _ := by ring)
  have hle : ∀ j, d (j + 2) ≤ 1.2 * frakA (j + 1) ^ (-(1 / 2 : ℝ)) := fun j ↦ by grind
  have hs : Summable (fun j ↦ d (j + 2)) := Summable.of_nonneg_of_le (fun j ↦ hd0 _) hle hg.1
  refine ⟨hs, ?_⟩
  have h1 : ∑' j, d (j + 2) ≤ ∑' j, 1.2 * frakA (j + 1) ^ (-(1 / 2 : ℝ)) :=
    Summable.tsum_le_tsum hle hs hg.1
  refine h1.trans (hg.2.trans ?_)
  change 1.2 * frakA (0 + 1) ^ (-(1 / 2 : ℝ)) / (1 - 1e-5) ≤ 0.06
  rw [show (0 + 1 : ℕ) = 1 by norm_num]
  have hA1 : (1e28 : ℝ) ≤ frakA 1 := by
    rw [h.mult 1 le_rfl, Nat.sub_self]
    have ha := h.frakA0
    have hu : (1 : ℝ) ≤ (frakA 0 / 1e5) ^ 2 :=
      one_le_pow₀ (by rw [le_div_iff₀ (by norm_num)]; linarith)
    have hr := h.rho1
    nlinarith
  have h14 : (1e14 : ℝ) ≤ frakA 1 ^ (1 / 2 : ℝ) := by
    have hh : (1e14 : ℝ) ^ (2 : ℕ) ≤ frakA 1 := le_trans (by norm_num) hA1
    calc (1e14 : ℝ) = ((1e14 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by norm_num
      _ ≤ frakA 1 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hh (by norm_num)
  have hinv : frakA 1 ^ (-(1 / 2 : ℝ)) ≤ 1e-14 := by
    rw [Real.rpow_neg (hA 1).le]
    calc (frakA 1 ^ (1 / 2 : ℝ))⁻¹ ≤ (1e14 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h14
      _ = 1e-14 := by norm_num
  rw [div_le_iff₀ (by norm_num)]
  norm_num at hinv ⊢
  nlinarith

/-- For `k ≥ 2` the tilt and the slow rate take the closed forms `psi0 (k + 1) = 55.2 rho k^(-1/2)`
and `varpi k = 55.2 frakA (k - 1)^(1/2)`. -/
theorem Xi_summable_form_aux (frakA rho : ℕ → ℝ) (h : GapLaw frakA rho) (k : ℕ) (hk : 2 ≤ k) :
    psi0R frakA (steerR frakA rho) (k + 1) = 55.2 * rho k ^ (-(1 / 2 : ℝ)) ∧
    varpiR frakA (steerR frakA rho) k = 55.2 * frakA (k - 1) ^ (1 / 2 : ℝ) := by
  obtain ⟨-, -, hform, -, -, -⟩ := steer_small_facts_aux frakA rho h
  have hA := h.frakA_pos
  have hρ : 0 < rho k := lt_of_lt_of_le (by norm_num) (h.rho_floor k (by omega))
  refine ⟨?_, varpi_ratio_form_aux frakA rho h k hk⟩
  unfold psi0R
  rw [Nat.add_sub_cancel, hform k hk, h.mult k (by omega), Real.mul_rpow (hA _).le hρ.le]
  have e1 : frakA (k - 1) ^ (1 / 3 : ℝ) * frakA (k - 1) ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [Real.rpow_neg (hA _).le, mul_inv_cancel₀ (Real.rpow_pos_of_pos (hA _) _).ne']
  have e2 : rho k ^ (-(1 / 6 : ℝ)) * rho k ^ (-(1 / 3 : ℝ)) = rho k ^ (-(1 / 2 : ℝ)) := by cas
  calc 55.2 * frakA (k - 1) ^ (1 / 3 : ℝ) * rho k ^ (-(1 / 6 : ℝ)) *
        (frakA (k - 1) ^ (-(1 / 3 : ℝ)) * rho k ^ (-(1 / 3 : ℝ)))
      = 55.2 * (frakA (k - 1) ^ (1 / 3 : ℝ) * frakA (k - 1) ^ (-(1 / 3 : ℝ))) *
          (rho k ^ (-(1 / 6 : ℝ)) * rho k ^ (-(1 / 3 : ℝ))) := by ring
    _ = 55.2 * rho k ^ (-(1 / 2 : ℝ)) := by rw [e1, e2, mul_one]

/-- Under the gap law the series `∑ psi0 (n + 1) varpi n^j` converges for every power `j`. -/
theorem Xi_summable (frakA rho : ℕ → ℝ) (h : GapLaw frakA rho) (j : ℕ) :
    Summable (fun n ↦ psi0R frakA (steerR frakA rho) (n + 1) *
      varpiR frakA (steerR frakA rho) n ^ j) := by
  obtain ⟨hfloor, -, -, -, -, hnn⟩ := steer_small_facts_aux frakA rho h
  have hA := h.frakA_pos
  have hnn' : ∀ n, 0 ≤ psi0R frakA (steerR frakA rho) (n + 1) *
      varpiR frakA (steerR frakA rho) n ^ j := by
    intro n
    unfold psi0R varpiR
    exact mul_nonneg (mul_nonneg (hnn _) (Real.rpow_nonneg (hA _).le _))
      (pow_nonneg (mul_nonneg (hnn _) (Real.rpow_nonneg (hA _).le _)) j)
  have hdom : ∀ n, psi0R frakA (steerR frakA rho) (n + (j + 2) + 1) *
      varpiR frakA (steerR frakA rho) (n + (j + 2)) ^ j ≤
        55.2 ^ (j + 1) * (1e-5 : ℝ) ^ (n + 1) := by
    intro n
    obtain ⟨e1, e2⟩ := Xi_summable_form_aux frakA rho h (n + (j + 2)) (by omega)
    rw [e1, e2, show n + (j + 2) - 1 = n + j + 1 by omega]
    have hk1 : 1 ≤ n + j + 1 := by omega
    have ha := hA (n + j + 1)
    have ha1 : (1 : ℝ) ≤ frakA (n + j + 1) := le_trans (by norm_num) (hfloor _)
    have hρpos : 0 < rho (n + (j + 2)) := lt_of_lt_of_le (by norm_num) (h.rho_floor _ (by omega))
    have hgap := h.gap (n + j + 1) hk1
    rw [show n + j + 1 + 1 = n + (j + 2) by ring] at hgap
    have hE : 0 < Real.exp 67 * frakA (n + j + 1) ^ (2.5 + 3.17 * (((n + j + 1 : ℕ) : ℝ) - 1)) := by
      positivity
    have hr : rho (n + (j + 2)) ^ (-(1 / 2 : ℝ)) ≤
        frakA (n + j + 1) ^ (-((2.5 + 3.17 * (((n + j + 1 : ℕ) : ℝ) - 1)) / 2)) := by
      rw [Real.rpow_neg hρpos.le, Real.rpow_neg ha.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos ha _) ?_
      calc frakA (n + j + 1) ^ ((2.5 + 3.17 * (((n + j + 1 : ℕ) : ℝ) - 1)) / 2)
          = (frakA (n + j + 1) ^ (2.5 + 3.17 * (((n + j + 1 : ℕ) : ℝ) - 1))) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul ha.le]; ring_nf
        _ ≤ (Real.exp 67 * frakA (n + j + 1) ^ (2.5 + 3.17 * (((n + j + 1 : ℕ) : ℝ) - 1))) ^
            (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg ha.le _)
              (le_mul_of_one_le_left (Real.rpow_nonneg ha.le _) (Real.one_le_exp (by norm_num)))
                (by norm_num)
        _ ≤ rho (n + (j + 2)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hE.le hgap (by norm_num)
    have hp : (frakA (n + j + 1) ^ (1 / 2 : ℝ)) ^ j = frakA (n + j + 1) ^ ((j : ℝ) / 2) := by cas
    have hexp : (j : ℝ) / 2 + -((2.5 + 3.17 * (((n + j + 1 : ℕ) : ℝ) - 1)) / 2) ≤
        -((n : ℝ) + 1) := by
      grind
    have hpow : frakA (n + j + 1) ^ ((j : ℝ) / 2) *
        frakA (n + j + 1) ^ (-((2.5 + 3.17 * (((n + j + 1 : ℕ) : ℝ) - 1)) / 2)) ≤
          (1e-5 : ℝ) ^ (n + 1) := by
      rw [← Real.rpow_add ha]
      calc frakA (n + j + 1) ^ ((j : ℝ) / 2 + -((2.5 + 3.17 * (((n + j + 1 : ℕ) : ℝ) - 1)) / 2))
          ≤ frakA (n + j + 1) ^ (-((n : ℝ) + 1)) := Real.rpow_le_rpow_of_exponent_le ha1 hexp
        _ = (frakA (n + j + 1) ^ (n + 1))⁻¹ := by cas
        _ ≤ ((1e5 : ℝ) ^ (n + 1))⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (hfloor _) (n + 1))
        _ = (1e-5 : ℝ) ^ (n + 1) := by rw [← inv_pow]; norm_num
    have h0 : 0 ≤ (55.2 * frakA (n + j + 1) ^ (1 / 2 : ℝ)) ^ j := by positivity
    calc 55.2 * rho (n + (j + 2)) ^ (-(1 / 2 : ℝ)) * (55.2 * frakA (n + j + 1) ^ (1 / 2 : ℝ)) ^ j
        ≤ 55.2 * frakA (n + j + 1) ^ (-((2.5 + 3.17 * (((n + j + 1 : ℕ) : ℝ) - 1)) / 2)) *
            (55.2 * frakA (n + j + 1) ^ (1 / 2 : ℝ)) ^ j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num)) h0
      _ = 55.2 ^ (j + 1) * (frakA (n + j + 1) ^ ((j : ℝ) / 2) *
            frakA (n + j + 1) ^ (-((2.5 + 3.17 * (((n + j + 1 : ℕ) : ℝ) - 1)) / 2))) := by
          rw [mul_pow, hp]; ring
      _ ≤ 55.2 ^ (j + 1) * (1e-5 : ℝ) ^ (n + 1) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hgeo : Summable (fun n : ℕ ↦ (55.2 : ℝ) ^ (j + 1) * (1e-5 : ℝ) ^ (n + 1)) := by
    have := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1e-5) (by norm_num)).mul_left
      ((55.2 : ℝ) ^ (j + 1) * 1e-5)
    refine this.congr fun n ↦ ?_
    ring
  have htail : Summable (fun n ↦ psi0R frakA (steerR frakA rho) (n + (j + 2) + 1) *
      varpiR frakA (steerR frakA rho) (n + (j + 2)) ^ j) :=
    Summable.of_nonneg_of_le (fun n ↦ hnn' _) hdom hgeo
  exact (summable_nat_add_iff (j + 2)).1 htail

end Schedule
end Tower
end BoussinesqBlowup
