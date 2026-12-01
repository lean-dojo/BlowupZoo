/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets

public import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux2
import AffineCore.Skeleton.Framework.StageAux.ScheduleAuxS2
import CAS.CEGA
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
# The schedule fact S11

`sched_S11_of`: beyond the threshold `thresholdS11`, the clock law with S1, S3 and S5 implies the
schedule fact S11, that the tilt amplitudes and the products `varpi X` of tilt amplitude and steered
rate shrink by the factor `εs` from stage to stage. `sched_S11_core` does it from the cross carrier
condition `logGain (i + 2)^4 sig i^3 ≤ εs/2 · sig (i + 1)`, and `step_bound` is one step of the
comparison.
-/

public section

noncomputable section

open Real

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ScheduleItemsS2b

open ScheduleAux ScheduleAux2 ScheduleAuxS2

/-- One step of S11: under the tilt and rate relations and the cross carrier condition, the product
`varpi X` at the next stage is at most `εs` times the product at the current stage. -/
private theorem step_bound {L' s' σl σl1 σl2 L s εs : ℝ} (hε : 0 ≤ εs) (hσl : 0 < σl)
    (hσl1 : 0 < σl1)
    (hσl2 : 1 ≤ σl2) (hL : 1 ≤ L) (hL' : 0 ≤ L') (hs' : 0 ≤ s') (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    (ht' : s' * σl = L' * σl1) (ht : s * σl1 = L * σl2)
    (hrate : (1 - s ^ 2 / 6) * (L * σl2) ≤ σl1 * Real.sin s)
    (hcr : L' ^ 4 * σl1 ^ 3 ≤ εs / 2 * σl) :
    L' * s' * (L' * (σl * Real.sin s')) ≤ εs * (L * s * (L * (σl1 * Real.sin s))) := by
  have hsin' : Real.sin s' ≤ s' := Real.sin_le hs'
  have hs'eq : s' = L' * σl1 / σl := by grind
  have hseq : s = L * σl2 / σl1 := by grind
  have hLHS : L' * s' * (L' * (σl * Real.sin s')) ≤ L' ^ 4 * σl1 ^ 2 / σl := by
    calc L' * s' * (L' * (σl * Real.sin s')) ≤ L' * s' * (L' * (σl * s')) := by gcongr
      _ = L' ^ 4 * σl1 ^ 2 / σl := by grind
  have hκ : 1 / 2 ≤ 1 - s ^ 2 / 6 := by nlinarith
  have hRHS : (1 - s ^ 2 / 6) * L ^ 4 * σl2 ^ 2 / σl1 ≤ L * s * (L * (σl1 * Real.sin s)) := by
    have h1 : L * s * (L * (σl1 * Real.sin s)) = L ^ 2 * s * (σl1 * Real.sin s) := by ring
    have h2 : (1 - s ^ 2 / 6) * L ^ 4 * σl2 ^ 2 / σl1 =
        L ^ 2 * s * ((1 - s ^ 2 / 6) * (L * σl2)) := by grind
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hrate (by positivity)
  have hk : 1 / 2 ≤ (1 - s ^ 2 / 6) * L ^ 4 * σl2 ^ 2 := by
    have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
    have hσ2 : 1 ≤ σl2 ^ 2 := one_le_pow₀ hσl2
    calc (1 : ℝ) / 2 ≤ 1 - s ^ 2 / 6 := hκ
      _ = (1 - s ^ 2 / 6) * 1 * 1 := by ring
      _ ≤ (1 - s ^ 2 / 6) * L ^ 4 * σl2 ^ 2 := by gcongr
  have hmid : L' ^ 4 * σl1 ^ 2 / σl ≤ εs * ((1 - s ^ 2 / 6) * L ^ 4 * σl2 ^ 2 / σl1) := by
    rw [div_le_iff₀ hσl, show εs * ((1 - s ^ 2 / 6) * L ^ 4 * σl2 ^ 2 / σl1) * σl =
      εs * ((1 - s ^ 2 / 6) * L ^ 4 * σl2 ^ 2 * σl) / σl1 by ring, le_div_iff₀ hσl1]
    calc L' ^ 4 * σl1 ^ 2 * σl1 = L' ^ 4 * σl1 ^ 3 := by ring
      _ ≤ εs / 2 * σl := hcr
      _ = εs * (1 / 2) * σl := by ring
      _ ≤ εs * ((1 - s ^ 2 / 6) * L ^ 4 * σl2 ^ 2) * σl := by gcongr
      _ = εs * ((1 - s ^ 2 / 6) * L ^ 4 * σl2 ^ 2 * σl) := by ring
  calc L' * s' * (L' * (σl * Real.sin s')) ≤ L' ^ 4 * σl1 ^ 2 / σl := hLHS
    _ ≤ εs * ((1 - s ^ 2 / 6) * L ^ 4 * σl2 ^ 2 / σl1) := hmid
    _ ≤ εs * (L * s * (L * (σl1 * Real.sin s))) := mul_le_mul_of_nonneg_left hRHS hε

/-- The schedule fact S11 from the cross carrier conditions and the first-stage bound
`logGain 2^4 sig 0^2 ≤ εs sig 1`. -/
private theorem sched_S11_core (W : StageWindows) (P : DesignParams) (hP : P.Admissible) (εs : ℝ)
    (hε : 0 < εs) (hε2 : εs ≤ 1 / 2) (N1 : ℝ) (k : ℕ → ℕ) (sig : ℕ → ℝ) (m : ℕ)
    (hclk : SchedClockLaw W P N1 sig (m - 1)) (hS1 : SchedS1 εs sig m)
    (hS3 : SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m)
    (hS5 : SchedS5 W P εs N1 k m)
    (hE1 : 2 ≤ m → logGain P N1 k 2 ^ 2 * sig 0 ≤ εs * (P.cLam * P.Lambda1 * P.sStar) * sig 1)
    (hE2 : 2 ≤ m → logGain P N1 k 2 ^ 4 * sig 0 ^ 2 ≤ εs * sig 1)
    (hcross : ∀ i : ℕ, 1 ≤ i → i + 2 ≤ m →
      logGain P N1 k (i + 2) ^ 4 * sig i ^ 3 ≤ εs / 2 * sig (i + 1)) :
    sched_S11 P εs (rateAlong P N1 k sig) (steerRateAlong P N1 k) (tiltAmpAlong P N1 k sig) m := by
  have hσpos : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → 0 < sig j := fun j hj hjm ↦
    SchedClockLaw.pos hclk (j := j) hj (by omega)
  have hone : ∀ q : ℕ, q + 1 ≤ m → 1 ≤ sig q := hS1.2.1
  have hLpos : ∀ l : ℕ, 1 ≤ l → l ≤ m → 0 < logGain P N1 k l := fun l hl hlm ↦ (hS5.1 l hl hlm).1
  have hLge : ∀ l : ℕ, 1 ≤ l → l ≤ m → 1 ≤ logGain P N1 k l := by
    intro l hl hlm
    obtain ⟨_, h1, -⟩ := hS5.1 l hl hlm
    nlinarith
  have hS3a := hS3.1
  have hS3b := hS3.2.1
  have hw1 : TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) 1 =
      P.cLam * P.Lambda1 * P.sStar := by
    rfl
  have hwj : ∀ j : ℕ, 2 ≤ j → TimeRegularity.steerWeight P.cLam P.sStar
      (tiltAmpAlong P N1 k sig) j =
      tiltAmpAlong P N1 k sig j :=
    fun _ _ ↦ rfl
  have hXj : ∀ j : ℕ, 2 ≤ j →
      TimeRegularity.rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) j =
        logGain P N1 k j * (sig (j - 1) * Real.sin (tiltAlong P N1 k sig j)) := by
    intro j hj
    unfold TimeRegularity.rateX
    rw [steerRateAlong_eq P N1 k j hj, rateAlong_eq P N1 k sig j]
  have hX1 : TimeRegularity.rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) 1 =
      P.Lambda1 * (sig 0 * Real.sin P.sStar) := by
    rfl
  have hw1pos : 0 < P.cLam * P.Lambda1 * P.sStar :=
    mul_pos (mul_pos hP.cLam_pos hP.Lambda1_pos) hP.sStar_pos
  have hii : ∀ j : ℕ, 2 ≤ j → j ≤ m →
      0 < TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) j ∧
      TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) j ≤ εs := by
    intro j hj hjm
    rw [hwj j hj]
    obtain ⟨hs0, -, hϖ, hϖε, -⟩ := hS3a j hj hjm
    exact ⟨by rw [hϖ]; exact mul_pos (hLpos j (by omega) hjm) hs0, hϖε⟩
  have htilt2 : 2 ≤ m → tiltAlong P N1 k sig 2 * sig 1 = logGain P N1 k 2 * sig 0 := by
    intro hm2
    have := tilt_mul_clock (k := k) hclk 2 le_rfl hm2
    exact this
  have hi : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m →
      TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) (j + 1) ≤
      εs * TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) j := by
    intro j hj hjm
    rcases Nat.lt_or_ge j 2 with hj1 | hj2
    · have hjeq : j = 1 := by omega
      subst hjeq
      have hm2 : 2 ≤ m := hjm
      rw [hwj 2 le_rfl, hw1]
      obtain ⟨_, -, hϖ, -, -⟩ := hS3a 2 le_rfl hm2
      have hσ1 : 0 < sig 1 := hσpos 1 le_rfl hm2
      have key : tiltAmpAlong P N1 k sig 2 * sig 1 = logGain P N1 k 2 ^ 2 * sig 0 := by grind
      have h2 : tiltAmpAlong P N1 k sig 2 * sig 1 ≤
          εs * (P.cLam * P.Lambda1 * P.sStar) * sig 1 := by
        grind
      exact le_of_mul_le_mul_right h2 hσ1
    · rw [hwj (j + 1) (by omega), hwj j hj2]
      obtain ⟨hs0, -, hϖ, -, -⟩ := hS3a j hj2 (by omega)
      have hstep := hS3b (j + 1) (by omega) hjm
      rw [Nat.add_sub_cancel] at hstep
      have hL1 := hLge j (by omega) (by omega)
      calc tiltAmpAlong P N1 k sig (j + 1) ≤ εs * tiltAlong P N1 k sig j := hstep
        _ ≤ εs * (logGain P N1 k j * tiltAlong P N1 k sig j) := by cas
        _ = εs * tiltAmpAlong P N1 k sig j := by rw [hϖ]
  have hwnn : ∀ l : ℕ, 1 ≤ l → l ≤ m →
      0 ≤ TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) l := by
    grind
  have hiii : ∀ n : ℕ, n ≤ m →
      (1 - εs) * (∑ l ∈ Finset.Icc 1 n,
        TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) l) ≤
      TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) 1 := by
    intro n hn
    have hw1nn : 0 ≤ TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) 1 := by
      rw [hw1]; exact hw1pos.le
    set a : ℕ → ℝ := fun l ↦ if l ≤
        m then TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) l else 0 with ha
    have ha0 : a 1 ≤ TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) 1 := by
      simp only [ha]
      split_ifs
      · exact le_rfl
      · exact hw1nn
    have hstep : ∀ l : ℕ, 1 ≤ l → a (l + 1) ≤ εs * a l := by
      intro l hl
      simp only [ha]
      by_cases h1 : l + 1 ≤ m
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
        exact hi l hl h1
      · rw [ite_eq_right h1]
        split_ifs with h2
        · exact mul_nonneg hε.le (hwnn l hl h2)
        · simp
    have hsum := geom_sum_le (a := a) (n₀ := 1)
        (c := TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) 1)
        (r := εs) ha0 hw1nn hε.le
      (by linarith) hstep n
    have heq : ∑ l ∈ Finset.Icc 1 n, TimeRegularity.steerWeight P.cLam P.sStar
        (tiltAmpAlong P N1 k sig)
        l = ∑ l ∈ Finset.Icc 1 n, a l :=
      Finset.sum_congr rfl (fun l hl ↦ by grind)
    rw [heq, mul_comm]
    exact (le_div_iff₀ (by linarith)).1 hsum
  have hiv : 1 ≤ m → TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) 1 *
      TimeRegularity.rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) 1 ≤
      TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) 1 *
      (P.Lambda1 * (P.sStar * P.sigma0)) := by
    intro _
    rw [hw1, hX1, clock_zero hclk]
    have hsin : Real.sin P.sStar ≤ P.sStar := Real.sin_le hP.sStar_pos.le
    have h1 : Real.sqrt P.A0 * Real.sin P.sStar ≤ P.sStar * P.sigma0 := by
      rw [show P.sigma0 = Real.sqrt P.A0 from rfl, mul_comm P.sStar]
      exact mul_le_mul_of_nonneg_left hsin (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hP.Lambda1_pos.le) hw1pos.le
  have hva : 2 ≤ m → TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) 2 *
      TimeRegularity.rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) 2 ≤ εs := by
    intro hm2
    rw [hwj 2 le_rfl, hXj 2 le_rfl, show (2 : ℕ) - 1 = 1 from rfl]
    obtain ⟨hs0, -, hϖ, -, -⟩ := hS3a 2 le_rfl hm2
    have hσ1 : 0 < sig 1 := hσpos 1 le_rfl hm2
    have hs_eq : tiltAlong P N1 k sig 2 = logGain P N1 k 2 * sig 0 / sig 1 := by rfl
    have hsin : Real.sin (tiltAlong P N1 k sig 2) ≤ tiltAlong P N1 k sig 2 := Real.sin_le hs0.le
    have hL0 : 0 ≤ logGain P N1 k 2 := (hLpos 2 (by norm_num) hm2).le
    rw [hϖ]
    calc logGain P N1 k 2 * tiltAlong P N1 k sig 2 *
          (logGain P N1 k 2 * (sig 1 * Real.sin (tiltAlong P N1 k sig 2))) ≤
        logGain P N1 k 2 * tiltAlong P N1 k sig 2 *
          (logGain P N1 k 2 * (sig 1 * tiltAlong P N1 k sig 2)) := by gcongr
      _ = logGain P N1 k 2 ^ 4 * sig 0 ^ 2 / sig 1 := by grind
      _ ≤ εs := by
          rw [div_le_iff₀ hσ1]
          exact hE2 hm2
  have hvb : ∀ l : ℕ, 2 ≤ l → l + 1 ≤ m →
      TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) (l + 1) *
      TimeRegularity.rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) (l + 1) ≤
      εs * (TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) l *
        TimeRegularity.rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) l) := by
    intro l hl hlm
    rw [hwj (l + 1) (by omega), hwj l hl, hXj (l + 1) (by omega), hXj l hl, Nat.add_sub_cancel]
    obtain ⟨hs0', -, hϖ', -, -⟩ := hS3a (l + 1) (by omega) hlm
    obtain ⟨hs0, hsε, hϖ, -, -⟩ := hS3a l hl (by omega)
    have hσl : 0 < sig l := hσpos l (by omega) hlm
    have hσl1 : 0 < sig (l - 1) := hσpos (l - 1) (by omega) (by omega)
    have hσl2 : 1 ≤ sig (l - 2) := hone (l - 2) (by omega)
    have hLl : 1 ≤ logGain P N1 k l := hLge l (by omega) (by omega)
    have hLl' : 0 ≤ logGain P N1 k (l + 1) := (hLpos (l + 1) (by omega) hlm).le
    have ht' : tiltAlong P N1 k sig (l + 1) * sig l = logGain P N1 k (l + 1) * sig (l - 1) := by
      have := tilt_mul_clock (k := k) hclk (l + 1) (by omega) hlm
      rwa [Nat.add_sub_cancel, show l + 1 - 2 = l - 1 by omega] at this
    have ht : tiltAlong P N1 k sig l * sig (l - 1) = logGain P N1 k l * sig (l - 2) :=
      tilt_mul_clock (k := k) hclk l hl (by omega)
    have hrate : (1 - tiltAlong P N1 k sig l ^ 2 / 6) * (logGain P N1 k l * sig (l - 2)) ≤
        sig (l - 1) * Real.sin (tiltAlong P N1 k sig l) :=
      stageRate_ge P l hl (logGain P N1 k l) (sig (l - 2)) (sig (l - 1)) (by linarith)
        (by linarith) hσl1
    have hcr : logGain P N1 k (l + 1) ^ 4 * sig (l - 1) ^ 3 ≤ εs / 2 * sig l := by grind
    rw [hϖ', hϖ]
    exact step_bound hε.le hσl hσl1 hσl2 hLl hLl' hs0'.le hs0.le (hsε.trans hε2) ht' ht hrate hcr
  have hvc : ∀ l : ℕ, 2 ≤ l → l ≤ m →
      TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) l *
      TimeRegularity.rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) l ≤ εs ^ (l - 1) := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base =>
        intro hm2
        rw [show 2 - 1 = 1 from rfl, pow_one]
        exact hva hm2
    | succ n hn ih =>
        intro hnm
        calc TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) (n + 1) *
              TimeRegularity.rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) (n + 1) ≤
              εs * (TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) n *
                TimeRegularity.rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k)
                    n) := hvb n hn hnm
          _ ≤ εs * εs ^ (n - 1) := mul_le_mul_of_nonneg_left (ih (by omega)) hε.le
          _ = εs ^ (n + 1 - 1) := by grind
  exact ⟨hi, hii, hiii, hiv, hva, hvb, hvc⟩

/-- From `K x^n e^{-a x} ≤ ε`, `K x^n ≤ ε e^{a x}`. -/
private theorem le_mul_exp_of_small {K a ε x : ℝ} {n : ℕ}
    (h : K * x ^ n * Real.exp (-(a * x)) ≤ ε) :
    K * x ^ n ≤ ε * Real.exp (a * x) := by
  have hpos : 0 < Real.exp (a * x) := Real.exp_pos _
  have h1 : K * x ^ n * Real.exp (-(a * x)) * Real.exp (a * x) ≤ ε * Real.exp (a * x) :=
    mul_le_mul_of_nonneg_right h hpos.le
  have h2 : Real.exp (-(a * x)) * Real.exp (a * x) = 1 := by cas
  calc K * x ^ n = K * x ^ n * (Real.exp (-(a * x)) * Real.exp (a * x)) := by rw [h2, mul_one]
    _ = K * x ^ n * Real.exp (-(a * x)) * Real.exp (a * x) := by ring
    _ ≤ ε * Real.exp (a * x) := h1

/-- The threshold for S11. -/
private def thresholdS11 (W : StageWindows) (P : DesignParams) (εs : ℝ) : ℝ :=
  max (masterThreshold W P εs)
    (max (thresholdPow ((Q P 2 : ℝ) ^ 4 * Real.sqrt P.A0) (beta / 2)
        (εs * (P.cLam * P.Lambda1 * P.sStar) * Real.sqrt W.cSig) 2)
      (thresholdPow ((Q P 2 : ℝ) ^ 8 * P.A0) (beta / 2) (εs * Real.sqrt W.cSig) 4))

/-- Beyond some `Nstar`, the clock law with S1, S3 and S5 implies the schedule fact S11. -/
theorem sched_S11_of (W : StageWindows) (hW : W.Valid) (P : DesignParams) (hP : P.Admissible)
    (εs : ℝ) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2) :
    ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k → ∀ sig : ℕ → ℝ, ∀ m : ℕ,
      SchedClockLaw W P N1 sig (m - 1) →
      SchedS1 εs sig m →
      SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m →
      SchedS5 W P εs N1 k m →
      sched_S11 P εs (rateAlong P N1 k sig) (steerRateAlong P N1 k)
        (tiltAmpAlong P N1 k sig) m := by
  refine ⟨Real.exp (thresholdS11 W P εs), fun N1 hN1 k hk sig m hclk hS1 hS3 hS5 ↦ ?_⟩
  have hT2 : 2 ≤ masterThreshold W P εs := (masterThreshold_ge W P εs).1
  have hT0 : 0 ≤ thresholdS11 W P εs := le_trans (by linarith) (le_max_left _ _)
  obtain ⟨h1, hlog⟩ := first_carrier_large hT0 hN1
  have hy : masterThreshold W P εs ≤ Real.log N1 := (le_max_left _ _).trans hlog
  have hx1 : thresholdPow ((Q P 2 : ℝ) ^ 4 * Real.sqrt P.A0) (beta / 2)
      (εs * (P.cLam * P.Lambda1 * P.sStar) * Real.sqrt W.cSig) 2 ≤ Real.log N1 :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlog
  have hx2 : thresholdPow ((Q P 2 : ℝ) ^ 8 * P.A0) (beta / 2) (εs * Real.sqrt W.cSig) 4 ≤
      Real.log N1 :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlog
  have hA0 : 0 < P.A0 := lt_of_lt_of_le one_pos hP.one_le_A0
  have hQ2 : (1 : ℝ) ≤ (Q P 2 : ℝ) := by exact_mod_cast one_le_Q P 2 (by norm_num)
  have hc : 0 < Real.sqrt W.cSig := Real.sqrt_pos.2 (cSig_pos W)
  have hβ : (0 : ℝ) < beta / 2 := by unfold beta; norm_num
  have hN1eq : N P N1 1 = N1 := rfl
  have hσ1 : 2 ≤ m → Real.sqrt W.cSig * Real.exp (beta / 2 * Real.log N1) ≤ sig 1 := by
    intro hm2
    obtain ⟨hpos, hlo, -⟩ := hclk.2 1 le_rfl (by omega)
    rw [hN1eq] at hlo
    exact clock_lower_exp W.cSig N1 (sig 1) beta (cSig_pos W).le (by linarith) hpos.le hlo
  have hL2 : 2 ≤ m → 0 ≤ logGain P N1 k 2 ∧ logGain P N1 k 2 ≤ (Q P 2 : ℝ) ^ 2 * Real.log N1 := by
    intro hm2
    have hb := ((hS3.2.2 2 (by norm_num) hm2).2.2 le_rfl).2
    rw [show (2 : ℕ) - 1 = 1 from rfl, hN1eq] at hb
    exact ⟨(hS5.1 2 (by norm_num) hm2).1.le, hb⟩
  refine sched_S11_core W P hP εs hε hε2 N1 k sig m hclk hS1 hS3 hS5 ?_ ?_
    (cross_carrier hW hP hε hk h1 hy hclk)
  · intro hm2
    obtain ⟨hL0, hL⟩ := hL2 hm2
    have hsmall := le_mul_exp_of_small (small_of_threshold _ _ _ _ 2 (by positivity) hβ
      (mul_pos (mul_pos hε (mul_pos (mul_pos hP.cLam_pos hP.Lambda1_pos) hP.sStar_pos)) hc) hx1)
    rw [clock_zero hclk]
    calc logGain P N1 k 2 ^ 2 * Real.sqrt P.A0
        ≤ ((Q P 2 : ℝ) ^ 2 * Real.log N1) ^ 2 * Real.sqrt P.A0 := by gcongr
      _ = (Q P 2 : ℝ) ^ 4 * Real.sqrt P.A0 * Real.log N1 ^ 2 := by ring
      _ ≤ εs * (P.cLam * P.Lambda1 * P.sStar) * Real.sqrt W.cSig *
          Real.exp (beta / 2 * Real.log N1) := hsmall
      _ = εs * (P.cLam * P.Lambda1 * P.sStar) *
          (Real.sqrt W.cSig * Real.exp (beta / 2 * Real.log N1)) := by ring
      _ ≤ εs * (P.cLam * P.Lambda1 * P.sStar) * sig 1 := by
          have : 0 ≤ εs * (P.cLam * P.Lambda1 * P.sStar) :=
            mul_nonneg hε.le (mul_pos (mul_pos hP.cLam_pos hP.Lambda1_pos) hP.sStar_pos).le
          exact mul_le_mul_of_nonneg_left (hσ1 hm2) this
  · intro hm2
    obtain ⟨hL0, hL⟩ := hL2 hm2
    have hsmall := le_mul_exp_of_small (small_of_threshold _ _ _ _ 4 (by positivity) hβ
      (mul_pos hε hc) hx2)
    rw [clock_zero hclk, Real.sq_sqrt hA0.le]
    calc logGain P N1 k 2 ^ 4 * P.A0
        ≤ ((Q P 2 : ℝ) ^ 2 * Real.log N1) ^ 4 * P.A0 := by gcongr
      _ = (Q P 2 : ℝ) ^ 8 * P.A0 * Real.log N1 ^ 4 := by ring
      _ ≤ εs * Real.sqrt W.cSig * Real.exp (beta / 2 * Real.log N1) := hsmall
      _ = εs * (Real.sqrt W.cSig * Real.exp (beta / 2 * Real.log N1)) := by ring
      _ ≤ εs * sig 1 := mul_le_mul_of_nonneg_left (hσ1 hm2) hε.le

end ScheduleItemsS2b
end StageAux
end Skeleton
end AffineCore
