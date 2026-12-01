/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.PeriodOrbits

/-!
# A node sum of squares over the period as a sum over the rows of a quarter period

## Motivation

The rule on the full period integrates over `[0, π/2]` a square of a table that has no parity
about `β = 0`. If the table is a sum of a part that is odd and a part that is even about `0`,
both odd about `π/2`, which values on `(0, π/2)` does the rule use, and with which weights?

## The idea

The `4 (H + 1)` nodes of the period are four fixed nodes and `H` orbits `β`, `π - β`, `π + β`,
`2π - β` (`sum_periodNodes_eq_orbits`). At `π - β` both parts change sign. At `π + β` the even
part changes sign and the odd part does not. At `2π - β` the odd part changes sign and the even
part does not. So the square of the sum is the same at `β` and `π - β`, and at the other two
points it is the square of the difference of the parts. At the four fixed nodes both parts
vanish. The rule is therefore a sum over the rows `β_j` in `(0, π/2)` of two squares with two
weights. The two weights of a row add up to the trapezoid weight `π / (2 (H + 1))`, because for
a table with both parts even about `0` the rule must be the trapezoid rule.

The second weight has both signs. For an upper bound of the sum it is enough to know numbers
above the first weight and above the positive part of the second, and to bound the square of
the difference by the square of the sum and the square of the odd part:
`(x - y)² ≤ 2 (x + y)² + 8 x²`.

## Main results

* `orbitNode`, `orbitPlusWeight`, `orbitMinusWeight`: the angle and the two weights of a row.
* `sum_periodNodes_sq_eq_orbits` (all tables with the parities named, all weights `W`, all
  finite sets of components and of nodes in `θ`): the node sum by orbits.
* `orbitPlusWeight_add_orbitMinusWeight` (all `H`, all rows `j < H`): the two weights add up to
  `π / (2 (H + 1))`.
* `sum_orbit_forms_le` (all real sequences with the stated signs): the upper bound.

## Relations

`sum_periodNodes_eq_orbits`, `TrigPoly2.eval_pi_sub_of_parity`, `eval_pi_add_of_parity`,
`eval_two_pi_sub_of_parity` (`PeriodOrbits.lean`), `quarterPeriodWeight`,
`trapezoidFactor_mul_periodRuleWeight_add` (`PeriodRule.lean`), `cosineRuleWeight`,
`quarterCosineMoment` (SymLean). `Exact/Transport/RawForcing.lean` uses the three theorems for
the forcing fields of (4.83). The mass of a stored odd field
(`Exact/Odd/ResidualRule.lean`) has the same two parts with the roles of the signs exchanged.

## What stays open

No sign of `orbitPlusWeight` is proved. It is positive in every case computed (floating point),
and the certificate does not need it.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Finset CAS.Analysis TrigPoly2

/-- The angle of the row `j` of the rule with `4 (H + 1)` nodes on the period:
`(j + 1) π / (2 (H + 1))`, in `(0, π/2)` for `j < H`. -/
def orbitNode (H j : ℕ) : ℝ := ((j + 1 : ℕ) : ℝ) * Real.pi / ((2 * (H + 1) : ℕ) : ℝ)

/-- The weight of the two nodes `β` and `π - β` of the orbit of the row `j`. -/
def orbitPlusWeight (H j : ℕ) : ℝ :=
  quarterPeriodWeight (2 * (H + 1)) (j + 1) +
    quarterPeriodWeight (2 * (H + 1)) (2 * (H + 1) - (j + 1))

/-- The weight of the two nodes `π + β` and `2π - β` of the orbit of the row `j`. -/
def orbitMinusWeight (H j : ℕ) : ℝ :=
  quarterPeriodWeight (2 * (H + 1)) (2 * (H + 1) + (j + 1)) +
    quarterPeriodWeight (2 * (H + 1)) (4 * (H + 1) - (j + 1))

/-- A table odd about `β = π/2` vanishes at `β = π/2`. -/
theorem TrigPoly2.eval_pi_div_two_of_parityAtβ_pi_div_two_false {Mβ Mθ : ℕ}
    {p : TrigPoly2 Mβ Mθ ℝ} (hp : ParityAtβ (Real.pi / 2) false p) (θ : ℝ) :
    p.eval (Real.pi / 2) θ = 0 := by
  have h := hp θ (Real.pi / 2)
  rw [show 2 * (Real.pi / 2) - Real.pi / 2 = Real.pi / 2 by ring] at h
  simp only [Bool.cond_false] at h
  linarith

/-- **A node sum of squares over the period, by orbits, for a sum of two parts.** Let the tables
`a c` be odd about `β = 0`, the tables `b c` even about `β = 0` and zero at `β = 0`, and all of
them odd about `β = π/2`. Then for all weights `W`, all `H` and all weights `ω` and angles `ϑ` in
`θ`, the sum over the `4 (H + 1)` nodes of the period of `W` times the weighted squares of
`a + b` is the sum over the rows `j < H` of the two weights of the orbit times the weighted
squares of `a + b` and of `a - b` at the row. -/
theorem sum_periodNodes_sq_eq_orbits {ι κ : Type*} (s : Finset ι) (t : Finset κ) {Mβ Mθ : ℕ}
    (a b : ι → TrigPoly2 Mβ Mθ ℝ) (ha0 : ∀ c ∈ s, ParityAtβ 0 false (a c))
    (haπ : ∀ c ∈ s, ParityAtβ (Real.pi / 2) false (a c))
    (hb0 : ∀ c ∈ s, ParityAtβ 0 true (b c))
    (hbπ : ∀ c ∈ s, ParityAtβ (Real.pi / 2) false (b c))
    (hbz : ∀ c ∈ s, ∀ θ, (b c).eval 0 θ = 0) (H : ℕ) (W : ℕ → ℝ) (ω ϑ : κ → ℝ) :
    ∑ i ∈ range (2 * (2 * (H + 1))), W i * ∑ m ∈ t, ω m * ∑ c ∈ s,
        ((a c).eval (i * Real.pi / (2 * (H + 1) : ℕ)) (ϑ m) +
          (b c).eval (i * Real.pi / (2 * (H + 1) : ℕ)) (ϑ m)) ^ 2 =
      ∑ j ∈ range H,
        ((W (j + 1) + W (2 * (H + 1) - (j + 1))) * ∑ m ∈ t, ω m * ∑ c ∈ s,
            ((a c).eval (orbitNode H j) (ϑ m) + (b c).eval (orbitNode H j) (ϑ m)) ^ 2 +
          (W (2 * (H + 1) + (j + 1)) + W (4 * (H + 1) - (j + 1))) * ∑ m ∈ t, ω m * ∑ c ∈ s,
            ((a c).eval (orbitNode H j) (ϑ m) - (b c).eval (orbitNode H j) (ϑ m)) ^ 2) := by
  -- the two forms of a row, as functions of `β`
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ β, g β = ∑ m ∈ t, ω m * ∑ c ∈ s,
      ((a c).eval β (ϑ m) + (b c).eval β (ϑ m)) ^ 2 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : ℝ → ℝ, ∀ β, g' β = ∑ m ∈ t, ω m * ∑ c ∈ s,
      ((a c).eval β (ϑ m) - (b c).eval β (ϑ m)) ^ 2 := ⟨_, fun _ ↦ rfl⟩
  -- the values of the two parts at the three reflected points
  have ea1 : ∀ c ∈ s, ∀ β θ, (a c).eval (Real.pi - β) θ = -(a c).eval β θ := fun c hc β θ ↦ by
    rw [eval_pi_sub_of_parity (haπ c hc)]
    simp
  have eb1 : ∀ c ∈ s, ∀ β θ, (b c).eval (Real.pi - β) θ = -(b c).eval β θ := fun c hc β θ ↦ by
    rw [eval_pi_sub_of_parity (hbπ c hc)]
    simp
  have ea2 : ∀ c ∈ s, ∀ β θ, (a c).eval (Real.pi + β) θ = (a c).eval β θ := fun c hc β θ ↦ by
    rw [eval_pi_add_of_parity (ha0 c hc) (haπ c hc)]
    simp
  have eb2 : ∀ c ∈ s, ∀ β θ, (b c).eval (Real.pi + β) θ = -(b c).eval β θ := fun c hc β θ ↦ by
    rw [eval_pi_add_of_parity (hb0 c hc) (hbπ c hc)]
    simp
  have ea3 : ∀ c ∈ s, ∀ β θ, (a c).eval (2 * Real.pi - β) θ = -(a c).eval β θ :=
    fun c hc β θ ↦ by
      rw [eval_two_pi_sub_of_parity (ha0 c hc) (haπ c hc)]
      simp
  have eb3 : ∀ c ∈ s, ∀ β θ, (b c).eval (2 * Real.pi - β) θ = (b c).eval β θ :=
    fun c hc β θ ↦ by
      rw [eval_two_pi_sub_of_parity (hb0 c hc) (hbπ c hc)]
      simp
  -- the forms at the three reflected points
  have hsub : ∀ β, g (Real.pi - β) = g β := fun β ↦ by
    rw [hg, hg]
    refine sum_congr rfl fun m _ ↦ ?_
    congr 1
    refine sum_congr rfl fun c hc ↦ ?_
    rw [ea1 c hc, eb1 c hc]
    ring
  have hadd : ∀ β, g (Real.pi + β) = g' β := fun β ↦ by
    rw [hg, hg']
    refine sum_congr rfl fun m _ ↦ ?_
    congr 1
    refine sum_congr rfl fun c hc ↦ ?_
    rw [ea2 c hc, eb2 c hc]
    ring
  have htwo : ∀ β, g (2 * Real.pi - β) = g' β := fun β ↦ by
    rw [hg, hg']
    refine sum_congr rfl fun m _ ↦ ?_
    congr 1
    refine sum_congr rfl fun c hc ↦ ?_
    rw [ea3 c hc, eb3 c hc]
    ring
  -- the four fixed nodes
  have hz0 : ∀ m, ∑ c ∈ s, ((a c).eval 0 (ϑ m) + (b c).eval 0 (ϑ m)) ^ 2 = 0 := fun m ↦
    sum_eq_zero fun c hc ↦ by
      rw [eval_zero_of_parityAtβ_zero_false (ha0 c hc), hbz c hc]
      norm_num
  have g0 : g 0 = 0 := by
    rw [hg]
    exact sum_eq_zero fun m _ ↦ by rw [hz0 m, mul_zero]
  have hz1 : ∀ m, ∑ c ∈ s, ((a c).eval (Real.pi / 2) (ϑ m) +
      (b c).eval (Real.pi / 2) (ϑ m)) ^ 2 = 0 := fun m ↦
    sum_eq_zero fun c hc ↦ by
      rw [eval_pi_div_two_of_parityAtβ_pi_div_two_false (haπ c hc),
        eval_pi_div_two_of_parityAtβ_pi_div_two_false (hbπ c hc)]
      norm_num
  have g1 : g (Real.pi / 2) = 0 := by
    rw [hg]
    exact sum_eq_zero fun m _ ↦ by rw [hz1 m, mul_zero]
  have hz1' : ∀ m, ∑ c ∈ s, ((a c).eval (Real.pi / 2) (ϑ m) -
      (b c).eval (Real.pi / 2) (ϑ m)) ^ 2 = 0 := fun m ↦
    sum_eq_zero fun c hc ↦ by
      rw [eval_pi_div_two_of_parityAtβ_pi_div_two_false (haπ c hc),
        eval_pi_div_two_of_parityAtβ_pi_div_two_false (hbπ c hc)]
      norm_num
  have g1' : g' (Real.pi / 2) = 0 := by
    rw [hg']
    exact sum_eq_zero fun m _ ↦ by rw [hz1' m, mul_zero]
  have g2 : g Real.pi = 0 := by
    have h := hsub 0
    rw [sub_zero] at h
    rw [h, g0]
  have g3 : g (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, hadd, g1']
  -- the sum over the period, by orbits
  have hL : ∀ i : ℕ, ∑ m ∈ t, ω m * ∑ c ∈ s,
      ((a c).eval (i * Real.pi / (2 * (H + 1) : ℕ)) (ϑ m) +
        (b c).eval (i * Real.pi / (2 * (H + 1) : ℕ)) (ϑ m)) ^ 2 =
      g (i * Real.pi / (2 * (H + 1) : ℕ)) := fun i ↦ (hg _).symm
  simp only [hL]
  rw [sum_periodNodes_eq_orbits H W g, g0, g1, g2, g3]
  simp only [mul_zero, add_zero, zero_add]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold orbitNode
  rw [hsub, hadd, htwo, hg, hg']
  ring

/-- **The four weights of an orbit add up to the trapezoid weight**: for every `H` and every
row `j < H`, `orbitPlusWeight H j + orbitMinusWeight H j = π / (2 (H + 1))`. The nodes `i` and
`2N - i` carry together the weight of the cosine rule at `i` (`N = 2 (H + 1)`), and the cosine
rules at `i` and `N - i` add up to the term of the moment `π/2` of the constant, because the
moments of the even frequencies vanish and the cosines of the odd ones cancel. -/
theorem orbitPlusWeight_add_orbitMinusWeight {H j : ℕ} (hj : j < H) :
    orbitPlusWeight H j + orbitMinusWeight H j = Real.pi / ((2 * (H + 1) : ℕ) : ℝ) := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * (H + 1) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = j + 1 := ⟨_, rfl⟩
  have hN0 : 0 < N := by omega
  have hn0 : n ≠ 0 := by omega
  have hnN : n ≤ N := by omega
  have hnN' : n ≠ N := by omega
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
  have t1 : trapezoidFactor N n = 1 := by
    unfold trapezoidFactor
    rw [ite_eq_right (by omega)]
  have t2 : trapezoidFactor N (N - n) = 1 := by
    unfold trapezoidFactor
    rw [ite_eq_right (by omega)]
  have e1 := trapezoidFactor_mul_periodRuleWeight_add hN0 quarterCosineMoment quarterSineMoment
    hnN
  have e2 := trapezoidFactor_mul_periodRuleWeight_add hN0 quarterCosineMoment quarterSineMoment
    (Nat.sub_le N n)
  rw [t1, one_mul] at e1
  rw [t2, one_mul, show 2 * N - (N - n) = N + n by omega] at e2
  have hsum : orbitPlusWeight H j + orbitMinusWeight H j =
      cosineRuleWeight N quarterCosineMoment n +
        cosineRuleWeight N quarterCosineMoment (N - n) := by
    rw [← e1, ← e2, orbitPlusWeight, orbitMinusWeight, ← hN, ← hn,
      show 4 * (H + 1) - n = 2 * N - n by omega]
    unfold quarterPeriodWeight
    ring
  -- every frequency but `0` drops out of the sum of the two cosine rules
  have hterm : ∀ k ∈ range (N + 1), k ≠ 0 →
      trapezoidFactor N k * quarterCosineMoment k * Real.cos (n * (k * Real.pi / N)) +
        trapezoidFactor N k * quarterCosineMoment k *
          Real.cos (((N - n : ℕ) : ℝ) * (k * Real.pi / N)) = 0 := by
    intro k _ hk
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
    · have hμ : quarterCosineMoment (m + m) = 0 := by
        unfold quarterCosineMoment
        rw [ite_eq_right hk, show ((m + m : ℕ) : ℝ) * Real.pi / 2 = m * Real.pi by push_cast; ring,
          Real.sin_nat_mul_pi, zero_div]
      rw [hμ]
      ring
    · have hNk : (N : ℝ) * (k * Real.pi / N) = k * Real.pi := by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hNr]
      have hx : ((N - n : ℕ) : ℝ) * (k * Real.pi / N) =
          k * Real.pi - n * (k * Real.pi / N) := by
        rw [Nat.cast_sub hnN, sub_mul, hNk]
      have hc : Real.cos (((N - n : ℕ) : ℝ) * (k * Real.pi / N)) =
          -Real.cos (n * (k * Real.pi / N)) := by
        rw [hx, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, hodd.neg_one_pow]
        ring
      rw [hc]
      ring
  rw [hsum, cosineRuleWeight, cosineRuleWeight]
  simp only [t1, t2, mul_one]
  rw [← mul_add, ← sum_add_distrib, sum_eq_single_of_mem 0 (mem_range.mpr (by omega)) hterm]
  simp only [trapezoidFactor_zero, quarterCosineMoment, ite_true,
    Nat.cast_zero, zero_mul, zero_div, mul_zero, Real.cos_zero, mul_one]
  rw [← hN]
  ring

/-- **An upper bound of an orbit sum with a small second weight.** For nonnegative numbers
`Qp j`, `Qm j`, `Q0 j` with `Qm j ≤ 2 Qp j + 8 Q0 j`, weights `wp`, `wm` of any sign and numbers
`a j ≥ wp j + 2 max (wm j) 0`, `b j ≥ 8 max (wm j) 0`:
`∑ⱼ (wp j Qp j + wm j Qm j) ≤ ∑ⱼ (a j Qp j + b j Q0 j)`. -/
theorem sum_orbit_forms_le (H : ℕ) (wp wm a b Qp Qm Q0 : ℕ → ℝ) (hQp : ∀ j < H, 0 ≤ Qp j)
    (hQm : ∀ j < H, 0 ≤ Qm j) (hQ0 : ∀ j < H, 0 ≤ Q0 j)
    (hsplit : ∀ j < H, Qm j ≤ 2 * Qp j + 8 * Q0 j)
    (ha : ∀ j < H, wp j + 2 * max (wm j) 0 ≤ a j) (hb : ∀ j < H, 8 * max (wm j) 0 ≤ b j) :
    ∑ j ∈ range H, (wp j * Qp j + wm j * Qm j) ≤ ∑ j ∈ range H, (a j * Qp j + b j * Q0 j) := by
  refine sum_le_sum fun j hj ↦ ?_
  have hj' := mem_range.mp hj
  have hmax0 : 0 ≤ max (wm j) 0 := le_max_right _ _
  have s1 : wm j * Qm j ≤ max (wm j) 0 * Qm j :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (hQm j hj')
  have s2 : max (wm j) 0 * Qm j ≤ max (wm j) 0 * (2 * Qp j + 8 * Q0 j) :=
    mul_le_mul_of_nonneg_left (hsplit j hj') hmax0
  have s3 : (wp j + 2 * max (wm j) 0) * Qp j ≤ a j * Qp j :=
    mul_le_mul_of_nonneg_right (ha j hj') (hQp j hj')
  have s4 : 8 * max (wm j) 0 * Q0 j ≤ b j * Q0 j :=
    mul_le_mul_of_nonneg_right (hb j hj') (hQ0 j hj')
  have e : wp j * Qp j + max (wm j) 0 * (2 * Qp j + 8 * Q0 j) =
      (wp j + 2 * max (wm j) 0) * Qp j + 8 * max (wm j) 0 * Q0 j := by ring
  linarith

end PDE.Analysis
