/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.SawtoothPrograms
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.IntervalPeriodNodes
public import Upstream.SymLean.Numerics.PiDecimals
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeights
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Tactic.LinearCombination

/-!
# The weights of an interval between two nodes from the table of the mesh

## Motivation

The norms off a ball that the bound (4.78) of Hou, Wang and Yang needs (arXiv:2509.25116v3,
p. 43) are integrals over an interval of the compactified radius between two nodes of the mesh,
so they are sums over the nodes with the weights `intervalPeriodWeight`. Which natural-number
program, on the stored words of the sines of the mesh, encloses such a weight, and how wide is
the enclosure?

## The idea

With `N = 2 NB`, the weight of the node `j` for the interval from `a₁ π / N` to `a₂ π / N` is
`(1/N) ((a₂ - a₁) π / (2N) + S(m₂ π / N) - S(m₁ π / N))`, where `S` is the truncated sawtooth
sum `∑_{1 ≤ k ≤ N} h_k sin (k x) / k` and `m_i + j ≡ a_i` modulo `2N`
(`intervalPeriodWeight_nodes`). So one row of numbers, one for each point `m π / N` of the
period, serves every weight of every interval between two nodes. The program `sawtoothWordSum`
adds up the quotients `2 h_k w_k 2^g / k`, `1 ≤ k ≤ N`, each rounded down, where `w_k` is the
stored word of `sin (k m π / N)` (offset `2^63`, scale `2^62`). In a difference of two such sums
the offsets cancel term by term, because the factor of the term `k` does not depend on `m`.
What is left is `2^(63 + g)` times the difference of the two sawtooth sums, up to the `N`
floors of each sum, each less than `1`, and the errors `2^-62` of the words, which cost
`∑ 2^(g + 2) / k` for the two sums together. The two integer ends of a weight over the
denominator `2 N² · 10^20 · 2^(63 + g)` come from two stored sums, the number `a₂ - a₁` of
mesh steps of the interval and the 20 decimals of `π`.

## Main results

All for every mesh `NB > 0` of the table (the rule has `N = 2 NB`), every table that holds
`trigTable NB 62`, every number `g` of guard bits and all points and nodes (scope: all).

* `sawtoothWordSum_eq_periodSumDown`: the program `sawtoothWordSum` (`SawtoothPrograms.lean`) is
  a rounded sum of `EigenResidual.PeriodWeights`.
* `periodSum_le_periodSumDown_add` (all `N`, `g`, `f`): the exact sum of the quotients is at
  most the rounded sum plus `N`.
* `sawtoothErr`, `sum_div_le_sawtoothErr`, `tableError_le_sawtoothErr` (all `N`, `g`): the
  error of a difference of two word sums in units of `2^-(63 + g)`.
* `abs_periodSum_div_sub_sawtoothSum_le`: the exact sum of the quotients of one point, less the
  sum of the offsets, is within the table error of the sawtooth sum.
* `abs_sawtoothWordSum_sub_sub_le`: the difference of two word sums over `2^(63 + g)` is within
  `sawtoothErr N g / 2^(63 + g)` of the difference of the two sawtooth sums.
* `intervalWeightLow`, `intervalWeightUp`, `intervalWeightDen`, `cast_intervalWeightLow`,
  `cast_intervalWeightUp`, `weight_mem_of_sawtoothSum_sub_mem` (all real numbers): the two
  integer ends of a weight and the arithmetic behind them.
* `intervalPeriodWeight_nodes_mem`: the weight of the node `j` for the interval between the
  nodes `a₁ ≤ a₂` lies between the two ends, for any stored row that agrees with the program at
  the two points `m₁`, `m₂` and any `E` at least `sawtoothErr N g`.

## Relations

`PDE.Analysis.sawtoothSum`, `abs_sawtoothSum_sub_le` and `intervalPeriodWeight_nodes` are those
of `Upstream/PDEAtlas/CoordinateSystems/Spherical/IntervalPeriodNodes.lean`. The word sum is
`EigenResidual.periodSumDown` of the sine words, so `EigenResidual.periodSumDown_le` bounds it
from above, and the sum over `k` of the error is that of `EigenResidual.periodErr`
(`EigenResidual.sum_div_le_periodErr`). The words are `NavierStokes.SpectralProfile.betaWord`
with `abs_betaModesOf_sub_le`. `EigenResidual.quarterPeriodWeight_mem_enclosure` is the
enclosure of the weights of `[0, π/2]`, where every weight has its own sum of `N` terms; here
`2N` sums serve all weights of all intervals between nodes. `trapezoidDouble_eq` is SymLean's,
`pi_mul_ten_pow_twenty_mem` is staged for SymLean (`Upstream/SymLean/Numerics/PiDecimals.lean`).
The program and the test of a stored number are in `SawtoothPrograms.lean`, which is all that
the modules of the stored row import. The stored row of the mesh `2008` and its
tests are in `SawtoothRow.lean`, `SawtoothChecks0.lean` to `SawtoothChecks7.lean` and
`SawtoothAll.lean`.

## What stays open

No row is stored and no test is run here. An enclosure of a weight is
`2 E / (N 2^(63 + g))` wide, plus `(a₂ - a₁) / (2 N² · 10^20)` for `π`. For `N = 4016` and
`g = 8` the kernel has `sawtoothErr N g ≤ 15283` (`sawtoothErr_le`, `ExteriorWeights.lean`), so
a weight is known within `1.7 · 10⁻²¹`. Nothing here uses `S(2π - x) = -S(x)`, which would
halve the row.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open PDE.Analysis CAS.Numerics CAS.Analysis Finset NavierStokes.SpectralProfile

/-! ### The word sum as a rounded sum -/

/-- The word sum is the rounded sum `EigenResidual.periodSumDown` of the sine words of the
point, for every mesh, every table, every `g` and every `m`. -/
theorem sawtoothWordSum_eq_periodSumDown (NB lit g m : ℕ) :
    sawtoothWordSum NB lit g m =
      EigenResidual.periodSumDown (2 * NB) g fun k ↦ betaWord NB lit 1 k m := by
  have hterm : ∀ i : ℕ,
      Nat.div (Nat.shiftLeft
          (Nat.mul (trapezoidDouble (2 * NB) (Nat.succ i)) (betaWord NB lit 1 (Nat.succ i) m)) g)
        (Nat.succ i) =
      trapezoidDouble (2 * NB) (i + 1) * betaWord NB lit 1 (i + 1) m * 2 ^ g / (i + 1) :=
    fun i ↦ by
      change ((trapezoidDouble (2 * NB) (i + 1) * betaWord NB lit 1 (i + 1) m) <<< g) /
        (i + 1) = _
      rw [Nat.shiftLeft_eq]
  rw [sawtoothWordSum, EigenResidual.periodSumDown, natSum_eq_sum, natSum_eq_sum]
  exact sum_congr rfl fun i _ ↦ hterm i

/-! ### Rounding down -/

/-- The exact sum of the quotients is at most the sum rounded down plus the number `N` of its
terms, because every quotient is less than its floor plus one. For every `N`, `g` and `f`. With
`EigenResidual.periodSumDown_le` the rounded sum is within `N` of the exact one. -/
theorem periodSum_le_periodSumDown_add (N g : ℕ) (f : ℕ → ℕ) :
    EigenResidual.periodSum N g f ≤ (EigenResidual.periodSumDown N g f : ℝ) + N := by
  have hq : ∀ a d : ℕ, (a : ℝ) / d ≤ ((a / d : ℕ) : ℝ) + 1 := fun a d ↦ by
    have h := Nat.lt_floor_add_one ((a : ℝ) / d)
    rw [Nat.floor_div_eq_div] at h
    exact h.le
  have h1 : EigenResidual.periodSum N g f ≤ ∑ i ∈ range N,
      ((((trapezoidDouble N (i + 1) * f (i + 1) * 2 ^ g / (i + 1) : ℕ) : ℝ)) + 1) := by
    rw [EigenResidual.periodSum]
    exact sum_le_sum fun i _ ↦ hq _ _
  have h2 : ∑ i ∈ range N,
      ((((trapezoidDouble N (i + 1) * f (i + 1) * 2 ^ g / (i + 1) : ℕ) : ℝ)) + 1) =
      (EigenResidual.periodSumDown N g f : ℝ) + N := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
      EigenResidual.periodSumDown, natSum_eq_sum, Nat.cast_sum]
  exact h1.trans (le_of_eq h2)

/-! ### The error of a difference of two word sums -/

/-- The numerator of the bound of the error of a difference of two word sums, in units of
`2^-(63 + g)`: `N` for the floors of the two sums, and `2^(g + 2) / k`, rounded up, for
`1 ≤ k ≤ N`, for the errors `2^-62` of the words of the two sums. -/
def sawtoothErr (N g : ℕ) : ℕ := N + natSum N fun i ↦ (4 * 2 ^ g + (i + 1) - 1) / (i + 1)

/-- The exact sum `N + ∑_{1 ≤ k ≤ N} 2^(g + 2) / k` is below its rounded form `sawtoothErr N g`,
for every `N` and `g`. The sum over `k` is the one of `EigenResidual.periodErr`. -/
theorem sum_div_le_sawtoothErr (N g : ℕ) :
    (N : ℝ) + ∑ i ∈ range N, (4 * 2 ^ g : ℝ) / ((i + 1 : ℕ) : ℝ) ≤ (sawtoothErr N g : ℝ) := by
  have h := EigenResidual.sum_div_le_periodErr N g
  rw [EigenResidual.periodErr] at h
  rw [sawtoothErr]
  push_cast at h ⊢
  linarith

/-- **The error of a difference of two word sums in units of `2^-(63 + g)`.** For every `N` and
`g`: `N / 2^(63 + g)` for the floors of the two sums and twice the table error
`2^-62 ∑_{1 ≤ k ≤ N} h_k / k` of one sum are together at most `sawtoothErr N g / 2^(63 + g)`. -/
theorem tableError_le_sawtoothErr (N g : ℕ) :
    (N : ℝ) / 2 ^ (63 + g) +
        2 * ∑ k ∈ range N, trapezoidFactor N (k + 1) * (1 / 2 ^ 62 / ((k + 1 : ℕ) : ℝ)) ≤
      (sawtoothErr N g : ℝ) / 2 ^ (63 + g) := by
  have hD : (0 : ℝ) < 2 ^ (63 + g) := by positivity
  have hk : ∀ k ∈ range N, trapezoidFactor N (k + 1) * (1 / 2 ^ 62 / ((k + 1 : ℕ) : ℝ)) ≤
      1 / 2 ^ 62 / ((k + 1 : ℕ) : ℝ) := fun k _ ↦ by
    have hpos : (0 : ℝ) ≤ 1 / 2 ^ 62 / ((k + 1 : ℕ) : ℝ) := by positivity
    calc trapezoidFactor N (k + 1) * (1 / 2 ^ 62 / ((k + 1 : ℕ) : ℝ))
        ≤ 1 * (1 / 2 ^ 62 / ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (trapezoidFactor_le_one N (k + 1)) hpos
      _ = 1 / 2 ^ 62 / ((k + 1 : ℕ) : ℝ) := one_mul _
  have hsum := sum_le_sum hk
  have hF : (∑ i ∈ range N, (4 * 2 ^ g : ℝ) / ((i + 1 : ℕ) : ℝ)) / 2 ^ (63 + g) =
      2 * ∑ k ∈ range N, 1 / 2 ^ 62 / ((k + 1 : ℕ) : ℝ) := by
    rw [div_eq_iff hD.ne', mul_sum, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  have herr := div_le_div_of_nonneg_right (sum_div_le_sawtoothErr N g) hD.le
  rw [add_div, hF] at herr
  linarith

/-! ### Soundness -/

variable {NB lit : ℕ}

/-- **The exact sum of the quotients of one point against its sawtooth sum.** For a table of
mesh `NB > 0` that holds `trigTable NB 62`, every `g` and every `m`, with `N = 2 NB`: the sum
over `1 ≤ k ≤ N` of `2 h_k w_k 2^g / k` (not rounded), over `2^(63 + g)`, less the sum
`∑ h_k 2 / k` of the offsets of the words, is within `2^-62 ∑ h_k / k` of `S_N(m π / N)`. -/
theorem abs_periodSum_div_sub_sawtoothSum_le (hNB : 0 < NB)
    {words : Binary64WordTree (2 * (4 * NB + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * NB + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable NB 62 k) (g m : ℕ) :
    |EigenResidual.periodSum (2 * NB) g (fun k ↦ betaWord NB lit 1 k m) / 2 ^ (63 + g) -
          ∑ k ∈ range (2 * NB), trapezoidFactor (2 * NB) (k + 1) * (2 / ((k + 1 : ℕ) : ℝ)) -
        sawtoothSum (2 * NB) (m * Real.pi / ((2 * NB : ℕ) : ℝ))| ≤
      ∑ k ∈ range (2 * NB), trapezoidFactor (2 * NB) (k + 1) *
        (1 / 2 ^ 62 / ((k + 1 : ℕ) : ℝ)) := by
  have hD : (0 : ℝ) < 2 ^ (63 + g) := by positivity
  -- the stored sines are within `2^-62` of the sines of the point
  have hmode := abs_betaModesOf_sub_le hNB hlit hwords m
  have hx : ∀ k : ℕ, (k : ℝ) * ((m : ℝ) * Real.pi / ((2 * NB : ℕ) : ℝ)) =
      k * (m * Real.pi / (2 * (NB : ℝ))) := fun k ↦ by
    rw [Nat.cast_mul, Nat.cast_ofNat]
  have hs : ∀ k ≤ 2 * NB, |Real.sin (k * (m * Real.pi / ((2 * NB : ℕ) : ℝ))) -
      betaModesOf NB lit m 1 k| ≤ 1 / 2 ^ 62 := by
    intro k _
    have h := hmode 1 k
    rw [trigMode_one] at h
    rw [hx k, abs_sub_comm]
    exact h
  have happrox := abs_le.mp (abs_sawtoothSum_sub_le (2 * NB)
    (m * Real.pi / ((2 * NB : ℕ) : ℝ)) (betaModesOf NB lit m 1) hs)
  -- the exact sum of the quotients in the stored modes
  have hexact : EigenResidual.periodSum (2 * NB) g (fun k ↦ betaWord NB lit 1 k m) /
        2 ^ (63 + g) =
      ∑ k ∈ range (2 * NB), trapezoidFactor (2 * NB) (k + 1) * (2 / ((k + 1 : ℕ) : ℝ)) +
        ∑ k ∈ range (2 * NB), trapezoidFactor (2 * NB) (k + 1) *
          (betaModesOf NB lit m 1 (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
    rw [div_eq_iff hD.ne', EigenResidual.periodSum, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    have hd := trapezoidDouble_eq (2 * NB) (k + 1)
    have hw : (betaWord NB lit 1 (k + 1) m : ℝ) =
        2 ^ 63 + 2 ^ 62 * betaModesOf NB lit m 1 (k + 1) := by
      simp only [betaModesOf, Fin.val_one]
      ring
    push_cast
    rw [hd, hw]
    ring
  rw [hexact, abs_le]
  constructor <;> linarith [happrox.1, happrox.2]

/-- **The difference of two word sums against the difference of the two sawtooth sums.** For a
table of mesh `NB > 0` that holds `trigTable NB 62`, every number `g` of guard bits and all
natural `m₁`, `m₂`, with `N = 2 NB`: the difference of the word sums of the points `m₂` and
`m₁`, over `2^(63 + g)`, is within `sawtoothErr N g / 2^(63 + g)` of
`S_N(m₂ π / N) - S_N(m₁ π / N)`. The offsets `2^63` of the words cancel in the difference term
by term; each of the `2N` floors is within `1` below its quotient. -/
theorem abs_sawtoothWordSum_sub_sub_le (hNB : 0 < NB)
    {words : Binary64WordTree (2 * (4 * NB + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * NB + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable NB 62 k) (g m₁ m₂ : ℕ) :
    |((sawtoothWordSum NB lit g m₂ : ℝ) - sawtoothWordSum NB lit g m₁) / 2 ^ (63 + g) -
        (sawtoothSum (2 * NB) (m₂ * Real.pi / ((2 * NB : ℕ) : ℝ)) -
          sawtoothSum (2 * NB) (m₁ * Real.pi / ((2 * NB : ℕ) : ℝ)))| ≤
      (sawtoothErr (2 * NB) g : ℝ) / 2 ^ (63 + g) := by
  have hD : (0 : ℝ) < 2 ^ (63 + g) := by positivity
  -- each word sum is below the exact sum of its quotients, by less than `N`
  have hfloor : ∀ m : ℕ,
      (sawtoothWordSum NB lit g m : ℝ) / 2 ^ (63 + g) ≤
          EigenResidual.periodSum (2 * NB) g (fun k ↦ betaWord NB lit 1 k m) / 2 ^ (63 + g) ∧
        EigenResidual.periodSum (2 * NB) g (fun k ↦ betaWord NB lit 1 k m) / 2 ^ (63 + g) ≤
          (sawtoothWordSum NB lit g m : ℝ) / 2 ^ (63 + g) +
            ((2 * NB : ℕ) : ℝ) / 2 ^ (63 + g) := fun m ↦ by
    rw [sawtoothWordSum_eq_periodSumDown, ← add_div]
    exact ⟨div_le_div_of_nonneg_right (EigenResidual.periodSumDown_le _ _ _) hD.le,
      div_le_div_of_nonneg_right (periodSum_le_periodSumDown_add _ _ _) hD.le⟩
  obtain ⟨hp₁, hq₁⟩ := hfloor m₁
  obtain ⟨hp₂, hq₂⟩ := hfloor m₂
  have hx₁ := abs_le.mp (abs_periodSum_div_sub_sawtoothSum_le hNB hlit hwords g m₁)
  have hx₂ := abs_le.mp (abs_periodSum_div_sub_sawtoothSum_le hNB hlit hwords g m₂)
  have herr := tableError_le_sawtoothErr (2 * NB) g
  rw [sub_div, abs_le]
  constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]

/-! ### The two integer ends of a weight -/

/-- The lower end of the enclosure of a weight, an integer over `intervalWeightDen N g`: from
the number `d` of mesh steps of the interval with `π` to 20 decimals from below, the stored word
sums `p₂`, `p₁` of the two points and a bound `E` of the error of their difference,
`d · 314159265358979323846 · 2^(63 + g) + (p₂ - p₁ - E) · 2N · 10^20`. -/
def intervalWeightLow (N g d E p₂ p₁ : ℕ) : ℤ :=
  Int.sub
    (Int.ofNat (Nat.add (Nat.mul (Nat.mul d 314159265358979323846) (Nat.pow 2 (Nat.add 63 g)))
      (Nat.mul p₂ (Nat.mul (Nat.mul 2 N) (Nat.pow 10 20)))))
    (Int.ofNat (Nat.mul (Nat.add p₁ E) (Nat.mul (Nat.mul 2 N) (Nat.pow 10 20))))

/-- The upper end of the enclosure of a weight, an integer over `intervalWeightDen N g`: as
`intervalWeightLow`, with `π` to 20 decimals from above and the error added,
`d · 314159265358979323847 · 2^(63 + g) + (p₂ - p₁ + E) · 2N · 10^20`. -/
def intervalWeightUp (N g d E p₂ p₁ : ℕ) : ℤ :=
  Int.sub
    (Int.ofNat (Nat.add (Nat.mul (Nat.mul d 314159265358979323847) (Nat.pow 2 (Nat.add 63 g)))
      (Nat.mul (Nat.add p₂ E) (Nat.mul (Nat.mul 2 N) (Nat.pow 10 20)))))
    (Int.ofNat (Nat.mul p₁ (Nat.mul (Nat.mul 2 N) (Nat.pow 10 20))))

/-- The common denominator `2 N² · 10^20 · 2^(63 + g)` of the two ends of a weight. -/
noncomputable def intervalWeightDen (N g : ℕ) : ℝ := 2 * (N : ℝ) ^ 2 * 10 ^ 20 * 2 ^ (63 + g)

/-- The lower end as a real number, for all natural numbers:
`d · 314159265358979323846 · 2^(63 + g) + (p₂ - p₁ - E) · 2N · 10^20`. -/
theorem cast_intervalWeightLow (N g d E p₂ p₁ : ℕ) :
    (intervalWeightLow N g d E p₂ p₁ : ℝ) =
      (d : ℝ) * 314159265358979323846 * 2 ^ (63 + g) +
        ((p₂ : ℝ) - p₁ - E) * (2 * (N : ℝ) * 10 ^ 20) := by
  have h : intervalWeightLow N g d E p₂ p₁ =
      ((d * 314159265358979323846 * 2 ^ (63 + g) + p₂ * (2 * N * 10 ^ 20) : ℕ) : ℤ) -
        (((p₁ + E) * (2 * N * 10 ^ 20) : ℕ) : ℤ) := rfl
  rw [h]
  push_cast
  ring

/-- The upper end as a real number, for all natural numbers:
`d · 314159265358979323847 · 2^(63 + g) + (p₂ - p₁ + E) · 2N · 10^20`. -/
theorem cast_intervalWeightUp (N g d E p₂ p₁ : ℕ) :
    (intervalWeightUp N g d E p₂ p₁ : ℝ) =
      (d : ℝ) * 314159265358979323847 * 2 ^ (63 + g) +
        ((p₂ : ℝ) - p₁ + E) * (2 * (N : ℝ) * 10 ^ 20) := by
  have h : intervalWeightUp N g d E p₂ p₁ =
      ((d * 314159265358979323847 * 2 ^ (63 + g) + (p₂ + E) * (2 * N * 10 ^ 20) : ℕ) : ℤ) -
        ((p₁ * (2 * N * 10 ^ 20) : ℕ) : ℤ) := rfl
  rw [h]
  push_cast
  ring

/-- **The two ends of a weight from an enclosure of the difference of two sawtooth sums**, in
real numbers. Let `V = (1/n) (A π / (2n) + S₂ - S₁)` with `n > 0` and `A ≥ 0`, let
`(P - E) / D ≤ S₂ - S₁ ≤ (P + E) / D` with `D > 0`, and let `c₀ ≤ π K ≤ c₁` with `K > 0`. Then
`(A c₀ D + (P - E) · 2nK) / (2 n² K D) ≤ V ≤ (A c₁ D + (P + E) · 2nK) / (2 n² K D)`. -/
theorem weight_mem_of_sawtoothSum_sub_mem {n D K c₀ c₁ A S₂ S₁ P E V : ℝ} (hn : 0 < n)
    (hD : 0 < D) (hK : 0 < K) (hA : 0 ≤ A) (hc₀ : c₀ ≤ Real.pi * K) (hc₁ : Real.pi * K ≤ c₁)
    (hV : V = 1 / n * (A * Real.pi / (2 * n) + S₂ - S₁))
    (hlo : (P - E) / D ≤ S₂ - S₁) (hhi : S₂ - S₁ ≤ (P + E) / D) :
    (A * c₀ * D + (P - E) * (2 * n * K)) / (2 * n ^ 2 * K * D) ≤ V ∧
      V ≤ (A * c₁ * D + (P + E) * (2 * n * K)) / (2 * n ^ 2 * K * D) := by
  have hden : 0 < 2 * n ^ 2 * K * D := by positivity
  have hnu : n * n⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
  -- the weight times the denominator, with the two factors `1 / n` cancelled
  have hV2 : V * (2 * n ^ 2 * K * D) =
      A * (Real.pi * K) * D + (S₂ - S₁) * D * (2 * n * K) := by
    linear_combination (2 * n ^ 2 * K * D) * hV +
      (A * Real.pi * K * D * (n * n⁻¹ + 1) + 2 * (S₂ - S₁) * D * K * n) * hnu
  have hlo' : P - E ≤ (S₂ - S₁) * D := (div_le_iff₀ hD).mp hlo
  have hhi' : (S₂ - S₁) * D ≤ P + E := (le_div_iff₀ hD).mp hhi
  have h2nK : 0 ≤ 2 * n * K := by positivity
  constructor
  · rw [div_le_iff₀ hden, hV2]
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₀ hA) hD.le)
      (mul_le_mul_of_nonneg_right hlo' h2nK)
  · rw [le_div_iff₀ hden, hV2]
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₁ hA) hD.le)
      (mul_le_mul_of_nonneg_right hhi' h2nK)

/-- **The weight of an interval between two nodes between its two integer ends.** For a table
of mesh `NB > 0` that holds `trigTable NB 62`, with `N = 2 NB`, every number `g` of guard bits,
every `E` at least `sawtoothErr N g`, every row `row` of natural numbers, all nodes `a₁ ≤ a₂`,
every `j` and all `m₁`, `m₂` with `m₁ + j ≡ a₁` and `m₂ + j ≡ a₂` modulo `2N`: if `row m₁` and
`row m₂` are the word sums of the points `m₁`, `m₂`, the weight of the node `j π / N` in the
rule for the integral from `a₁ π / N` to `a₂ π / N` lies between `intervalWeightLow` and
`intervalWeightUp` of `a₂ - a₁`, `E`, `row m₂`, `row m₁`, over `intervalWeightDen N g`. -/
theorem intervalPeriodWeight_nodes_mem (hNB : 0 < NB)
    {words : Binary64WordTree (2 * (4 * NB + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * NB + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable NB 62 k) {g E : ℕ}
    (hE : sawtoothErr (2 * NB) g ≤ E) {row : ℕ → ℕ} {a₁ a₂ j m₁ m₂ : ℕ} (h12 : a₁ ≤ a₂)
    (h₁ : (m₁ + j) % (2 * (2 * NB)) = a₁ % (2 * (2 * NB)))
    (h₂ : (m₂ + j) % (2 * (2 * NB)) = a₂ % (2 * (2 * NB)))
    (t₁ : sawtoothWordSum NB lit g m₁ = row m₁) (t₂ : sawtoothWordSum NB lit g m₂ = row m₂) :
    (intervalWeightLow (2 * NB) g (a₂ - a₁) E (row m₂) (row m₁) : ℝ) /
          intervalWeightDen (2 * NB) g ≤
        intervalPeriodWeight (2 * NB) (a₁ * Real.pi / ((2 * NB : ℕ) : ℝ))
          (a₂ * Real.pi / ((2 * NB : ℕ) : ℝ)) j ∧
      intervalPeriodWeight (2 * NB) (a₁ * Real.pi / ((2 * NB : ℕ) : ℝ))
          (a₂ * Real.pi / ((2 * NB : ℕ) : ℝ)) j ≤
        (intervalWeightUp (2 * NB) g (a₂ - a₁) E (row m₂) (row m₁) : ℝ) /
          intervalWeightDen (2 * NB) g := by
  have hN : 0 < 2 * NB := by omega
  have hn : (0 : ℝ) < ((2 * NB : ℕ) : ℝ) := by exact_mod_cast hN
  have hD : (0 : ℝ) < 2 ^ (63 + g) := by positivity
  -- the difference of the two sawtooth sums between the stored numbers
  have hs := abs_le.mp (abs_sawtoothWordSum_sub_sub_le hNB hlit hwords g m₁ m₂)
  rw [t₁, t₂] at hs
  have hEd : (sawtoothErr (2 * NB) g : ℝ) / 2 ^ (63 + g) ≤ (E : ℝ) / 2 ^ (63 + g) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hE) hD.le
  have hlo : ((row m₂ : ℝ) - row m₁ - E) / 2 ^ (63 + g) ≤
      sawtoothSum (2 * NB) (m₂ * Real.pi / ((2 * NB : ℕ) : ℝ)) -
        sawtoothSum (2 * NB) (m₁ * Real.pi / ((2 * NB : ℕ) : ℝ)) := by
    rw [sub_div]
    linarith [hs.2]
  have hhi : sawtoothSum (2 * NB) (m₂ * Real.pi / ((2 * NB : ℕ) : ℝ)) -
        sawtoothSum (2 * NB) (m₁ * Real.pi / ((2 * NB : ℕ) : ℝ)) ≤
      ((row m₂ : ℝ) - row m₁ + E) / 2 ^ (63 + g) := by
    rw [add_div]
    linarith [hs.1]
  -- the number of mesh steps and the two ends of `π`
  have hA : (0 : ℝ) ≤ (a₂ : ℝ) - a₁ := sub_nonneg.mpr (by exact_mod_cast h12)
  have h := weight_mem_of_sawtoothSum_sub_mem hn hD (by positivity : (0 : ℝ) < 10 ^ 20) hA
    pi_mul_ten_pow_twenty_mem.1 pi_mul_ten_pow_twenty_mem.2
    (intervalPeriodWeight_nodes hN h₁ h₂) hlo hhi
  rw [cast_intervalWeightLow, cast_intervalWeightUp, intervalWeightDen, Nat.cast_sub h12]
  exact h

end NavierStokes.Nonuniqueness.Exact.OddPairing
