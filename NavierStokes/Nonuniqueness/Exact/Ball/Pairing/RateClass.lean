/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RatePrograms
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Sectors

/-!
# The rate of a ball mode is at most the bound of its class

## Motivation

The class of a mode is computed from two integers, its degree and the numerator of its root.
Is the rate `(l + α) / 32` of the mode, a real number, at most the bound of the class?

## The idea

The root is at most its numerator plus one over `2⁶⁴`, so the rate is at most
`(l + (n + 1) / 2⁶⁴) / 32`, and the class was chosen by comparing this number with `2`, `3`,
`4`, `5`. In the last class the bound `25/4` of all modes of the sector is used.

## Main results

* `basisRadialRate_le_rateBound4` (all degrees, numerators and roots `0 ≤ α ≤ (n + 1) / 2 ^ 64`
  of rate at most `25/4`): the rate is at most `rateBound4 (rateClass l n) / 4`.
* `evenRate_le_class`, `oddRate_le_class` (one example, the two sectors of the ball of radius
  `32` below the cut `100`): the rate of every mode is at most the bound of its class.
* `Sector.Certificate.mem_of_class` (all sectors, expansions with the five budgets, tables and
  class functions that bound the rates): the pairing of every two modes lies within the error
  with the remainder constant `2 ^ (-rateExponent)` of the classes of the two modes.

## Relations

The programs are in `Pairing/RatePrograms.lean`. The bound `25/4` of all modes is
`Sector.Valid.rate_le` for `evenModes_valid`, `oddModes_valid` (`Pairing/Sectors.lean`). The
numerators are level 8's (`evenRadialMode_spec`, `oddRadialMode_spec`).
`Sector.Certificate.mem_of_rate_fine` (`Pairing/Sector.lean`) is the entry theorem for one bound
of the rates. `Ball/PairingTable.lean` uses `mem_of_class` with the two theorems for the entries
of the November matrices.

## What stays open

The classes are five. A finer table of budgets would give smaller constants for the pairs of
high rate; the stored eigenvectors sit on modes of low rate, so it is not needed.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Ball.Pairing

open NavierStokes.Nonuniqueness.Ball PDE.Fluid.Stokes.Ball
open scoped RealInnerProductSpace

/-- **The rate of a mode is at most the bound of its class.** Let `0 ≤ α ≤ (n + 1) / 2 ^ 64` and
let the rate `(l + α) / 32` be at most `25/4`. Then it is at most `rateBound4 (rateClass l n) / 4`,
that is `2`, `3`, `4`, `5` or `25/4` by the class. The class compares
`l · 2 ^ 64 + n + 1` with multiples of `32 · 2 ^ 64`, which is the same comparison. -/
theorem basisRadialRate_le_rateBound4 {l n : ℕ} {α : ℝ} (h0 : 0 ≤ α)
    (hα : α ≤ ((n : ℝ) + 1) / 2 ^ 64) (htop : basisRadialRate 32 l α ≤ 25 / 4) :
    basisRadialRate 32 l α ≤ (rateBound4 (rateClass l n) : ℝ) / 4 := by
  have hrate : basisRadialRate 32 l α = ((l : ℝ) + α) / 32 := by
    rw [basisRadialRate, abs_of_nonneg h0]
  have h64 : (0 : ℝ) < 2 ^ 64 := by positivity
  have hα' : α * 2 ^ 64 ≤ (n : ℝ) + 1 := by rwa [le_div_iff₀ h64] at hα
  have key : ∀ c : ℕ, l * 2 ^ 64 + n + 1 ≤ c * (32 * 2 ^ 64) → ((l : ℝ) + α) / 32 ≤ c := by
    intro c hc
    have hc' : (l : ℝ) * 2 ^ 64 + n + 1 ≤ c * (32 * 2 ^ 64) := by exact_mod_cast hc
    rw [div_le_iff₀ (by norm_num)]
    have h1 : ((l : ℝ) + α) * 2 ^ 64 ≤ (c : ℝ) * 32 * 2 ^ 64 := by linarith
    exact le_of_mul_le_mul_right h1 h64
  have e0 : ((rateBound4 0 : ℕ) : ℝ) / 4 = ((2 : ℕ) : ℝ) := by norm_num [rateBound4]
  have e1 : ((rateBound4 1 : ℕ) : ℝ) / 4 = ((3 : ℕ) : ℝ) := by norm_num [rateBound4]
  have e2 : ((rateBound4 2 : ℕ) : ℝ) / 4 = ((4 : ℕ) : ℝ) := by norm_num [rateBound4]
  have e3 : ((rateBound4 3 : ℕ) : ℝ) / 4 = ((5 : ℕ) : ℝ) := by norm_num [rateBound4]
  have e4 : ((rateBound4 4 : ℕ) : ℝ) / 4 = 25 / 4 := by norm_num [rateBound4]
  unfold rateClass
  split_ifs with h1 h2 h3 h4
  · rw [hrate, e0]; exact key 2 h1
  · rw [hrate, e1]; exact key 3 h2
  · rw [hrate, e2]; exact key 4 h3
  · rw [hrate, e3]; exact key 5 h4
  · rw [e4]; exact htop

/-- The rate of every even mode is at most the bound of its class. -/
theorem evenRate_le_class (p : Fin 1257) :
    basisRadialRate 32 (evenMode p).degree (evenRoot p) ≤
      (rateBound4 (evenRateClass p) : ℝ) / 4 := by
  have hd := (evenRadialMode_spec p).2.1
  have hroot : |evenRoot p - ((evenRadialMode p).numerator : ℝ) / 2 ^ 64| < 1 / 2 ^ 64 := by
    have h := (evenRadialMode_spec p).2.2.1
    rw [RadialMode.root] at h
    exact h
  have hα : evenRoot p ≤ (((evenRadialMode p).numerator : ℝ) + 1) / 2 ^ 64 := by
    have := (abs_lt.mp hroot).2
    rw [add_div]
    linarith
  have h := basisRadialRate_le_rateBound4 (l := (evenRadialMode p).degree)
    (n := (evenRadialMode p).numerator) (evenRoot_pos p).le hα
    (by rw [hd]; exact evenModes_valid.rate_le p)
  calc basisRadialRate 32 (evenMode p).degree (evenRoot p)
      = basisRadialRate 32 (evenRadialMode p).degree (evenRoot p) := by rw [hd]
    _ ≤ _ := h

/-- The rate of every odd mode is at most the bound of its class; the zero mode `e_z` has the
root `0` and the numerator `0`. -/
theorem oddRate_le_class (p : Fin 1260) :
    basisRadialRate 32 (oddMode p).degree (oddRoot p) ≤
      (rateBound4 (oddRateClass p) : ℝ) / 4 := by
  have hd := (oddRadialMode_spec p).2.1
  have h0 : 0 ≤ oddRoot p := by
    rcases eq_or_ne p 0 with rfl | hp
    · rw [oddRoot_zero]
    · exact (oddRoot_pos hp).le
  have hα : oddRoot p ≤ (((oddRadialMode p).numerator : ℝ) + 1) / 2 ^ 64 := by
    rcases eq_or_ne p 0 with rfl | hp
    · rw [oddRoot_zero]
      positivity
    · have hroot : |oddRoot p - ((oddRadialMode p).numerator : ℝ) / 2 ^ 64| < 1 / 2 ^ 64 := by
        have h := ((oddRadialMode_spec p).2.2.1 hp).1
        rw [RadialMode.root] at h
        exact h
      have := (abs_lt.mp hroot).2
      rw [add_div]
      linarith
  have h := basisRadialRate_le_rateBound4 (l := (oddRadialMode p).degree)
    (n := (oddRadialMode p).numerator) h0 hα (by rw [hd]; exact oddModes_valid.rate_le p)
  calc basisRadialRate 32 (oddMode p).degree (oddRoot p)
      = basisRadialRate 32 (oddRadialMode p).degree (oddRoot p) := by rw [hd]
    _ ≤ _ := h

/-- **The certified entries of the matrix (6.6) of a sector, with the remainder constant of the
classes of the two modes.** Let the expansion have the five budgets for rate sums up to `4`,
`6`, `8`, `10` and `25/2`, with the constants `2 ^ (-63)`, `2 ^ (-59)`, `2 ^ (-54)`,
`2 ^ (-49)`, `2 ^ (-43)`, and let `cls` give every mode a class whose bound `rateBound4 / 4` is
at least its rate. Then for every two modes `a`, `b` the pairing lies within
`errorAt (311 / 2 ^ 48) Γ (1 / 2 ^ k) a b` of `value a b` with
`k = rateExponent (cls a) (cls b)`. No hypothesis on the pair is left, and `k` is computed by a
program. The proof takes the budget of the smallest of the five rate bounds that covers the
two classes and applies `mem_of_rate_fine`. -/
theorem Sector.Certificate.mem_of_class {N : ℕ} {𝒮 : Sector N} {Q : Expansion 300 150}
    {g : ℕ → Fin 6 → ℕ} {lit : ℕ → ℕ} {Γ : ℕ} {B₄ B₆ B₈ B₁₀ B : ℝ}
    (cert : 𝒮.Certificate Q.angular g lit Γ) (h𝒮 : 𝒮.Valid)
    (h4 : Budgets Q g 4 B₄ (1 / 2 ^ 63)) (h6 : Budgets Q g 6 B₆ (1 / 2 ^ 59))
    (h8 : Budgets Q g 8 B₈ (1 / 2 ^ 54)) (h10 : Budgets Q g 10 B₁₀ (1 / 2 ^ 49))
    (h : Budgets Q g (25 / 2) B (1 / 2 ^ 43)) (cls : Fin N → ℕ)
    (hcls : ∀ a, basisRadialRate 32 (𝒮.degree a) (𝒮.root a) ≤ (rateBound4 (cls a) : ℝ) / 4)
    (a b : Fin N) :
    |(∫ z in Metric.ball (0 : ℝ^3) 32, ⟪𝒮.basis a z, Q.operator 32 z (𝒮.basis b z)⟫) -
      𝒮.value lit a b| ≤
      𝒮.errorAt (311 / 2 ^ 48) Γ (1 / 2 ^ rateExponent (cls a) (cls b)) a b := by
  have ha := hcls a
  have hb := hcls b
  have hsum : basisRadialRate 32 (𝒮.degree a) (𝒮.root a) +
      basisRadialRate 32 (𝒮.degree b) (𝒮.root b) ≤
      ((rateBound4 (cls a) + rateBound4 (cls b) : ℕ) : ℝ) / 4 := by
    push_cast
    linarith
  have ha' := h𝒮.rate_le a
  have hb' := h𝒮.rate_le b
  unfold rateExponent
  split_ifs with h1 h2 h3 h4'
  · have hc : ((rateBound4 (cls a) + rateBound4 (cls b) : ℕ) : ℝ) ≤ 16 := by exact_mod_cast h1
    exact cert.mem_of_rate_fine h𝒮 h4 a b (by linarith)
  · have hc : ((rateBound4 (cls a) + rateBound4 (cls b) : ℕ) : ℝ) ≤ 24 := by exact_mod_cast h2
    exact cert.mem_of_rate_fine h𝒮 h6 a b (by linarith)
  · have hc : ((rateBound4 (cls a) + rateBound4 (cls b) : ℕ) : ℝ) ≤ 32 := by exact_mod_cast h3
    exact cert.mem_of_rate_fine h𝒮 h8 a b (by linarith)
  · have hc : ((rateBound4 (cls a) + rateBound4 (cls b) : ℕ) : ℝ) ≤ 40 := by exact_mod_cast h4'
    exact cert.mem_of_rate_fine h𝒮 h10 a b (by linarith)
  · exact cert.mem_of_rate_fine h𝒮 h a b (by linarith)

end NavierStokes.Nonuniqueness.Exact.Ball.Pairing
