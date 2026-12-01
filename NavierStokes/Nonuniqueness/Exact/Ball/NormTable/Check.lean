/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.NormTable.Programs
public import NavierStokes.Nonuniqueness.Ball.CaptureModeChecks

/-!
# What a passing check of a squared norm proves

## Motivation

A table stores two bounds of the squared norm of a ball mode, and the kernel has run
`normCheckAt` on them. What does this say about the squared norm of the Bessel field at the
root, which is a real number that no table holds?

## The idea

The root lies within `2⁻⁶⁴` of its numerator over `2⁶⁴`. The check tests that this puts the
root into its root interval, whose ends are the rounded numerator minus and plus one over `2ᵉ`,
and that the interval is positive. Level 8's enclosure holds for every root in a rational
interval of positive numbers, and the check compares its two ends with the stored bounds.

## Main results

* `integral_norm_sq_mem_of_normCheckAt` (all modes of degree at least `1`, all exponents
  `e ≤ 64` and `g`; at `e = 64` no check passes): a passing check puts the squared norm between
  `mlo / 2ᵍ` and `mhi / 2ᵍ`.
* `massCheck_eq_normCheckAt` (all arguments): level 8's `massCheck` is `normCheckAt 32 40`.
* `energy_mem_of_bounds` (all real numbers with nonnegative lower bounds and `η ≥ 0`): bounds
  of the root and of the squared norm give bounds of the energy `((α/32)² + η) M`.

## Relations

`integral_ball_norm_sq_besselBasis_mem` (`Ball/BasisNorms.lean`) is the enclosure;
`integral_norm_sq_mem_of_massCheck` (`Ball/CaptureModeChecks.lean`) is the case `e = 32`,
`g = 40` of the theorem here. The tables of `ExactCert/BallNorms/` use `e = 48`, `g = 64`.

## What stays open

The zero mode of the odd sector has no root interval of positive numbers; its squared norm is
`4π · 32³ / 3` in closed form (`integral_ball_norm_sq_oddBasisFunction_zero`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Ball.NormTable

open MeasureTheory Metric Real PDE.Fluid.Stokes.Ball CAS.Continuum
open NavierStokes.Nonuniqueness.Ball
open scoped RealInnerProductSpace

/-- Level 8's check of the squared norms is the case `e = 32`, `g = 40` of `normCheckAt`. -/
theorem massCheck_eq_normCheckAt (kind : ModeKind) (l n mlo mhi : ℕ) :
    massCheck kind l n mlo mhi = normCheckAt 32 40 kind l n mlo mhi := rfl

/-- **The squared norm of a mode from a table.** If `normCheckAt e g` with `e ≤ 64` passes on
the bounds `mlo`, `mhi` for the family `kind`, the degree `l ≥ 1` and the root numerator `n`,
then the
squared norm of the basis function at every root `α` of its boundary function within
`2 ^ (-64)` of `n / 2 ^ 64` lies between `mlo / 2 ^ g` and `mhi / 2 ^ g`. With a narrow root
interval this gives the diagonal of the matrix `B` of (6.6) to many digits. The proof puts the
root into the root interval of the check and applies level 8's enclosure. -/
theorem integral_norm_sq_mem_of_normCheckAt {e g : ℕ} {kind : ModeKind} {l n mlo mhi : ℕ}
    (he : e ≤ 64) (h : normCheckAt e g kind l n mlo mhi = true) (hl : 1 ≤ l) {α : ℝ}
    (hα : |α - (n : ℝ) / 2 ^ 64| < 1 / 2 ^ 64) (hroot : boundaryFunction kind l α = 0) :
    (mlo : ℝ) / 2 ^ g ≤ ∫ x in ball (0 : ℝ^3) 32, ⟪besselBasis 32 kind l α x,
        besselBasis 32 kind l α x⟫ ∧
      ∫ x in ball (0 : ℝ^3) 32, ⟪besselBasis 32 kind l α x, besselBasis 32 kind l α x⟫ ≤
        (mhi : ℝ) / 2 ^ g := by
  simp only [normCheckAt, normEnclosureAt, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hlo⟩, hhi⟩ := h
  have hlo := of_decide_eq_true hlo
  have hhi := of_decide_eq_true hhi
  have hc : 1 ≤ roundedRoot e n - 1 := by omega
  have hlo0 : (0 : ℚ) < ((roundedRoot e n - 1 : ℕ) : ℚ) / 2 ^ e := by
    have : (1 : ℚ) ≤ ((roundedRoot e n - 1 : ℕ) : ℚ) := by exact_mod_cast hc
    positivity
  rw [abs_lt] at hα
  have h64 : (0 : ℝ) < 2 ^ 64 := by positivity
  have hpos : (0 : ℝ) < 2 ^ (64 - e) := by positivity
  have hsplit : (2 : ℝ) ^ 64 = 2 ^ e * 2 ^ (64 - e) := by
    rw [← pow_add, Nat.add_sub_cancel' he]
  have e1 : ((roundedRoot e n - 1 : ℕ) : ℝ) * 2 ^ (64 - e) + 1 ≤ n := by exact_mod_cast h1
  have e2 : (n : ℝ) + 1 ≤ ((roundedRoot e n + 1 : ℕ) : ℝ) * 2 ^ (64 - e) := by exact_mod_cast h2
  have hA : ((n : ℝ) - 1) / 2 ^ 64 ≤ α := by rw [div_le_iff₀ h64]; nlinarith [hα.1]
  have hB : α ≤ ((n : ℝ) + 1) / 2 ^ 64 := by rw [le_div_iff₀ h64]; nlinarith [hα.2]
  rw [div_le_iff₀ h64] at hA
  rw [le_div_iff₀ h64] at hB
  have hα' : α ∈ Set.Icc ((((roundedRoot e n - 1 : ℕ) : ℚ) / 2 ^ e : ℚ) : ℝ)
      ((((roundedRoot e n + 1 : ℕ) : ℚ) / 2 ^ e : ℚ) : ℝ) := by
    simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    constructor
    · rw [div_le_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ hpos
      calc ((roundedRoot e n - 1 : ℕ) : ℝ) * 2 ^ (64 - e) ≤ (n : ℝ) - 1 := by linarith
        _ ≤ α * 2 ^ 64 := hA
        _ = α * 2 ^ e * 2 ^ (64 - e) := by rw [hsplit, mul_assoc]
    · rw [le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ hpos
      calc α * 2 ^ e * 2 ^ (64 - e) = α * 2 ^ 64 := by rw [hsplit, mul_assoc]
        _ ≤ (n : ℝ) + 1 := hB
        _ ≤ ((roundedRoot e n + 1 : ℕ) : ℝ) * 2 ^ (64 - e) := e2
  obtain ⟨hm1, hm2⟩ := integral_ball_norm_sq_besselBasis_mem hl hlo0 hα' hroot
  constructor
  · refine le_trans ?_ hm1
    have := (Rat.cast_le (K := ℝ)).mpr hlo
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at this
    exact this
  · refine hm2.trans ?_
    have := (Rat.cast_le (K := ℝ)).mpr hhi
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at this
    exact this

/-- **The energy of a mode from bounds of its root and of its squared norm.** The energy of a
Bessel field of the ball of radius `32` is `((α/32)² + η) M`, with the root `α`, the squared
norm `M` and the weight `η` of the `L²` part. If `0 ≤ nlo ≤ α ≤ nhi` and `0 ≤ mlo ≤ M ≤ mhi`
with `η ≥ 0`, the energy lies between `((nlo/32)² + η) mlo` and `((nhi/32)² + η) mhi`: both
factors are nonnegative and increasing. -/
theorem energy_mem_of_bounds {α nlo nhi M mlo mhi η : ℝ} (hnlo : 0 ≤ nlo) (hlo : nlo ≤ α)
    (hhi : α ≤ nhi) (hmlo : 0 ≤ mlo) (hm : mlo ≤ M) (hM : M ≤ mhi) (hη : 0 ≤ η) :
    ((nlo / 32) ^ 2 + η) * mlo ≤ ((α / 32) ^ 2 + η) * M ∧
      ((α / 32) ^ 2 + η) * M ≤ ((nhi / 32) ^ 2 + η) * mhi := by
  have h32 : (0 : ℝ) ≤ 32 := by norm_num
  constructor
  · exact mul_le_mul (add_le_add (pow_le_pow_left₀ (div_nonneg hnlo h32)
      (div_le_div_of_nonneg_right hlo h32) 2) le_rfl) hm hmlo (add_nonneg (sq_nonneg _) hη)
  · exact mul_le_mul (add_le_add (pow_le_pow_left₀ (div_nonneg (hnlo.trans hlo) h32)
      (div_le_div_of_nonneg_right hhi h32) 2) le_rfl) hM (hmlo.trans hm)
      (add_nonneg (sq_nonneg _) hη)

end NavierStokes.Nonuniqueness.Exact.Ball.NormTable
