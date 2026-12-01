/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Held.Statements
public import PDE.Analysis.Scalar.Sums

/-!
# An enclosure of the multipliers by testing the equation against an adjoint vector

Pairing `L u + ∑ⱼ κⱼ bⱼ + Q u = -R` with an approximate adjoint vector `ζ` gives a combination of
the multipliers `κ` up to an explicit error. The main result is `Breakdown.Held.adjointEnclosure`:
`|∑ⱼ u₀ⱼ κⱼ + ⟨R, ζ⟩ + ∑ⱼ cⱼ pinⱼ(u)| ≤ l r² + r (δ² + ∑ⱼ (⟨bⱼ, ζ⟩ - u₀ⱼ)² / μ²)^(1/2)`, where `δ`
is the defect of `ζ`, `l` bounds the term with `Q` and `r` bounds `(E(u) + μ² ∑ⱼ κⱼ²)^(1/2)`.
`Breakdown.extended_certificate_orbit_proved` in `NavierStokes.Unforced.Cert.ExtendedMain` uses it
for an extended certificate.

## Motivation

The fixed point argument of an extended certificate works with an equation that has `k`
auxiliary forces, and their multipliers `κ` must vanish at some parameter. For this the
multipliers must be enclosed. The module proves the abstract estimate behind the enclosure:
pairing the equation with an approximate adjoint vector gives a linear combination of the
multipliers up to an explicit error. It serves the extended certificate (step 5 of the chain,
from a certificate to a weak profile; question `unforced`). The chains certificate, cell and
fractional reach the module.

## The idea

The setting is abstract: a vector space `V` with a nonnegative functional `E`, a linear map
`L : V → Y` into an inner product space, a map `Q : V → Y`, vectors `bⱼ` in `Y` and linear
functionals `pinⱼ` on `V`. Let `ζ` in `Y` satisfy `|⟨L v, ζ⟩ - ∑ⱼ cⱼ pinⱼ(v)| ≤ δ √E(v)` for
all `v`; it is an adjoint vector up to the defect `δ`. If `L u + ∑ⱼ κⱼ bⱼ + Q u = -R`, pair
the equation with `ζ`. The term with `L` is `∑ⱼ cⱼ pinⱼ(u)` up to `δ √E(u)`. The term with the
`bⱼ` is `∑ⱼ κⱼ u₀ⱼ` up to `(∑ⱼ κⱼ²)^(1/2) (∑ⱼ (⟨bⱼ, ζ⟩ - u₀ⱼ)²)^(1/2)`. The term with `Q` is at
most `l E(u)` by hypothesis. The two error terms are combined by the inequality of Cauchy and
Schwarz in the plane, with the weight `μ`.

## Main results

* **general lemma** `Breakdown.Held.adjointEnclosure`: under the hypotheses above, with `μ > 0`,
  `δ, l ≥ 0`, `|⟨Q u, ζ⟩| ≤ l E(u)` and `(E(u) + μ² ∑ⱼ κⱼ²)^(1/2) ≤ r`,
  `|∑ⱼ u₀ⱼ κⱼ + ⟨R, ζ⟩ + ∑ⱼ cⱼ pinⱼ(u)| ≤ l r² + r (δ² + ∑ⱼ (⟨bⱼ, ζ⟩ - u₀ⱼ)² / μ²)^(1/2)`
  (`AdjointEnclosureStatement`). No hypothesis beyond those of the statement.

The other declaration is private.

## Relations

The statement `Breakdown.Held.AdjointEnclosureStatement` is defined in
`NavierStokes.Unforced.Held.Statements`. `NavierStokes.Unforced.Cert.ExtendedAdjointEnclosure`
takes it as a hypothesis, and `NavierStokes.Unforced.Cert.ExtendedMain` supplies the theorem.
The folder `Held` is not the same as the modules of `Cert` whose names begin with `Held`,
which treat the fixed point with held pins.

## What stays open

Nothing: the estimate is proved in full generality as stated. That an adjoint vector with a
small defect exists is a condition of an extended certificate, not a result of this module.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown.Held

/-- Testing `L u + ∑ⱼ κⱼ bⱼ + Q u = -R` against an approximate adjoint vector `ζ` encloses a
combination of the multipliers `κ`. If `|⟨L v, ζ⟩ - ∑ⱼ cⱼ pinⱼ(v)| ≤ δ √E(v)` for all `v`,
`|⟨Q u, ζ⟩| ≤ l E(u)` and `(E(u) + μ² ∑ⱼ κⱼ²)^(1/2) ≤ r`, then `|∑ⱼ u₀ⱼ κⱼ + ⟨R, ζ⟩ + ∑ⱼ cⱼ pinⱼ(u)|
≤ l r² + r (δ² + ∑ⱼ (⟨bⱼ, ζ⟩ - u₀ⱼ)² / μ²)^(1/2)`. The proof pairs the equation with `ζ` and applies
the inequality of Cauchy and Schwarz twice, to the term with the `bⱼ` and then in the plane with the
weight `μ`. -/
theorem adjointEnclosure : AdjointEnclosureStatement := by
  intro Y V _ _ _ _ k E L Q b pin ζ c u₀ δ l μ r hE hμ hδ hl hL u κ R hQ heq hr
  have hR : inner ℝ R ζ =
      -(inner ℝ (L u) ζ + ∑ j, κ j * inner ℝ (b j) ζ + inner ℝ (Q u) ζ) := by
    have h1 : R = -(L u + ∑ j, κ j • b j + Q u) := by rw [heq, neg_neg]
    rw [h1, inner_neg_left, inner_add_left, inner_add_left, sum_inner]
    simp only [real_inner_smul_left]
  set e : Fin k → ℝ := fun j => inner ℝ (b j) ζ - u₀ j with he
  have hsplit : ∑ j, u₀ j * κ j + inner ℝ R ζ + ∑ j, c j * pin u j =
      -(inner ℝ (L u) ζ - ∑ j, c j * pin u j) - ∑ j, κ j * e j - inner ℝ (Q u) ζ := by
    rw [hR]
    simp only [he, mul_sub, Finset.sum_sub_distrib]
    have hc : ∑ j, u₀ j * κ j = ∑ j, κ j * u₀ j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hc]
    ring
  set S := ∑ j, κ j ^ 2 with hSdef
  set T := ∑ j, e j ^ 2 with hTdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hEu := hE u
  set X := E u + μ ^ 2 * S with hXdef
  have hX : 0 ≤ X := by positivity
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg X).trans hr
  have hXr : X ≤ r ^ 2 := (Real.sqrt_le_left hr0).1 hr
  have hEr : E u ≤ r ^ 2 := by
    have : 0 ≤ μ ^ 2 * S := by positivity
    linarith
  have hA2 : Real.sqrt (E u) ^ 2 = E u := Real.sq_sqrt hEu
  have hB2 : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS
  have hC2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT
  have hA : 0 ≤ Real.sqrt (E u) := Real.sqrt_nonneg _
  have hB : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
  have hC : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hW : 0 ≤ δ ^ 2 + T / μ ^ 2 := by positivity
  have hD2 : Real.sqrt (δ ^ 2 + T / μ ^ 2) ^ 2 = δ ^ 2 + T / μ ^ 2 := Real.sq_sqrt hW
  have hD : 0 ≤ Real.sqrt (δ ^ 2 + T / μ ^ 2) := Real.sqrt_nonneg _
  have h1 := hL u
  have h2 : |∑ j, κ j * e j| ≤ Real.sqrt S * Real.sqrt T := abs_sum_mul_le_sqrt_mul_sqrt κ e
  have h3 : δ * Real.sqrt (E u) + Real.sqrt S * Real.sqrt T ≤
      r * Real.sqrt (δ ^ 2 + T / μ ^ 2) := by
    have hCst : μ ^ 2 * (δ * Real.sqrt (E u) + Real.sqrt S * Real.sqrt T) ^ 2 +
        (δ * μ ^ 2 * Real.sqrt S - Real.sqrt T * Real.sqrt (E u)) ^ 2 =
        (μ ^ 2 * δ ^ 2 + Real.sqrt T ^ 2) * (Real.sqrt (E u) ^ 2 + μ ^ 2 * Real.sqrt S ^ 2) := by
      ring
    rw [hA2, hB2, hC2] at hCst
    have hmain : μ ^ 2 * (δ * Real.sqrt (E u) + Real.sqrt S * Real.sqrt T) ^ 2 ≤
        (μ ^ 2 * δ ^ 2 + T) * r ^ 2 := by
      have hq := sq_nonneg (δ * μ ^ 2 * Real.sqrt S - Real.sqrt T * Real.sqrt (E u))
      have hm : (μ ^ 2 * δ ^ 2 + T) * X ≤ (μ ^ 2 * δ ^ 2 + T) * r ^ 2 :=
        mul_le_mul_of_nonneg_left hXr (by positivity)
      linarith
    have key : (δ * Real.sqrt (E u) + Real.sqrt S * Real.sqrt T) ^ 2 ≤
        (r * Real.sqrt (δ ^ 2 + T / μ ^ 2)) ^ 2 := by
      rw [mul_pow, hD2]
      have hid : r ^ 2 * (δ ^ 2 + T / μ ^ 2) = (μ ^ 2 * δ ^ 2 + T) * r ^ 2 / μ ^ 2 := by
        field_simp
      rw [hid, le_div_iff₀ hμ2]
      linarith
    have hsq := Real.sqrt_le_sqrt key
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsq
  have h4 : l * E u ≤ l * r ^ 2 := mul_le_mul_of_nonneg_left hEr hl
  rw [hsplit]
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  have a3 := abs_le.1 hQ
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

end Breakdown.Held
