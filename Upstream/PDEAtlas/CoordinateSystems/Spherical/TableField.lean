/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.CoordinateSystems.Spherical.QuadrantIntegration
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.PeriodRule
public import PDE.Analysis.MeasureTheory.Integral.CollarEstimate

/-!
# Fields on `ℝ³` known through tables, and the exact rule for their pairings

## Motivation

An axisymmetric computation often knows a vector field on `ℝ³` only through three
trigonometric tables in the compactified radius and the polar angle: off the axis, at the
radius `κ tan β` and the polar angle `θ`, the frame components of the field times the weight
`sin β / cos² β` are the values of the tables at `(β, θ)`. Stored velocities are of this
kind, and so are the residuals of a differential operator applied to them and the sums and
multiples of such fields. Which finite sum is the `L²` pairing of two of them, with no
remainder?

## The idea

`IsTableField κ e₀ eπ F p` collects what the rule has to know of a field `F`: it is square
integrable, its weighted frame components off the axis are the values of the tables `p k`, and
the table `p k` has the parity `e₀ k` in `θ` about `0` and the parity `eπ k` about `π/2`. For
two fields with the same scale `κ` and the same parities the pairing over `ℝ³` is `4π κ³`
times the integral over the quadrant of the sum of the three products of tables against
`sin θ` (`integral_inner_eq_quadrant_of_tables`). In `θ` each product is an even cosine
series, so the sine rule is exact, and in `β` it is a trigonometric polynomial of degree
`Mβ + Nβ`, so the rule on the `2N` points `j π / N` of the period is exact for `N > Mβ + Nβ`
(`TrigPoly2.integral_integral_sum_mul_mul_sin_eq_periodRule`). No parity in `β` is used, and
the tables of the two fields may have different degrees.

Sums, differences and multiples of such fields and padded tables keep the property, so the
rule applies to a combination of stored fields and residuals with no new proof.

## Main results

All for every scale, every pair of parity patterns, all fields and all tables (scope: all).

* `IsTableField`: the property.
* `IsTableField.integral_inner_eq_periodRule`: for `κ > 0`, `N > Mβ + Nβ` and
  `P ≥ (Mθ + Nθ) / 2`, `P > 0`,
  `∫ ⟨F, H⟩ = 4π κ³ ∑_{j < 2N} ∑_{m ≤ P} W_j ω_m ∑_k p_k q_k` at the nodes
  `(j π / N, m π / (2P))`, with `W = quarterPeriodWeight N` and `ω = quarterSinWeight P`.
* `IsTableField.add`, `IsTableField.sub`, `IsTableField.const_smul`, `IsTableField.resize`:
  the property for `F + H`, `F - H`, `c • F` and for the tables padded to larger degrees.
* `IsTableField.sum_eval_mul_eval_pi_sub`, `IsTableField.weighted_inner_eq_sum_eval`: the sum of
  the products of the tables is even under `θ ↦ π - θ`, and off the axis it is the pairing of
  the two fields times `sin² β / cos⁴ β`.

## Relations

Uses `integral_inner_eq_quadrant_of_tables` (`QuadrantIntegration.lean`, staged),
`TrigPoly2.integral_integral_sum_mul_mul_sin_eq_periodRule` (`PeriodRule.lean`, staged),
PDEAtlas's `ParityAtθ` with `ParityAtθ.add`, `sub`, `smul`, `resize`, and
`MeasureTheory.integrable_inner_of_memLp_two`. The symmetry of the sum of products under
`θ ↦ π - θ` is proved from the parities about `π/2`; PDEAtlas's
`TrigPoly2.sum_eval_mul_eval_pi_sub` has it for two families of one degree. The integral over
the complement of a ball is `IsTableField.setIntegral_compl_ball_inner_eq_quadrant`
(`TableFieldExterior.lean`), and the pairing with the rule in `β` alone, the integral in `θ`
kept, is `IsTableField.integral_inner_eq_sum_integral` and
`IsTableField.setIntegral_compl_ball_inner_eq_sum_integral` of that module. BlowupZoo's stored
odd fields and their residuals at a profile are instances
(`NavierStokes/Nonuniqueness/Exact/Candidates/OddTableField.lean`), and its rules for the
mass of a field, for a pair of fields and for the energy of a residual are cases of the rule
here.

## What stays open

The rule needs the values of the tables at the nodes; no program is here. The form with the
integral in `θ` in the place of the sum over the nodes in `θ` is in `TableFieldExterior.lean`;
the value of that integral from the coefficients of two rows is not stated. A field supported
on a ball is not of this kind: its tables are not trigonometric polynomials.
-/

@[expose] public noncomputable section

namespace PDE.CoordinateSystems.Spherical

open MeasureTheory Set Real PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Analysis
open scoped RealInnerProductSpace

variable {κ : ℝ} {e₀ eπ : Fin 3 → Bool} {F H : ℝ^3 → ℝ^3} {Mβ Mθ Nβ Nθ : ℕ}
  {p : Fin 3 → TrigPoly2 Mβ Mθ ℝ}

/-- **A field on `ℝ³` known through three tables.** The field `F` is square integrable; off the
axis, at the radius `κ tan β` with `β ∈ (0, π/2)` and the polar angle `θ ∈ (0, π)`, its frame
component `k` times `sin β / cos² β` is the value of the table `p k` at `(β, θ)`; and `p k` is
even or odd in `θ` about `0` and about `π/2` as `e₀ k` and `eπ k` say (`true` for even). -/
structure IsTableField (κ : ℝ) (e₀ eπ : Fin 3 → Bool) (F : ℝ^3 → ℝ^3)
    (p : Fin 3 → TrigPoly2 Mβ Mθ ℝ) : Prop where
  /-- The field is square integrable. -/
  memLp : MemLp F 2 volume
  /-- Off the axis the weighted frame components are the values of the tables. -/
  frame_eq : ∀ β ∈ Ioo (0 : ℝ) (π / 2), ∀ θ ∈ Ioo (0 : ℝ) π, ∀ φ k,
    sin β / cos β ^ 2 * ⟪frame θ φ k, F (point (κ * tan β) θ φ)⟫ = (p k).eval β θ
  /-- The parities of the tables in `θ` about `0`. -/
  parityθ₀ : ∀ k, ParityAtθ 0 (e₀ k) (p k)
  /-- The parities of the tables in `θ` about `π/2`. -/
  parityθπ : ∀ k, ParityAtθ (π / 2) (eπ k) (p k)

namespace IsTableField

/-- The sum of the three products of the tables of two fields known through tables, with one
pair of parity patterns, is even under `θ ↦ π - θ`: both tables of a component have the same
parity about `π/2`. -/
theorem sum_eval_mul_eval_pi_sub {q : Fin 3 → TrigPoly2 Nβ Nθ ℝ}
    (hF : IsTableField κ e₀ eπ F p) (hH : IsTableField κ e₀ eπ H q) (β θ : ℝ) :
    ∑ k, (p k).eval β (π - θ) * (q k).eval β (π - θ) = ∑ k, (p k).eval β θ * (q k).eval β θ :=
  Finset.sum_congr rfl fun k _ ↦ by
    have hθ : π - θ = 2 * (π / 2) - θ := by ring
    rw [hθ, hF.parityθπ k β θ, hH.parityθπ k β θ]
    generalize eπ k = e
    cases e <;> simp

/-- Off the axis the pairing of two fields known through tables, times `sin² β / cos⁴ β`, is the
sum of the three products of the tables: the frame is orthonormal. -/
theorem weighted_inner_eq_sum_eval {q : Fin 3 → TrigPoly2 Nβ Nθ ℝ}
    (hF : IsTableField κ e₀ eπ F p) (hH : IsTableField κ e₀ eπ H q) {β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) (π / 2)) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) (φ : ℝ) :
    sin β ^ 2 / cos β ^ 4 * ⟪F (point (κ * tan β) θ φ), H (point (κ * tan β) θ φ)⟫ =
      ∑ k, (p k).eval β θ * (q k).eval β θ := by
  rw [inner_eq_sum_frame θ φ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hF.frame_eq β hβ θ hθ φ k, ← hH.frame_eq β hβ θ hθ φ k]
  ring

/-- **The pairing over `ℝ³` of two fields known through tables, as a node sum.** Let `F` and
`H` be known through the tables `p` of degrees `(Mβ, Mθ)` and `q` of degrees `(Nβ, Nθ)`, with
one scale `κ > 0` and one pair of parity patterns. Then for `N > Mβ + Nβ` and
`P ≥ (Mθ + Nθ) / 2`, `P > 0`,

`∫ ⟨F, H⟩ = 4π κ³ ∑_{j < 2N} ∑_{m ≤ P} W_j ω_m ∑_k p_k q_k` at the nodes `(j π/N, m π/(2P))`,

with `W = quarterPeriodWeight N` and `ω = quarterSinWeight P`. The rule has no remainder. The
pairing is `4π κ³` times an integral over the quadrant (`integral_inner_eq_quadrant_of_tables`),
where the sum of the products is symmetric under `θ ↦ π - θ` by the parities about `π/2`, and
the rule on the period in `β` with the sine rule in `θ` is exact for the products
(`TrigPoly2.integral_integral_sum_mul_mul_sin_eq_periodRule`). -/
theorem integral_inner_eq_periodRule {q : Fin 3 → TrigPoly2 Nβ Nθ ℝ}
    (hF : IsTableField κ e₀ eπ F p) (hH : IsTableField κ e₀ eπ H q) (hκ : 0 < κ) {N P : ℕ}
    (hN : Mβ + Nβ < N) (hP : 0 < P) (hMP : (Mθ + Nθ) / 2 ≤ P) :
    ∫ x, ⟪F x, H x⟫ =
      4 * π * κ ^ 3 * ∑ j : Fin (2 * N), ∑ m : Fin (P + 1),
        quarterPeriodWeight N j * quarterSinWeight P m *
          ∑ k, (p k).eval (j * π / N) (m * π / (2 * P)) *
            (q k).eval (j * π / N) (m * π / (2 * P)) := by
  rw [integral_inner_eq_quadrant_of_tables hκ
    (integrable_inner_of_memLp_two hF.memLp hH.memLp)
    (S := fun k β θ ↦ (p k).eval β θ) (T := fun k β θ ↦ (q k).eval β θ)
    (fun k ↦ (p k).continuous_eval) (fun k ↦ (q k).continuous_eval) hF.frame_eq hH.frame_eq
    (hF.sum_eval_mul_eval_pi_sub hH)]
  rw [integral_integral_sum_mul_mul_sin_eq_periodRule Finset.univ p q hN hP hMP
    (fun k _ ↦ ⟨_, hF.parityθ₀ k, hH.parityθ₀ k⟩)
    (fun k _ ↦ ⟨_, hF.parityθπ k, hH.parityθπ k⟩)]

/-- The sum of two fields known through tables of the same degrees is known through the sums
of the tables. -/
theorem add {q : Fin 3 → TrigPoly2 Mβ Mθ ℝ} (hF : IsTableField κ e₀ eπ F p)
    (hH : IsTableField κ e₀ eπ H q) : IsTableField κ e₀ eπ (F + H) (p + q) where
  memLp := hF.memLp.add hH.memLp
  frame_eq β hβ θ hθ φ k := by
    rw [Pi.add_apply, Pi.add_apply, inner_add_right, mul_add, eval_add,
      hF.frame_eq β hβ θ hθ φ k, hH.frame_eq β hβ θ hθ φ k]
  parityθ₀ k := (hF.parityθ₀ k).add (hH.parityθ₀ k)
  parityθπ k := (hF.parityθπ k).add (hH.parityθπ k)

/-- The difference of two fields known through tables of the same degrees is known through the
differences of the tables. -/
theorem sub {q : Fin 3 → TrigPoly2 Mβ Mθ ℝ} (hF : IsTableField κ e₀ eπ F p)
    (hH : IsTableField κ e₀ eπ H q) : IsTableField κ e₀ eπ (F - H) (p - q) where
  memLp := hF.memLp.sub hH.memLp
  frame_eq β hβ θ hθ φ k := by
    rw [Pi.sub_apply, Pi.sub_apply, inner_sub_right, mul_sub, eval_sub,
      hF.frame_eq β hβ θ hθ φ k, hH.frame_eq β hβ θ hθ φ k]
  parityθ₀ k := (hF.parityθ₀ k).sub (hH.parityθ₀ k)
  parityθπ k := (hF.parityθπ k).sub (hH.parityθπ k)

/-- A real multiple of a field known through tables is known through the multiples of the
tables. -/
theorem const_smul (hF : IsTableField κ e₀ eπ F p) (c : ℝ) :
    IsTableField κ e₀ eπ (c • F) (c • p) where
  memLp := hF.memLp.const_smul c
  frame_eq β hβ θ hθ φ k := by
    rw [Pi.smul_apply, Pi.smul_apply, real_inner_smul_right, eval_smul,
      Algebra.algebraMap_self_apply, ← hF.frame_eq β hβ θ hθ φ k]
    ring
  parityθ₀ k := (hF.parityθ₀ k).smul c
  parityθπ k := (hF.parityθπ k).smul c

/-- A field known through tables is known through the same tables padded to larger degrees. -/
theorem resize (hF : IsTableField κ e₀ eπ F p) (h₁ : Mβ ≤ Nβ) (h₂ : Mθ ≤ Nθ) :
    IsTableField κ e₀ eπ F (fun k ↦ ((p k).resize : TrigPoly2 Nβ Nθ ℝ)) where
  memLp := hF.memLp
  frame_eq β hβ θ hθ φ k := by
    rw [eval_resize h₁ h₂]
    exact hF.frame_eq β hβ θ hθ φ k
  parityθ₀ k := (hF.parityθ₀ k).resize h₁ h₂
  parityθπ k := (hF.parityθπ k).resize h₁ h₂

end IsTableField

end PDE.CoordinateSystems.Spherical
