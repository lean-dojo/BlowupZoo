/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Tangent projection and pressure cancellation

The pressure term `ikm n_Φ π_m` in the amplitude equation (7.5) is eliminated by projecting onto
`n_Φ^⊥`. This gives the projected operator `A_Φ` of (7.6) and the pulse equation
`t' = A_Φ t - m²d t - proj_{n_Φ^⊥} f` with the pressure coefficient of (7.13). The algebra holds in
an arbitrary real inner-product space. Writing `Kt` for the value of `K` at `t` and `δ` for the
viscous coefficient `m²d`, the projected right-hand side has the normal component required by
tangency, the pressure cancels the normal residual, and the tangency defect `n_Φ · t` solves
`h' = -δh`, so it stays zero when it starts at zero.

## Main definitions

* `tangentProj`: the projection onto `n_Φ^⊥`.
* `projectedRhs`: the projected right-hand side.
* `pressureCoefficient`: the pressure coefficient of (7.13).

## Main results

* `normal_projectedRhs_of_tangent`: the normal component of the projected right-hand side.
* `projected_balance`, `pressure_cancellation`: the pressure cancels the normal residual.
* `complex_pressure_sign`: the sign of the complex pressure term.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 7.1: the elimination of the pressure from equation (7.5), giving (7.6), and the pressure
  coefficient of equation (7.13).
-/

public section

namespace NavierStokes.TangentProjection

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped InnerProductSpace

/-- Orthogonal projection onto the hyperplane perpendicular to `n`, for `n ≠ 0`. -/
@[expose] def tangentProj (n f : E) : E := f - (⟪n, f⟫_ℝ / ⟪n, n⟫_ℝ) • n

/-- The right-hand side `A_Φ t - δt - proj_{n^⊥} f` of (7.13), with `A_Φ` from (7.6). -/
@[expose] def projectedRhs (n n' t Kt f : E) (δ : ℝ) : E :=
  -Kt + ((⟪n, Kt⟫_ℝ - ⟪n', t⟫_ℝ) / ⟪n, n⟫_ℝ) • n - δ • t - tangentProj n f

/-- The coefficient `(n·Kt - n'·t + n·f)/|n|²` of `n` canceled by the pressure; (7.13) sets
`π_m = i · pressureCoefficient / (km)`. -/
@[expose] def pressureCoefficient (n n' t Kt f : E) : ℝ :=
  (⟪n, Kt⟫_ℝ - ⟪n', t⟫_ℝ + ⟪n, f⟫_ℝ) / ⟪n, n⟫_ℝ

/-- If `n·t = 0`, the projected field has normal component `-n'·t`, as tangency requires:
the projection of `f` is orthogonal to `n`, and the damping term `δ(n·t)` vanishes. -/
theorem normal_projectedRhs_of_tangent {n : E} (hn : n ≠ 0)
    (n' t Kt f : E) (δ : ℝ) (ht : ⟪n, t⟫_ℝ = 0) :
    ⟪n, projectedRhs n n' t Kt f δ⟫_ℝ = -⟪n', t⟫_ℝ := by
  have hn2 : ⟪n, n⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hn
  simp only [projectedRhs, tangentProj, inner_sub_right, inner_add_right, inner_neg_right,
    inner_smul_right, ht, div_mul_cancel₀ _ hn2]
  ring

/-- The projected right-hand side plus `Kt + δt + f` is the pressure coefficient times `n`. -/
theorem projected_balance (n n' t Kt f : E) (δ : ℝ) :
    projectedRhs n n' t Kt f δ + Kt + δ • t + f =
      pressureCoefficient n n' t Kt f • n := by
  unfold projectedRhs tangentProj pressureCoefficient
  module

/-- Subtracting the pressure term leaves `-f`, the balance (7.5) in real form. -/
theorem pressure_cancellation (n n' t Kt f : E) (δ : ℝ) :
    projectedRhs n n' t Kt f δ + Kt + δ • t -
      pressureCoefficient n n' t Kt f • n = -f := by
  have h := projected_balance n n' t Kt f δ
  rw [← h]
  abel

/-- With `c = km ≠ 0` and `π = iA/c` as in (7.13), the pressure gradient `icπ` equals `-A`,
which fixes the sign of the pressure term in (7.5). -/
theorem complex_pressure_sign (A c : ℂ) (hc : c ≠ 0) :
    (Complex.I * c) * (Complex.I * A / c) = -A := by cas

end

end NavierStokes.TangentProjection
