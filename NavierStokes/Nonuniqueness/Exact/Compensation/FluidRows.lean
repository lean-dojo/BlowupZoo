/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Final
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.Instance

/-!
# The inequality (4.71) from its bound at the rows of the mesh inside the ball

## Motivation

`November.strain_compensation_of_inner` leaves the bound (4.71) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 42) for `β ∈ (0, arctan(32/22)]`, where the matrix is `G + Q`. The
certificate of the outer bound starts at the row `869` of the mesh, at
`β = 869 π / 2820 < arctan(32/22)`. What is left when both it and (4.70) are used?

## The idea

Between the row `869` and the boundary of the ball the matrix is `G + Q` with `Q ⪰ 0`, by the
certificate of (4.70), and the form of `G` is at least `-0.178 |w|²` there, by the certificate
of the outer bound. So the bound holds on this strip with room, and (4.71) is left only for
`β ∈ (0, 869 π / 2820]`: a rectangle whose upper side is a row of the mesh.

## Main results

* `November.compensation_normalizedMatrix_nonneg` (one example, the November `Q`): the frame
  matrix of `Q` is nonnegative for `t ∈ [0, π/2]` and `θ ∈ [0, π/2]`. No hypothesis.
* `November.strain_compensation_of_inner_rows` (one example, the November data): (4.71) from its
  bound for `β ∈ (0, 869 π / 2820]`. Conditional: that bound is a hypothesis.

## Relations

`November.strain_compensation_of_inner` and `November.Strain.outer_lower`
(`ExactCert/Strain/Final.lean`), `November.Bands.hat_nonneg_of_checks` with the tests
`Bands.hatSecondChecks`, `Bands.hatLowerChecks` (`ExactCert/Compensation/Final.lean`,
`Instance.lean`), `Expansion.dotProduct_normalizedMatrix_nonneg_of_hat`
(`Compensation/Quotient.lean`). The frame form of `Q` is the one that `November.compensation_nonneg`
transfers to `ℝ³`. `November.strain_compensation` (`../../ExactCert/Strain/InnerFinal.lean`) applies
`strain_compensation_of_inner_rows` to `November.Strain.inner_lower`.

## What stays open

Nothing for (4.71): the bound for `β ∈ (0, 869 π / 2820]` is `November.Strain.inner_lower`,
and `November.strain_compensation` (`../../ExactCert/Strain/InnerFinal.lean`) is
`StrainCompensation` without hypotheses.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.SpectralProfile Set Finset Matrix

/-- **The frame matrix of the November `Q` is nonnegative on the quarter square**: for
`t ∈ [0, π/2]`, `θ ∈ [0, π/2]` and every `y`, `0 ≤ yᵀ Q(t, θ) y`. It is the statement about the
expansion from which (4.70) follows, with the tests of the bands of `Q̂` that the kernel has
run. -/
theorem compensation_normalizedMatrix_nonneg {t θ : ℝ} (ht : t ∈ Icc 0 (Real.pi / 2))
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) (y : Fin 3 → ℝ) :
    0 ≤ y ⬝ᵥ compensation.normalizedMatrix t θ *ᵥ y :=
  compensation.dotProduct_normalizedMatrix_nonneg_of_hat (fun _ ↦ rfl) ht
    (Bands.hat_nonneg_of_checks Bands.hatSecondChecks Bands.hatLowerChecks ht hθ y)

/-- **(4.71) for the November data from its bound at the rows inside the ball.** Conditional: if
`-η₁ |w|² ≤ wᵀ (G(β, θ) + Q) w` for `β ∈ (0, 869 π / 2820]`, `θ ∈ [0, π/2]` and every `w`, with
the expansion of `Q` at `t = (11 π / 32) tan β`, then (4.71) holds at every point `x ≠ 0`
(`StrainCompensation`). For `β` between `869 π / 2820` and `arctan(32/22)` the form of `G` is at
least `-0.178 |w|²` (`Strain.outer_lower`) and the form of `Q` is nonnegative
(`compensation_normalizedMatrix_nonneg`). -/
theorem strain_compensation_of_inner_rows
    (hin : ∀ β ∈ Ioc 0 (869 * Strain.meshStep), ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ w : Fin 3 → ℝ,
      -eta1 * ∑ i, w i ^ 2 ≤ ∑ i, ∑ j, w i * w j *
        ((profile.gradientTrig i j).eval β θ +
          compensation.normalizedMatrix (11 * Real.pi / 32 * Real.tan β) θ i
              j)) : StrainCompensation := by
  refine strain_compensation_of_inner fun β hβ θ hθ w ↦ ?_
  rcases le_or_gt β (869 * Strain.meshStep) with h | h
  · exact hin β ⟨hβ.1, h⟩ θ hθ w
  · have hβ2 : β < Real.pi / 2 := hβ.2.trans_lt (Real.arctan_lt_pi_div_two _)
    have htan0 : 0 ≤ Real.tan β := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hβ.1.le hβ2.le
    have htan : Real.tan β ≤ 32 / 22 := by
      have h1 : Real.arctan (Real.tan β) ≤ Real.arctan (32 / 22) := by
        rw [Real.arctan_tan (by linarith [hβ.1, Real.pi_pos]) hβ2]
        exact hβ.2
      exact Real.arctan_strictMono.le_iff_le.mp h1
    have ht : 11 * Real.pi / 32 * Real.tan β ∈ Icc 0 (Real.pi / 2) := by
      refine ⟨mul_nonneg (by positivity) htan0, ?_⟩
      have h2 := mul_le_mul_of_nonneg_left htan (by positivity : (0 : ℝ) ≤ 11 * Real.pi / 32)
      linarith
    have hQ := compensation_normalizedMatrix_nonneg ht hθ w
    have hG := Strain.outer_lower β ⟨h.le, hβ2.le⟩ θ hθ w
    have hS : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
    have hη : -eta1 ≤ -(178 / 1000 : ℝ) := by
      unfold eta1
      norm_num
    have esum : ∑ i, ∑ j, w i * w j * ((profile.gradientTrig i j).eval β θ +
        compensation.normalizedMatrix (11 * Real.pi / 32 * Real.tan β) θ i j) =
        ∑ i, ∑ j, w i * w j * (profile.gradientTrig i j).eval β θ +
          w ⬝ᵥ compensation.normalizedMatrix (11 * Real.pi / 32 * Real.tan β) θ *ᵥ w := by
      rw [← CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ ↦ by ring
    rw [esum]
    have h3 := mul_le_mul_of_nonneg_right hη hS
    linarith

end NavierStokes.Nonuniqueness.Exact.November
