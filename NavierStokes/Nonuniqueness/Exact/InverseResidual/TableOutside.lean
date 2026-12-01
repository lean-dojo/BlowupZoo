/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateTable

/-!
# The energy of a table field outside a ball

## Motivation

A certificate of the residuals of the inverse fields of Hou, Wang and Yang (arXiv:2509.25116v3,
(4.77), p. 43) compares the forcing `Q ψ̄_j`, which vanishes outside `B(0, 32)`, with a field
`P_j` given by trigonometric tables in the compactified radius. Outside the ball only `P_j` is
left. What is its energy there, for any tables?

## The idea

A table field has the frame components `cos² β / sin β` times the tables at the radius
`s tan β`. In these variables the volume element is `s³ tan² β / cos² β dβ sin θ dθ dφ`, so the
energy outside `B(0, R)` is `4π s³` times the integral of the summed squares of the tables over
`β ∈ [arctan (R / s), π/2]` and `θ ∈ [0, π/2]`, against `sin θ`. PDEAtlas has this for every
field of this form. For tables with coefficients on `cos 2mβ` times the three angular families
of the velocity type, the double integral is a quadratic form of the coefficients with moments
in `β` and in `θ` that are known in closed form.

## Main results

* `integral_compl_ball_tableField` (scope: all scales, all radii, all tables with the parities
  of the velocity tables): the energy outside `B(0, R)` as `s³ 4π` times the double integral.
* `integral_compl_ball_tableField_intermediateTable` (scope: all coefficient arrays of the class
  of level 8's intermediate tables, all degrees at which they are read): the same as the
  quadratic form of the coefficients.

## Relations

`setLIntegral_compl_ball_sq_compactifiedFrameField` (PDEAtlas), `tableField`,
`memLp_two_tableField`, `VelocityParity.axis`, `VelocityParity.sum_sq_pi_sub`
(`OperatorNodes.lean`), `velocityParity_intermediateTable`,
`integral_integral_sum_sq_intermediateTable` (`IntermediateTable.lean`). Level 8's
`integral_compl_ball_intermediateField` (`IntermediateField.lean`) is the first statement for
its 19 tables at `s = 22`, `R = 32`, times the square of the normalization `(4π)^(-1/2)` of its
fields; its proof is the one used here. `November.even_residual_le_of_tables`
(`Exact/Candidates/ResidualSplit.lean`) takes the left side as its hypothesis `hout`.

## What stays open

The bound of the quadratic form from rounded moments (level 8's `integral_integral_exterior_le`,
for its tables and the sizes `301`, `150`) is not restated here for a variable table.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): (4.77), p. 43.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems.Spherical
open scoped ENNReal

/-- **The energy of a table field outside a ball.** For tables `p` with the parities of the
velocity tables, a scale `s > 0` and a radius `R > 0`, with `β₀ = arctan (R / s)`,

`∫_{|x| ≥ R} ‖tableField s p‖² = s³ · 4π ∫_{β₀}^{π/2} ∫₀^{π/2} ∑ₖ p_k(β, θ)² sin θ dθ dβ`. -/
theorem integral_compl_ball_tableField {Dβ Dθ : ℕ} {s : ℝ} (hs : 0 < s)
    {p : Fin 3 → TrigPoly2 Dβ Dθ ℝ} (hp : VelocityParity p) {R : ℝ} (hR : 0 < R) :
    ∫ x in (Metric.ball (0 : ℝ^3) R)ᶜ, ‖tableField s p x‖ ^ 2 =
      s ^ 3 * (4 * Real.pi * ∫ β in Real.arctan (R / s)..(Real.pi / 2),
        ∫ θ in (0 : ℝ)..(Real.pi / 2), (∑ k, (p k).eval β θ ^ 2) * Real.sin θ) := by
  have hm : AEStronglyMeasurable (tableField s p) volume :=
    (memLp_two_tableField hs hp).aestronglyMeasurable
  have hI : 0 ≤ ∫ β in Real.arctan (R / s)..(Real.pi / 2), ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (∑ k, (p k).eval β θ ^ 2) * Real.sin θ :=
    intervalIntegral.integral_nonneg (Real.arctan_lt_pi_div_two _).le fun β _ ↦
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ hθ ↦
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
  have hl := setLIntegral_compl_ball_sq_compactifiedFrameField
    (T := fun k β θ ↦ (p k).eval β θ) hs (fun k ↦ (p k).continuous_eval) hp.axis
    hp.sum_sq_pi_sub hR
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hm.norm.pow 2).restrict]
  change (∫⁻ x in (Metric.ball (0 : ℝ^3) R)ᶜ,
    ENNReal.ofReal (‖compactifiedFrameField s (fun k β θ ↦ (p k).eval β θ) x‖ ^ 2)).toReal = _
  rw [hl, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hs.le 3)
    (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hI))]

/-- **The energy outside a ball of a table of the intermediate class.** For coefficients
`c k m l` on `cos (2mβ) Θ_{k,l}(θ)`, read at any degrees `Dβ ≥ 2K`, `Dθ ≥ 2L`, the energy of the
table field outside `B(0, R)` is `s³ · 4π` times the quadratic form of the coefficients with the
moments `∫_{arctan (R/s)}^{π/2} cos (2mβ) cos (2m'β)` and `∫₀^{π/2} Θ_{k,l} Θ_{k,l'} sin θ`. -/
theorem integral_compl_ball_tableField_intermediateTable {K L Dβ Dθ : ℕ}
    (c : Fin 3 → Fin (K + 1) → Fin L → ℝ) (h₁ : 2 * K ≤ Dβ) (h₂ : 2 * L ≤ Dθ) {s R : ℝ}
    (hs : 0 < s) (hR : 0 < R) :
    ∫ x in (Metric.ball (0 : ℝ^3) R)ᶜ,
        ‖tableField s (fun k ↦ ((intermediateTable c k).resize : TrigPoly2 Dβ Dθ ℝ)) x‖ ^ 2 =
      s ^ 3 * (4 * Real.pi * ∑ k, ∑ m, ∑ l, ∑ m', ∑ l', c k m l * c k m' l' *
        ((∫ β in Real.arctan (R / s)..(Real.pi / 2),
            Real.cos (2 * m * β) * Real.cos (2 * m' * β)) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), thetaMode k l θ * thetaMode k l' θ * Real.sin θ)) := by
  rw [integral_compl_ball_tableField hs (velocityParity_intermediateTable c h₁ h₂) hR]
  simp only [eval_resize h₁ h₂]
  rw [integral_integral_sum_sq_intermediateTable]

end NavierStokes.Nonuniqueness.FiniteRank
