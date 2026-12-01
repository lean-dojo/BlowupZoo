/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Bootstrap.NonlinearCoefficient
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.Algebra

/-!
# A spatial cross bound for the canonical weights

The mixed endpoint vorticity envelope and the certified derivative-weight
comparison give `Z₃ ≤ 37` with Young parameter `b = 18`. The remaining rational
inequality is certified on four closed cells by degree-seven Bernstein controls.
The other spatial nonlinear coefficients are bounded in `SpatialMargins`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 10.2, the coefficient `Z₃` of (10.20), for which Chen, Hou
  and Huang choose `b₃ = 10`.
-/

@[expose] public section

noncomputable section

open Set Polynomial
open scoped BigOperators

namespace DeGregorio.Stability.EvolvedSpatial

open _root_.DeGregorio.LinearStability Profiles CAS.Splines
open TimeDerivative.Coercivity.MixedMoment
open TimeDerivative.Coercivity.MixedMoment.Majorant

private def crossMarginPolynomial : ℚ[X] :=
  5108796 * X ^ 7 - 102175920 * X ^ 6 + 994805325 * X ^ 5 +
    19171001750 * X ^ 4 - 240309927500 * X ^ 3 + 466509375000 * X ^ 2 -
    2073375000000 * X + 20733750000000

private def crossMarginControls : Fin 4 → Fin 8 → ℚ :=
  ![![20733750000000, 139952812500000 / 7, 135741269531250 / 7,
      263501305140625 / 14, 1019038132359375 / 56, 558672332890625 / 32,
      1856170030234375 / 112, 62141370234375 / 4],
    ![62141370234375 / 4, 1623746702890625 / 112, 2981013020859375 / 224,
      191381327953125 / 16, 293442295921875 / 28, 124814003828125 / 14,
      102849330703125 / 14, 5884137109375],
    ![5884137109375, 61906508359375 / 14, 6132622734375 / 2,
      53988525640625 / 28, 128749601171875 / 112, 203114597578125 / 224,
      158567118046875 / 112, 11774337890625 / 4],
    ![11774337890625 / 4, 500795803828125 / 112, 1572029340703125 / 224,
      75952528906250 / 7, 228011007703125 / 14, 165946957187500 / 7,
      234994881250000 / 7, 46443600000000]]

private theorem crossMargin_identity (j : Fin 4) :
    crossMarginPolynomial.comp (C (5 * (j.val : ℚ) / 2) + C (5 / 2) * X) =
      ∑ k : Fin 8, C (crossMarginControls j k) * bernsteinPolynomial ℚ 7 k := by
  apply Polynomial.funext
  intro x
  fin_cases j <;>
    norm_num [crossMarginPolynomial, crossMarginControls, Fin.sum_univ_succ,
      bernsteinPolynomial, Nat.choose, Polynomial.eval_comp] <;> ring

private theorem crossMargin_certificate (j : Fin 4) :
    HasNonnegativeBernsteinCertificate (crossMarginPolynomial.map (Rat.castHom ℝ))
      (5 * (j.val : ℝ) / 2) (5 * ((j.val : ℝ) + 1) / 2) := by
  refine ⟨7, fun k ↦ (crossMarginControls j k : ℝ), ?_, ?_⟩
  · have h := congrArg (Polynomial.map (Rat.castHom ℝ)) (crossMargin_identity j)
    simp only [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_sum,
      bernsteinPolynomial.map] at h
    convert h using 1 <;> push_cast <;> congr 3 <;> cas
  · intro k
    change 0 ≤ (crossMarginControls j k : ℝ)
    exact_mod_cast (show (0 : ℚ) ≤ crossMarginControls j k by
      fin_cases j <;> fin_cases k <;> norm_num [crossMarginControls])

/-- The cross margin polynomial is nonnegative on `[0, 10]`. The proof splits `[0, 10]` into four
intervals of length `5/2` and applies `crossMargin_certificate` on each: there the polynomial has
nonnegative Bernstein coefficients of degree seven. -/
private theorem crossMargin_nonneg {x : ℝ} (hx : x ∈ Icc 0 10) :
    0 ≤ (crossMarginPolynomial.map (Rat.castHom ℝ)).eval x := by
  rcases le_total x (5 / 2) with h | h
  · exact (crossMargin_certificate 0).nonneg (by norm_num) (by norm_num; exact ⟨hx.1, h⟩)
  rcases le_total x 5 with h' | h'
  · exact (crossMargin_certificate 1).nonneg (by norm_num) (by norm_num; exact ⟨h, h'⟩)
  rcases le_total x (15 / 2) with h'' | h''
  · exact (crossMargin_certificate 2).nonneg (by norm_num) (by norm_num; exact ⟨h', h''⟩)
  exact (crossMargin_certificate 3).nonneg (by norm_num) (by norm_num; exact ⟨h'', hx.2⟩)

/-- The mixed envelope satisfies the rational budget for the cross term. -/
private theorem canonical_envelope_cross_budget {x : ℝ} (hx : x ∈ Ioo 0 10) :
    (1225 / 1552 : ℝ) * envelope x ^ 2 / (1 + x ^ 2 / 100) ≤ 342 := by
  have hmargin := crossMargin_nonneg (show x ∈ Icc 0 10 from ⟨hx.1.le, hx.2.le⟩)
  have hid :
      342 * 1552 * (100 + x ^ 2) * envelopePolynomial x -
          1225 * 11200000000 * x ^ 3 * (10 - x) =
        512 * (crossMarginPolynomial.map (Rat.castHom ℝ)).eval x := by
    unfold envelopePolynomial crossMarginPolynomial
    norm_num
    cas
  have hcleared :
      1225 * 11200000000 * x ^ 3 * (10 - x) ≤
        342 * 1552 * (100 + x ^ 2) * envelopePolynomial x := by
    linarith only [hid, hmargin]
  rw [envelope_sq_eq hx]
  have hden : 0 < 1552 * (100 + x ^ 2) * envelopePolynomial x :=
    mul_pos (by positivity) (envelopePolynomial_pos hx)
  have hquot : 1225 * 11200000000 * x ^ 3 * (10 - x) /
      (1552 * (100 + x ^ 2) * envelopePolynomial x) ≤ 342 :=
    (div_le_iff₀ hden).mpr (by nlinarith only [hcleared])
  convert hquot using 1
  cas

/-- The canonical weights and mixed vorticity envelope give `Z₃ ≤ 37`. -/
theorem spatialCrossCoefficient_canonical_envelope_le {x : ℝ} (hx : x ∈ Ioo 0 10) :
    spatialCrossCoefficient 18 (envelope x)
      (derivativeEnergyWeight 10 (interpolatedProfile exactSlopes) x)
      (comparisonPsi x) ≤ 37 := by
  apply (spatialCrossCoefficient_canonical_le hx (by norm_num : (0 : ℝ) < 18)).trans
  have hbudget := canonical_envelope_cross_budget hx
  have hscaled := div_le_div_of_nonneg_right hbudget (by norm_num : (0 : ℝ) ≤ 18)
  have hid :
      (1225 / 1552 : ℝ) * envelope x ^ 2 / (18 * (1 + x ^ 2 / 100)) =
        ((1225 / 1552 : ℝ) * envelope x ^ 2 / (1 + x ^ 2 / 100)) / 18 := by
    cas
  rw [hid]
  linarith only [hscaled]

end DeGregorio.Stability.EvolvedSpatial
