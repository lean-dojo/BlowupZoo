/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.TwoPointTendency
public import EulerBlowup.Boundary.Stability.VelocityDifference

/-!
# The comparison forcing in Hölder form

## Motivation

The Hölder components of the Euler energy are estimated at pairs of points. How large is the
Hölder difference at a pair of the comparison forcing, the sum of the Euler terms of the equation
of `W₁` minus their Boussinesq counterparts? (step 4 of the Euler outline, the two-point form of
the comparison of Part I, Section 6.4.9; questions `bb-steps` and `bb-euler`)

## The idea

The field `tendency` of `TwoPointComparisons` bounds the Hölder difference
`μ_{h,j} gⱼ |δ(Comp_j ψⱼ)|` of the comparison forcing on the pairs of the active disc. Each
piece of the comparison forcing has its own argument. The residual, finite-rank and coupling
differences are bounded in the norms `Xⱼ` of `E_{4,m}` (`InnerComparisons`), whose Hölder parts
are exactly this difference. The linear modes enter through their coefficients and a Hölder
bound of the ranges. The finite-rank velocity difference enters through its Hölder form. The
rate and the stretching differences on `W₁` are products of the derivative differences
`a = ∂ₖ(u - w)ₗ` of the 3D and the planar velocities with the components of `W₁`, bounded by the
product estimate: with `aJ(x) - aJ(z) = a(x) δJ + (a(x) - a(z)) J(z)`, the Hölder forms of
`IsVelocityHolderClose` control `a(x) - a(z)` near the origin directly and beyond the unit
circle through `ψ₁ a`, and `|J(z)| ≲ ψ₁(x)` on close pairs there, since
`ψ_{2,3}/ψ₁ ≍ |x|^{1/3}` while the growing weights of `η`, `ξ` grow like `|x|^{α_{g,n}}`.

## Main results

* `holderScale_mul_holderGap_mul_abs_mul_sub_le`: the product estimate
  `μ_{h,j} gⱼ |a(x)J(x) - a(z)J(z)| ≤ ε E + ε Gⱼ (3 M + 401 M')` (all functions `a`, `J` with the
  stated bounds, all pairs with `x` in the quadrant).
* `SplitHistory.abs_remainder_mul_holderWeight_le_mul_holderWeight_zero`:
  `|W₁ₖ ψₖ|(z) ≤ 10⁴ E_* Σ μ_{g,i}⁻¹ ψ₁(x)` for `k ≠ 0` on close pairs beyond the unit circle, at
  a time with `E_{4,m} ≤ E_*` (all split histories).
* `InnerComparisons.exists_tendencyComparison`: the field `tendency`. From `InnerComparisons`
  with the constant `K`, a Hölder bound `M_F` of the ranges of the linear modes and the Hölder
  form of the finite-rank velocity comparison, there are `K'` and `ν₁'` such that
  `μ_{h,j} gⱼ |δ(Comp_j ψⱼ)| ≤ K' (δ + ν^{-γ})` on the pairs of the active disc (all profiles
  with `P.Spec`, all data and budgets with the bundle, all histories at their bootstrap times;
  `K'` is given in terms of `K`, `M_F` and the constants of the energy).

## Relations

The comparison forcing `SplitHistory.comparisonForcing` and its pieces (`rateDifference`,
`velocityTermDifference`) are defined in `ForcingComparison.lean`; the comparisons and the
closeness forms `IsVelocityClose`, `IsVelocityHolderClose` in `InnerComparisons.lean`; the bound
`remainderHolderBound` of `|W₁ₖ ψₖ|` in `TwoPointTendency.lean`, which proves the one-point
companion `tendencyPoint` of this field.

`exists_twoPointComparisons` (`InnerInputs.lean`) applies
`InnerComparisons.exists_tendencyComparison` with the Hölder bound of the ranges from
`exists_holder_modeRange_le` (`ModeRangeBounds.lean`) and the Hölder form of the finite-rank
velocity comparison from `exists_finiteRankVelocityHolder` (`FiniteRankVelocityHolder.lean`),
and gets the field
`tendency` of `TwoPointComparisons` (`TwoPointBounds.lean`). No other module uses the product
estimate or the bound of `W₁ₖ ψₖ`.

## What stays open

The structure `InnerComparisons`, the Hölder bound `M_F` of the ranges of the linear modes and the
Hölder form of the finite-rank velocity comparison are hypotheses of
`InnerComparisons.exists_tendencyComparison`. `InnerInputs.lean` supplies all three. The
constants are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.4.9.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE IncompressibleFlow
open scoped Topology ENNReal

set_option linter.missingDocs true

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
  {χ : ℝ → ℝ} {ν : ℝ}

/-! ### The Hölder differences of products with small coefficients -/

/-- **The Hölder difference of a product with a small coefficient**, the product estimate of
Part I, Section 6.4.9: let `|a| ≤ ε` at `x` and `z`, `a` be `ε |h|^{1/2}`-Hölder near the origin
(`|x|, |z| ≤ 2`) and `ψ₁ a` be `ε |h|^{1/2}`-Hölder away from it (`|x|, |z| ≥ 1`), the forms of
`IsVelocityHolderClose`, and let `μ_{h,j} |δJ| gⱼ ≤ E`, `|J(z)| ≤ M` and, on the pairs beyond the
unit circle at distance below `1/2`, `|J(z)| ≤ M' ψ₁(x)` with `M' ≥ 0`. Then
`μ_{h,j} gⱼ |a(x)J(x) - a(z)J(z)| ≤ ε E + ε Gⱼ (3 M + 401 M')`, `Gⱼ = gⱼ(0, 1)`: with
`aJ(x) - aJ(z) = a(x) δJ + (a(x) - a(z)) J(z)`, the increment of `a` is `≤ 2ε` on far pairs,
`≤ ε |h|^{1/2}` near the origin, and `≤ (ε |h|^{1/2} + ε |δψ₁|)/ψ₁(x)` beyond the unit circle.
The rate and the stretching differences of the comparison forcing are products of this kind, so
this estimate is the tool of `InnerComparisons.exists_tendencyComparison`. -/
theorem holderScale_mul_holderGap_mul_abs_mul_sub_le {j : Fin 3} {a J : ℝ^2 → ℝ} {x z : ℝ^2}
    (hx : x ∈ quadrant) (hxz : x ≠ z) {ε E M M' : ℝ} (hM'0 : 0 ≤ M') (hax : |a x| ≤ ε)
    (haz : |a z| ≤ ε)
    (hnear : ‖x‖ ≤ 2 → ‖z‖ ≤ 2 → |a x - a z| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ))
    (hfar : 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
      |holderWeight 0 x * a x - holderWeight 0 z * a z| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ))
    (hJ : (holderScale j : ℝ) * (|J x - J z| * holderGap j (x - z)) ≤ E) (hM : |J z| ≤ M)
    (hM' : 1 ≤ ‖x‖ → 1 ≤ ‖z‖ → ‖x - z‖ < 1 / 2 → |J z| ≤ M' * holderWeight 0 x) :
    (holderScale j : ℝ) * holderGap j (x - z) * |a x * J x - a z * J z| ≤
      ε * E + ε * (holderGapBound j * (3 * M + 401 * M')) := by
  -- `a(x) J(x) - a(z) J(z) = a(x) (J(x) - J(z)) + (a(x) - a(z)) J(z)`: the first part is `ε E`
  have hε : 0 ≤ ε := (abs_nonneg _).trans hax
  have hμ : (holderScale j : ℝ) ≤ 1 := by fin_cases j <;> norm_num [holderScale]
  have hμ0 : (0 : ℝ) ≤ holderScale j := by fin_cases j <;> norm_num [holderScale]
  have hg0 := holderGap_nonneg j (x - z)
  have hG := holderGap_mul_sqrt_norm_le j (x - z)
  have hGb : 0 ≤ holderGapBound j := holderGap_nonneg j _
  have hr : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  have hs : ‖x - z‖ ^ (1 / 2 : ℝ) = √‖x - z‖ := (Real.sqrt_eq_rpow _).symm
  rw [hs] at hnear hfar
  have hsq0 : 0 < √‖x - z‖ := Real.sqrt_pos.2 hr
  have hJz0 := abs_nonneg (J z)
  have hda0 := abs_nonneg (a x - a z)
  have h401 : 0 ≤ ε * (holderGapBound j * (401 * M')) := by positivity
  -- the second part `g |a(x) - a(z)| |J(z)|`
  have hsec : holderGap j (x - z) * (|a x - a z| * |J z|) ≤
      ε * (holderGapBound j * (3 * M + 401 * M')) := by
    by_cases hbig : 1 / 2 ≤ ‖x - z‖
    · have hs2 : (7 / 10 : ℝ) ≤ √‖x - z‖ := Real.le_sqrt_of_sq_le (by nlinarith)
      have hg : holderGap j (x - z) ≤ 3 / 2 * holderGapBound j := by nlinarith
      have hda : |a x - a z| ≤ 2 * ε := (abs_sub _ _).trans (by linarith)
      calc holderGap j (x - z) * (|a x - a z| * |J z|)
          ≤ 3 / 2 * holderGapBound j * (2 * ε * M) := by gcongr
        _ = ε * (holderGapBound j * (3 * M)) := by ring
        _ ≤ ε * (holderGapBound j * (3 * M + 401 * M')) := by nlinarith
    · push Not at hbig
      by_cases hn : ‖x‖ ≤ 2 ∧ ‖z‖ ≤ 2
      · have hda := hnear hn.1 hn.2
        calc holderGap j (x - z) * (|a x - a z| * |J z|)
            ≤ holderGap j (x - z) * (ε * √‖x - z‖ * M) := by gcongr
          _ = ε * M * (holderGap j (x - z) * √‖x - z‖) := by ring
          _ ≤ ε * M * holderGapBound j := by gcongr
          _ ≤ ε * (holderGapBound j * (3 * M + 401 * M')) := by
              nlinarith [mul_nonneg (mul_nonneg hε hGb) hM0]
      · -- both points beyond the unit circle
        have hn' : ¬(‖x‖ ≤ 2 ∧ ‖z‖ ≤ 2) := hn
        have hd1 := norm_sub_norm_le x z
        have hd2 := norm_sub_norm_le z x
        rw [norm_sub_rev z x] at hd2
        have h1x : 1 ≤ ‖x‖ := by
          by_contra hcon
          exact hn' ⟨by linarith, by linarith⟩
        have h1z : 1 ≤ ‖z‖ := by
          by_contra hcon
          exact hn' ⟨by linarith, by linarith⟩
        have hψx := holderWeight_pos 0 (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hx)
        have hJr := hM' h1x h1z hbig
        have hψd := abs_holderWeight_zero_sub_le
          (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hx) (x := x) (z := z)
          (by linarith)
        have hp3 : ‖x‖ ^ (-3 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1x (by norm_num)
        have hp7 : ‖x‖ ^ (-(7 / 6) : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos h1x (by norm_num)
        have hψd' : |holderWeight 0 x - holderWeight 0 z| ≤ 400 * ‖x - z‖ := by
          have : 0 ≤ ‖x‖ ^ (-3 : ℝ) + ‖x‖ ^ (-(7 / 6) : ℝ) := by positivity
          nlinarith
        have hfx := hfar h1x h1z
        have hid : (a x - a z) * holderWeight 0 x = (holderWeight 0 x * a x -
            holderWeight 0 z * a z) + a z * (holderWeight 0 z - holderWeight 0 x) := by ring
        have hdaψ : |a x - a z| * holderWeight 0 x ≤ ε * √‖x - z‖ + ε * (400 * ‖x - z‖) := by
          rw [← abs_of_pos hψx, ← abs_mul, hid]
          refine (abs_add_le _ _).trans (add_le_add hfx ?_)
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul haz hψd' (abs_nonneg _) hε
        have hs1 : √‖x - z‖ ≤ 1 := Real.sqrt_le_one.2 (by linarith)
        have e : ε * √‖x - z‖ + ε * (400 * ‖x - z‖) =
            ε * √‖x - z‖ * (1 + 400 * √‖x - z‖) := by
          linear_combination (-400 * ε) * Real.mul_self_sqrt hr.le
        calc holderGap j (x - z) * (|a x - a z| * |J z|)
            ≤ holderGap j (x - z) * (|a x - a z| * (M' * holderWeight 0 x)) := by gcongr
          _ = M' * (holderGap j (x - z) * (|a x - a z| * holderWeight 0 x)) := by ring
          _ ≤ M' * (holderGap j (x - z) * (ε * √‖x - z‖ + ε * (400 * ‖x - z‖))) := by
              gcongr
          _ = M' * ε * (holderGap j (x - z) * √‖x - z‖) * (1 + 400 * √‖x - z‖) := by
              rw [e]; ring
          _ ≤ M' * ε * holderGapBound j * (1 + 400 * 1) := by gcongr
          _ = ε * (holderGapBound j * (401 * M')) := by ring
          _ ≤ ε * (holderGapBound j * (3 * M + 401 * M')) := by
              nlinarith [mul_nonneg (mul_nonneg hε hGb) hM0]
  -- the sum
  have hsplit : a x * J x - a z * J z = a x * (J x - J z) + (a x - a z) * J z := by ring
  rw [hsplit]
  have h1 : (holderScale j : ℝ) * holderGap j (x - z) * |a x * (J x - J z)| ≤ ε * E := by
    rw [abs_mul]
    calc (holderScale j : ℝ) * holderGap j (x - z) * (|a x| * |J x - J z|)
        = |a x| * ((holderScale j : ℝ) * (|J x - J z| * holderGap j (x - z))) := by ring
      _ ≤ ε * E := mul_le_mul hax hJ (by positivity) hε
  have h2 : (holderScale j : ℝ) * holderGap j (x - z) * |(a x - a z) * J z| ≤
      ε * (holderGapBound j * (3 * M + 401 * M')) := by
    rw [abs_mul]
    calc (holderScale j : ℝ) * holderGap j (x - z) * (|a x - a z| * |J z|)
        = (holderScale j : ℝ) * (holderGap j (x - z) * (|a x - a z| * |J z|)) := by ring
      _ ≤ 1 * (ε * (holderGapBound j * (3 * M + 401 * M'))) :=
          mul_le_mul hμ hsec (by positivity) zero_le_one
      _ = _ := one_mul _
  calc (holderScale j : ℝ) * holderGap j (x - z) * |a x * (J x - J z) + (a x - a z) * J z|
      ≤ (holderScale j : ℝ) * holderGap j (x - z) * (|a x * (J x - J z)| +
          |(a x - a z) * J z|) := by gcongr; exact abs_add_le _ _
    _ = (holderScale j : ℝ) * holderGap j (x - z) * |a x * (J x - J z)| +
          (holderScale j : ℝ) * holderGap j (x - z) * |(a x - a z) * J z| := by ring
    _ ≤ _ := add_le_add h1 h2


/-- The bound `10⁴ E_* Σ μ_{g,i}⁻¹` of `|W₁ₖ ψₖ|(z)/ψ₁(x)` on close pairs beyond the unit
circle. -/
def remainderRatioBound : ℝ :=
  10000 * energyThreshold * ∑ i, (growScale i : ℝ)⁻¹

/-- The bound `10⁴ E_* Σ μ_{g,i}⁻¹` is nonnegative. -/
theorem remainderRatioBound_nonneg : 0 ≤ remainderRatioBound := by
  have h : ∀ i : Fin 3, 0 ≤ (growScale i : ℝ)⁻¹ := fun i ↦ (inv_pos.2 (growScale_pos i)).le
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  exact mul_nonneg (mul_nonneg (by norm_num) hE0) (Finset.sum_nonneg fun i _ ↦ h i)

/-- **The components `η₁`, `ξ₁` against `ψ₁` on close pairs**: at a time with `E_{4,m} ≤ E_*`,
for `k ≠ 0`, if `|x|, |z| ≥ 1` and `|x - z| < 1/2` then
`|W₁ₖ ψₖ|(z) ≤ 10⁴ E_* Σ μ_{g,i}⁻¹ ψ₁(x)`: `ψₖ(z) ≤ 2 |z|^{1/6}`, the growing weights of `E_{4,m}`
are at least `0.002 |z|^{α_{g,n}}`, `α_{g,n} - 1/6 > 1/6`, and `ψ₁(x) ≥ 0.1 |z|^{-1/6}` since
`|x| ≤ 2 |z|`. It supplies the hypothesis `|J(z)| ≤ M' ψ₁(x)` of the product estimate for
`J = W₁ₖ ψₖ`. -/
theorem SplitHistory.abs_remainder_mul_holderWeight_le_mul_holderWeight_zero {t : ℝ}
    (hEt : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold) {x z : ℝ^2}
    (hz : z ∈ quadrant) (h1x : 1 ≤ ‖x‖) (h1z : 1 ≤ ‖z‖) (hxz : ‖x - z‖ < 1 / 2) {k : Fin 3}
    (hk : k ≠ 0) :
    |(S.remainder t).component k z * holderWeight k z| ≤
      remainderRatioBound * holderWeight 0 x := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hr : 0 < ‖z‖ := zero_lt_one.trans_le h1z
  have hpos : ∀ a : ℝ, 0 ≤ ‖z‖ ^ a := fun a ↦ Real.rpow_nonneg hr.le a
  have mono : ∀ a b : ℝ, a ≤ b → ‖z‖ ^ a ≤ ‖z‖ ^ b := fun a b hab ↦
    Real.rpow_le_rpow_of_exponent_le h1z hab
  have hα : (1 / 6 : ℝ) ≤ (growExponent : ℝ) := by norm_num [growExponent]
  -- `ψₖ(z) ≤ 2 |z|^{1/6}`
  have hψk : holderWeight k z ≤ 2 * ‖z‖ ^ (1 / 6 : ℝ) := by
    have e : holderWeight k z = 46 / 100 * ‖z‖ ^ (-(5 / 2) : ℝ) + 49 / 200 * ‖z‖ ^ (-1 : ℝ) +
        3 / 10 * ‖z‖ ^ (-(1 / 2) : ℝ) + 14 / 125 * ‖z‖ ^ (1 / 6 : ℝ) := by
      rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) k with rfl | rfl | rfl
      · exact absurd rfl hk
      · simp [holderWeight, Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]
        norm_num
      · simp [holderWeight, Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]
        norm_num
    rw [e]
    have := mono (-(5 / 2)) (1 / 6) (by norm_num)
    have := mono (-1) (1 / 6) (by norm_num)
    have := mono (-(1 / 2)) (1 / 6) (by norm_num)
    nlinarith [hpos (-(5 / 2)), hpos (-1), hpos (-(1 / 2)), hpos (1 / 6)]
  -- `|W₁ₖ(z)| |z|^{α_{g,n}} ≤ 500 E_* Σ μ_{g,i}⁻¹`
  have hsum : ∀ i : Fin 3, (growScale i : ℝ)⁻¹ ≤ ∑ i, (growScale i : ℝ)⁻¹ := fun i ↦
    Finset.single_le_sum (f := fun i ↦ (growScale i : ℝ)⁻¹)
      (fun i _ ↦ (inv_pos.2 (growScale_pos i)).le) (Finset.mem_univ i)
  have hW : |(S.remainder t).component k z| * ‖z‖ ^ (growExponent : ℝ) ≤
      500 * energyThreshold * ∑ i, (growScale i : ℝ)⁻¹ := by
    have hgk : ∀ i : Fin 3, i ≠ 0 → (2 / 1000 : ℝ) * ‖z‖ ^ (growExponent : ℝ) ≤
        growWeight i z := fun i hi ↦ by
      have hd := (decayWeight_pos i hz).le
      rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl
      · exact absurd rfl hi
      · simp only [growWeight, Fin.sum_univ_two, growCoeff, growWeightExponent, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        nlinarith [hpos (1 / 4)]
      · simp only [growWeight, Fin.sum_univ_two, growCoeff, growWeightExponent, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        push_cast
        nlinarith [hpos (1 / 4), hpos (growExponent : ℝ)]
    have hμk := growScale_pos k
    by_cases hkν : k = 2 → ‖z‖ < ν / 2
    · have hg := (abs_mul_weight_le_of_modifiedEnergy₄ hE0 hEt hz k hkν).2
      have h2 := mul_le_mul_of_nonneg_left (hgk k hk) (abs_nonneg ((S.remainder t).component k z))
      have h3 : |(S.remainder t).component k z| * growWeight k z ≤
          energyThreshold * (growScale k : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hμk]; linarith
      have h4 := mul_le_mul_of_nonneg_left (hsum k) (by positivity : (0 : ℝ) ≤ energyThreshold)
      nlinarith
    · push Not at hkν
      obtain ⟨rfl, hzν⟩ := hkν
      have hξ := SplitHistory.abs_remainder_xi_mul_farWeight_le hEt 1 (x := z) ⟨hz, hzν⟩
      have hfw : farWeight 1 z =
          2 / 1000 * (154 / 1000) / (7 / 100) * ‖z‖ ^ (growExponent : ℝ) := by
        simp [farWeight, growCoeff]
      rw [hfw] at hξ
      change |(S.remainder t).xi z| * ‖z‖ ^ (growExponent : ℝ) ≤ _
      have h4 := mul_le_mul_of_nonneg_left (hsum 2) (by positivity : (0 : ℝ) ≤ energyThreshold)
      have h5 : energyThreshold / growScale 2 = energyThreshold * (growScale 2 : ℝ)⁻¹ :=
        div_eq_mul_inv _ _
      nlinarith [abs_nonneg ((S.remainder t).xi z), hpos (growExponent : ℝ)]
  -- `|z|^{1/6} ≤ |z|^{α_{g,n}} |z|^{-1/6}`
  have hsplit : ‖z‖ ^ (1 / 6 : ℝ) ≤ ‖z‖ ^ (growExponent : ℝ) * ‖z‖ ^ (-(1 / 6) : ℝ) := by
    rw [← Real.rpow_add hr]
    exact mono _ _ (by norm_num [growExponent])
  -- `ψ₁(x) ≥ 0.1 |z|^{-1/6}`
  have hxz' : ‖x‖ ≤ 2 * ‖z‖ := by
    have := norm_sub_norm_le x z
    linarith
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans_le h1x
  have hψx : 1 / 10 * ‖z‖ ^ (-(1 / 6) : ℝ) ≤ holderWeight 0 x := by
    rw [holderWeight_zero_eq]
    have h1 : (2 * ‖z‖) ^ (-(1 / 6) : ℝ) ≤ ‖x‖ ^ (-(1 / 6) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hx0 hxz' (by norm_num)
    rw [Real.mul_rpow (by norm_num) hr.le] at h1
    have h2 : (1 / 2 : ℝ) ≤ 2 ^ (-(1 / 6) : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (-1 : ℝ) ≤ -(1 / 6))
      rwa [Real.rpow_neg_one, ← one_div] at this
    have := Real.rpow_nonneg hx0.le (-2 : ℝ)
    have := Real.rpow_nonneg hx0.le (-1 : ℝ)
    nlinarith [hpos (-(1 / 6))]
  -- the bound
  rw [abs_mul, abs_of_nonneg (holderWeight_pos k (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant
    hz)).le]
  have hA := abs_nonneg ((S.remainder t).component k z)
  calc |(S.remainder t).component k z| * holderWeight k z
      ≤ |(S.remainder t).component k z| * (2 * ‖z‖ ^ (1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left hψk hA
    _ ≤ |(S.remainder t).component k z| *
          (2 * (‖z‖ ^ (growExponent : ℝ) * ‖z‖ ^ (-(1 / 6) : ℝ))) := by gcongr
    _ = 2 * (|(S.remainder t).component k z| * ‖z‖ ^ (growExponent : ℝ)) *
          ‖z‖ ^ (-(1 / 6) : ℝ) := by ring
    _ ≤ 2 * (500 * energyThreshold * ∑ i, (growScale i : ℝ)⁻¹) * ‖z‖ ^ (-(1 / 6) : ℝ) := by
        gcongr
    _ = remainderRatioBound * (1 / 10 * ‖z‖ ^ (-(1 / 6) : ℝ)) := by
        simp only [remainderRatioBound]; ring
    _ ≤ remainderRatioBound * holderWeight 0 x :=
        mul_le_mul_of_nonneg_left hψx remainderRatioBound_nonneg


/-! ### The field `tendency` -/

/-- The Hölder difference of the seven pieces of the comparison forcing, with the rate and the
stretching differences grouped. -/
private theorem abs_sub_pieces_le {a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₁ b₂ b₃ b₄ b₅ b₆ b₇ w w' : ℝ} :
    |(a₁ + a₂ + a₃ + a₄ + a₅ + a₆ - a₇) * w - (b₁ + b₂ + b₃ + b₄ + b₅ + b₆ - b₇) * w'| ≤
      |a₁ * w - b₁ * w'| + |a₂ * w - b₂ * w'| + |a₄ * w - b₄ * w'| + |a₆ * w - b₆ * w'| +
        |a₇ * w - b₇ * w'| + |(a₃ + a₅) * w - (b₃ + b₅) * w'| := by
  have e : (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ - a₇) * w - (b₁ + b₂ + b₃ + b₄ + b₅ + b₆ - b₇) * w' =
      (a₁ * w - b₁ * w') + (a₂ * w - b₂ * w') + (a₄ * w - b₄ * w') + (a₆ * w - b₆ * w') -
        (a₇ * w - b₇ * w') + ((a₃ + a₅) * w - (b₃ + b₅) * w') := by ring
  rw [e]
  have e1 := abs_add_le ((a₁ * w - b₁ * w') + (a₂ * w - b₂ * w') + (a₄ * w - b₄ * w') +
    (a₆ * w - b₆ * w') - (a₇ * w - b₇ * w')) ((a₃ + a₅) * w - (b₃ + b₅) * w')
  have e2 := abs_sub ((a₁ * w - b₁ * w') + (a₂ * w - b₂ * w') + (a₄ * w - b₄ * w') +
    (a₆ * w - b₆ * w')) (a₇ * w - b₇ * w')
  have e3 := abs_add_le ((a₁ * w - b₁ * w') + (a₂ * w - b₂ * w') + (a₄ * w - b₄ * w'))
    (a₆ * w - b₆ * w')
  have e4 := abs_add_le ((a₁ * w - b₁ * w') + (a₂ * w - b₂ * w')) (a₄ * w - b₄ * w')
  have e5 := abs_add_le (a₁ * w - b₁ * w') (a₂ * w - b₂ * w')
  linarith

/-- The weighted Hölder difference of the seven pieces from the bounds of the pieces, with
`0 ≤ μ ≤ 1` and `g ≥ 0`. -/
private theorem holderScale_mul_abs_sub_pieces_le
    {a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₁ b₂ b₃ b₄ b₅ b₆ b₇ w w' g μ e₁ e₂ e₃ e₄ e₅ e₆ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1) (hg : 0 ≤ g) (h₁ : |a₁ * w - b₁ * w'| * g ≤ e₁)
    (h₂ : |a₂ * w - b₂ * w'| * g ≤ e₂) (h₄ : |a₄ * w - b₄ * w'| * g ≤ e₃)
    (h₆ : |a₆ * w - b₆ * w'| * g ≤ e₄) (h₇ : |a₇ * w - b₇ * w'| * g ≤ e₅)
    (h₃₅ : μ * g * |(a₃ + a₅) * w - (b₃ + b₅) * w'| ≤ e₆) :
    μ * g * |(a₁ + a₂ + a₃ + a₄ + a₅ + a₆ - a₇) * w - (b₁ + b₂ + b₃ + b₄ + b₅ + b₆ - b₇) * w'| ≤
      e₁ + e₂ + e₃ + e₄ + e₅ + e₆ := by
  have hX := abs_sub_pieces_le (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₅ := a₅) (a₆ := a₆)
    (a₇ := a₇) (b₁ := b₁) (b₂ := b₂) (b₃ := b₃) (b₄ := b₄) (b₅ := b₅) (b₆ := b₆) (b₇ := b₇)
    (w := w) (w' := w')
  have hμg : 0 ≤ μ * g := mul_nonneg hμ0 hg
  have hle : ∀ {c : ℝ}, 0 ≤ c → μ * g * c ≤ c * g := fun {c} hc ↦ by
    nlinarith [mul_nonneg hc hg]
  have k₁ := hle (abs_nonneg (a₁ * w - b₁ * w'))
  have k₂ := hle (abs_nonneg (a₂ * w - b₂ * w'))
  have k₄ := hle (abs_nonneg (a₄ * w - b₄ * w'))
  have k₆ := hle (abs_nonneg (a₆ * w - b₆ * w'))
  have k₇ := hle (abs_nonneg (a₇ * w - b₇ * w'))
  calc _ ≤ μ * g * (|a₁ * w - b₁ * w'| + |a₂ * w - b₂ * w'| + |a₄ * w - b₄ * w'| +
          |a₆ * w - b₆ * w'| + |a₇ * w - b₇ * w'| + |(a₃ + a₅) * w - (b₃ + b₅) * w'|) :=
        mul_le_mul_of_nonneg_left hX hμg
    _ ≤ _ := by nlinarith

/-- The linear modes in Hölder form: with `|cᵢ| ≤ ε` and the Hölder bounds `M` of the ranges at
the pair, `|δ((Σᵢ cᵢ F̄ᵢ)ⱼ ψⱼ)| gⱼ ≤ n ε M`. -/
private theorem abs_sum_smul_modeRange_sub_le {P : FrozenProfile} {A : VelocityApproximation}
    {c : Fin A.rank → ℝ} {j : Fin 3} {x z : ℝ^2} {ε M : ℝ} (hε : 0 ≤ ε) (hc : ∀ i, |c i| ≤ ε)
    (hF : ∀ i, |(P.modeRange A i).component j x * holderWeight j x -
      (P.modeRange A i).component j z * holderWeight j z| * holderGap j (x - z) ≤ M) :
    |(∑ i, c i • P.modeRange A i).component j x * holderWeight j x -
        (∑ i, c i • P.modeRange A i).component j z * holderWeight j z| * holderGap j (x - z) ≤
      A.rank * ε * M := by
  have hg0 := holderGap_nonneg j (x - z)
  have e : (∑ i, c i • P.modeRange A i).component j x * holderWeight j x -
      (∑ i, c i • P.modeRange A i).component j z * holderWeight j z =
      ∑ i, c i * ((P.modeRange A i).component j x * holderWeight j x -
        (P.modeRange A i).component j z * holderWeight j z) := by
    simp only [PerturbationState.sum_component, Finset.sum_apply,
      PerturbationState.smul_component, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [e]
  calc |∑ i, c i * ((P.modeRange A i).component j x * holderWeight j x -
          (P.modeRange A i).component j z * holderWeight j z)| * holderGap j (x - z)
      ≤ (∑ i, |c i * ((P.modeRange A i).component j x * holderWeight j x -
          (P.modeRange A i).component j z * holderWeight j z)|) * holderGap j (x - z) :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hg0
    _ = ∑ i, |c i| * (|(P.modeRange A i).component j x * holderWeight j x -
          (P.modeRange A i).component j z * holderWeight j z| * holderGap j (x - z)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul]; ring
    _ ≤ ∑ _i : Fin A.rank, ε * M := Finset.sum_le_sum fun i _ ↦
        mul_le_mul (hc i) (hF i) (mul_nonneg (abs_nonneg _) hg0) hε
    _ = A.rank * ε * M := by simp [Finset.sum_const]; ring

/-- The first derivatives of two velocity fields minus each other, as a function. -/
private def derivDifference (u w : ℝ^2 → ℝ^2) (k l : Fin 2) (y : ℝ^2) : ℝ :=
  (∂[k] fun y ↦ u y l) y - (∂[k] fun y ↦ w y l) y

/-- **The product estimate for a derivative difference**: on an active pair, with the closeness of
`u` and `w` at both points and in the Hölder forms, the product estimate holds for
`a = ∂ₖuₗ - ∂ₖwₗ`. -/
private theorem holderScale_mul_holderGap_mul_abs_derivDifference_mul_sub_le {j : Fin 3}
    {u w : ℝ^2 → ℝ^2} {J : ℝ^2 → ℝ} {x z : ℝ^2} (hx : x ∈ quadrant) (hxz : x ≠ z) {ε E : ℝ}
    (hcx : IsVelocityClose u w ε x) (hcz : IsVelocityClose u w ε z)
    (hH : IsVelocityHolderClose u w ε x z) (k l : Fin 2)
    (hJ : (holderScale j : ℝ) * (|J x - J z| * holderGap j (x - z)) ≤ E)
    (hM : |J z| ≤ remainderHolderBound)
    (hM' : 1 ≤ ‖x‖ → 1 ≤ ‖z‖ → ‖x - z‖ < 1 / 2 → |J z| ≤ remainderRatioBound * holderWeight 0 x) :
    (holderScale j : ℝ) * holderGap j (x - z) *
        |derivDifference u w k l x * J x - derivDifference u w k l z * J z| ≤
      ε * E + ε * (holderGapBound j * (3 * remainderHolderBound + 401 * remainderRatioBound)) :=
  holderScale_mul_holderGap_mul_abs_mul_sub_le hx hxz remainderRatioBound_nonneg
    (hcx.partialDeriv k l) (hcz.partialDeriv k l) (fun h2x h2z ↦ hH.near h2x h2z k l)
    (fun h1x h1z ↦ hH.far h1x h1z k l) hJ hM hM'


/-- Four terms: `|a - b - c - d| ≤ |a| + |b| + |c| + |d|`. -/
private theorem abs_sub_sub_sub_le (a b c d : ℝ) : |a - b - c - d| ≤ |a| + |b| + |c| + |d| := by
  have e1 := abs_sub (a - b - c) d
  have e2 := abs_sub (a - b) c
  have e3 := abs_sub a b
  linarith

/-- **The rate and stretching differences on `W₁` in Hölder form**: on a pair of the quadrant at
which the 3D velocities of the truncated profile and of the perturbation are `ε`-close to `ū` and
`∇^⊥ψ` (at both points and in the Hölder forms) and the rates within `ε`, with the controls of
`W₁` by `E_{4,m}`, `μ_{h,j} gⱼ |δ((rate + stretch)ⱼ ψⱼ)| ≤ ε (10 E_* + 3 Gⱼ Q)`. The coefficients
are constants for `ω`, and for `η`, `ξ` the derivative differences of the velocities (with
`v̄_y = -ū_x`, `ψ₂ = ψ₃`, `g₂ = g₃` and `μ_{h,3} = 2 μ_{h,2}` for the cross terms). -/
private theorem holderScale_mul_holderGap_mul_abs_rateStretch_sub_le {S : SplitHistory}
    {P : FrozenProfile} {χ : ℝ → ℝ} {ν : ℝ} (hP : P.Spec) {t : ℝ} {ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x ≠ z) {ε : ℝ}
    (hPVx : IsVelocityClose (rescaledVelocity (S.scale t) (S.profileStream t)) P.velocity ε x)
    (hPVz : IsVelocityClose (rescaledVelocity (S.scale t) (S.profileStream t)) P.velocity ε z)
    (hUVx : IsVelocityClose (rescaledVelocity (S.scale t) (S.stream t)) (planarStreamVelocity ψ)
      ε x)
    (hUVz : IsVelocityClose (rescaledVelocity (S.scale t) (S.stream t)) (planarStreamVelocity ψ)
      ε z)
    (hPH : IsVelocityHolderClose (rescaledVelocity (S.scale t) (S.profileStream t)) P.velocity
      ε x z)
    (hUH : IsVelocityHolderClose (rescaledVelocity (S.scale t) (S.stream t))
      (planarStreamVelocity ψ) ε x z)
    (hc₁ : |profileVorticityRate P (S.scale t) (S.profileStream t) - P.vorticityRate| ≤ ε)
    (hc₂ : |rescaledStrain (S.scale t) (S.stream t) - streamStrain ψ| ≤ ε)
    (hJs : ∀ k, (holderScale k : ℝ) * (|(S.remainder t).component k x * holderWeight k x -
      (S.remainder t).component k z * holderWeight k z| * holderGap k (x - z)) ≤
        energyThreshold)
    (hMk : ∀ k, |(S.remainder t).component k z * holderWeight k z| ≤ remainderHolderBound)
    (hM'k : ∀ k, k ≠ 0 → 1 ≤ ‖x‖ → 1 ≤ ‖z‖ → ‖x - z‖ < 1 / 2 →
      |(S.remainder t).component k z * holderWeight k z| ≤
        remainderRatioBound * holderWeight 0 x) :
    (holderScale j : ℝ) * holderGap j (x - z) *
        |((rateDifference P (S.scale t) (S.profileStream t) (S.remainder t)).component j x +
            (rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
              stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).component j x) *
            holderWeight j x -
          ((rateDifference P (S.scale t) (S.profileStream t) (S.remainder t)).component j z +
            (rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
              stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).component j z) *
            holderWeight j z| ≤
      ε * (10 * energyThreshold + 3 * holderGapBound j *
        (3 * remainderHolderBound + 401 * remainderRatioBound)) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hc₁
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hGb : 0 ≤ holderGapBound j := holderGap_nonneg j _
  have hQ : 0 ≤ 3 * remainderHolderBound + 401 * remainderRatioBound := by
    have := remainderHolderBound_nonneg; have := remainderRatioBound_nonneg; positivity
  have hg0 := holderGap_nonneg j (x - z)
  have hμ0 : (0 : ℝ) ≤ holderScale j := by fin_cases j <;> norm_num [holderScale]
  set u := rescaledVelocity (S.scale t) (S.profileStream t) with hudef
  set v := rescaledVelocity (S.scale t) (S.stream t) with hvdef
  set c₁ := profileVorticityRate P (S.scale t) (S.profileStream t) - P.vorticityRate with hc₁def
  set c₂ := rescaledStrain (S.scale t) (S.stream t) - streamStrain ψ with hc₂def
  set Q := 3 * remainderHolderBound + 401 * remainderRatioBound with hQdef
  have hψ12 : holderWeight 1 = holderWeight 2 := holderWeight_one_eq_two
  have hg12 : holderGap 1 = holderGap 2 := holderGap_one_eq_two
  have hvd := fun y (hy : y ∈ quadrant) ↦ hP.velocityDeriv_eq_partialDeriv hy.2 0 0
  have hsv := fun y (hy : y ∈ quadrant) ↦ streamVelocity_eq_partialDeriv hψ.contDiffOn hy.2
  fin_cases j
  · -- the vorticity: constant coefficients
    have er : ∀ y, (rateDifference P (S.scale t) (S.profileStream t) (S.remainder t)).omega y +
        (rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
          stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).omega y =
        (c₁ + c₂) * (S.remainder t).omega y := fun y ↦ by
      simp only [rateDifference, rescaledStretch, stretchTerm, PerturbationState.sub_omega,
        Pi.sub_apply, hc₁def, hc₂def]
      ring
    change (holderScale 0 : ℝ) * holderGap 0 (x - z) * |((rateDifference P (S.scale t)
      (S.profileStream t) (S.remainder t)).omega x + (rescaledStretch (S.scale t) (S.stream t)
        (S.remainder t) - stretchTerm (streamVelocity ψ) (streamStrain ψ)
          (S.remainder t)).omega x) * holderWeight 0 x - ((rateDifference P (S.scale t)
      (S.profileStream t) (S.remainder t)).omega z + (rescaledStretch (S.scale t) (S.stream t)
        (S.remainder t) - stretchTerm (streamVelocity ψ) (streamStrain ψ)
          (S.remainder t)).omega z) * holderWeight 0 z| ≤ _
    rw [er x, er z]
    have h0 := hJs 0
    simp only [PerturbationState.component_zero] at h0
    have hc : |c₁ + c₂| ≤ 2 * ε := (abs_add_le _ _).trans (by linarith)
    calc (holderScale 0 : ℝ) * holderGap 0 (x - z) *
          |(c₁ + c₂) * (S.remainder t).omega x * holderWeight 0 x -
            (c₁ + c₂) * (S.remainder t).omega z * holderWeight 0 z|
        = |c₁ + c₂| * ((holderScale 0 : ℝ) * (|(S.remainder t).omega x * holderWeight 0 x -
            (S.remainder t).omega z * holderWeight 0 z| * holderGap 0 (x - z))) := by
          rw [show (c₁ + c₂) * (S.remainder t).omega x * holderWeight 0 x -
              (c₁ + c₂) * (S.remainder t).omega z * holderWeight 0 z = (c₁ + c₂) *
                ((S.remainder t).omega x * holderWeight 0 x -
                  (S.remainder t).omega z * holderWeight 0 z) by ring, abs_mul]
          ring
      _ ≤ 2 * ε * energyThreshold := mul_le_mul hc h0
          (mul_nonneg (by norm_num [holderScale]) (mul_nonneg (abs_nonneg _)
            (holderGap_nonneg 0 _))) (by positivity)
      _ ≤ _ := by
          have h1 : 0 ≤ ε * (3 * holderGapBound 0 * Q) :=
            mul_nonneg hε (mul_nonneg (mul_nonneg (by norm_num) (holderGap_nonneg 0 _)) hQ)
          have h2 : 0 ≤ ε * energyThreshold := mul_nonneg hε hE0
          change _ ≤ ε * (10 * energyThreshold + 3 * holderGapBound 0 * Q)
          linarith
  · -- `η`: the coefficients `∂ₓ(ū_E - ū)₀`, `∂ₓ(u_E - ∇^⊥ψ)₀` of `η₁` and `∂ₓ(u_E - ∇^⊥ψ)₁` of `ξ₁`
    have er : ∀ y ∈ quadrant,
        (rateDifference P (S.scale t) (S.profileStream t) (S.remainder t)).eta y +
          (rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
            stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).eta y =
          (2 * c₁ + 2 * c₂) * (S.remainder t).eta y -
            derivDifference u P.velocity 0 0 y * (S.remainder t).eta y -
            derivDifference v (planarStreamVelocity ψ) 0 0 y * (S.remainder t).eta y -
            derivDifference v (planarStreamVelocity ψ) 0 1 y * (S.remainder t).xi y := by
      intro y hy
      rw [stretch_sub_eta_eq]
      simp only [rateDifference, derivDifference, hc₁def, hc₂def, (hvd y hy).1, (hsv y hy).1,
        (hsv y hy).2.1, hudef, hvdef]
      ring
    change (holderScale 1 : ℝ) * holderGap 1 (x - z) * |((rateDifference P (S.scale t)
      (S.profileStream t) (S.remainder t)).eta x + (rescaledStretch (S.scale t) (S.stream t)
        (S.remainder t) - stretchTerm (streamVelocity ψ) (streamStrain ψ)
          (S.remainder t)).eta x) * holderWeight 1 x - ((rateDifference P (S.scale t)
      (S.profileStream t) (S.remainder t)).eta z + (rescaledStretch (S.scale t) (S.stream t)
        (S.remainder t) - stretchTerm (streamVelocity ψ) (streamStrain ψ)
          (S.remainder t)).eta z) * holderWeight 1 z| ≤ _
    rw [er x hx, er z hz]
    set J₁ : ℝ^2 → ℝ := fun y ↦ (S.remainder t).eta y * holderWeight 1 y with hJ₁
    set J₂ : ℝ^2 → ℝ := fun y ↦ (S.remainder t).xi y * holderWeight 1 y with hJ₂
    have hsplit : ((2 * c₁ + 2 * c₂) * (S.remainder t).eta x -
            derivDifference u P.velocity 0 0 x * (S.remainder t).eta x -
            derivDifference v (planarStreamVelocity ψ) 0 0 x * (S.remainder t).eta x -
            derivDifference v (planarStreamVelocity ψ) 0 1 x * (S.remainder t).xi x) *
          holderWeight 1 x -
        ((2 * c₁ + 2 * c₂) * (S.remainder t).eta z -
            derivDifference u P.velocity 0 0 z * (S.remainder t).eta z -
            derivDifference v (planarStreamVelocity ψ) 0 0 z * (S.remainder t).eta z -
            derivDifference v (planarStreamVelocity ψ) 0 1 z * (S.remainder t).xi z) *
          holderWeight 1 z =
        (2 * c₁ + 2 * c₂) * (J₁ x - J₁ z) -
          (derivDifference u P.velocity 0 0 x * J₁ x -
            derivDifference u P.velocity 0 0 z * J₁ z) -
          (derivDifference v (planarStreamVelocity ψ) 0 0 x * J₁ x -
            derivDifference v (planarStreamVelocity ψ) 0 0 z * J₁ z) -
          (derivDifference v (planarStreamVelocity ψ) 0 1 x * J₂ x -
            derivDifference v (planarStreamVelocity ψ) 0 1 z * J₂ z) := by
      simp only [hJ₁, hJ₂]; ring
    rw [hsplit]
    have hJ1 : (holderScale 1 : ℝ) * (|J₁ x - J₁ z| * holderGap 1 (x - z)) ≤ energyThreshold :=
      hJs 1
    have hJ2 : (holderScale 1 : ℝ) * (|J₂ x - J₂ z| * holderGap 1 (x - z)) ≤ energyThreshold := by
      have h := hJs 2
      change (holderScale 2 : ℝ) * (|(S.remainder t).xi x * holderWeight 2 x -
        (S.remainder t).xi z * holderWeight 2 z| * holderGap 2 (x - z)) ≤ _ at h
      simp only [hJ₂, hψ12, hg12]
      have hμ : (holderScale 1 : ℝ) ≤ holderScale 2 := by norm_num [holderScale]
      exact (mul_le_mul_of_nonneg_right hμ (mul_nonneg (abs_nonneg _)
        (holderGap_nonneg 2 _))).trans h
    have hM1 : |J₁ z| ≤ remainderHolderBound := hMk 1
    have hM2 : |J₂ z| ≤ remainderHolderBound := by
      have h := hMk 2
      simp only [hJ₂, hψ12]; exact h
    have hM'1 : 1 ≤ ‖x‖ → 1 ≤ ‖z‖ → ‖x - z‖ < 1 / 2 →
        |J₁ z| ≤ remainderRatioBound * holderWeight 0 x := hM'k 1 (by decide)
    have hM'2 : 1 ≤ ‖x‖ → 1 ≤ ‖z‖ → ‖x - z‖ < 1 / 2 →
        |J₂ z| ≤ remainderRatioBound * holderWeight 0 x := by
      intro a b c
      have h := hM'k 2 (by decide) a b c
      simp only [hJ₂, hψ12]; exact h
    have t2 := holderScale_mul_holderGap_mul_abs_derivDifference_mul_sub_le (j := 1) hx hxz
      hPVx hPVz hPH 0 0 hJ1 hM1 hM'1
    have t3 := holderScale_mul_holderGap_mul_abs_derivDifference_mul_sub_le (j := 1) hx hxz
      hUVx hUVz hUH 0 0 hJ1 hM1 hM'1
    have t4 := holderScale_mul_holderGap_mul_abs_derivDifference_mul_sub_le (j := 1) hx hxz
      hUVx hUVz hUH 0 1 hJ2 hM2 hM'2
    have hc : |2 * c₁ + 2 * c₂| ≤ 4 * ε := by
      have := abs_add_le (2 * c₁) (2 * c₂)
      rw [abs_mul, abs_mul, abs_two] at this
      linarith
    have t1 : (holderScale 1 : ℝ) * holderGap 1 (x - z) * |(2 * c₁ + 2 * c₂) * (J₁ x - J₁ z)| ≤
        4 * ε * energyThreshold := by
      rw [abs_mul]
      calc (holderScale 1 : ℝ) * holderGap 1 (x - z) * (|2 * c₁ + 2 * c₂| * |J₁ x - J₁ z|)
          = |2 * c₁ + 2 * c₂| * ((holderScale 1 : ℝ) * (|J₁ x - J₁ z| * holderGap 1 (x - z))) := by
            ring
        _ ≤ 4 * ε * energyThreshold := mul_le_mul hc hJ1 (mul_nonneg (by norm_num [holderScale])
            (mul_nonneg (abs_nonneg _) (holderGap_nonneg 1 _))) (by positivity)
    have hμg : (0 : ℝ) ≤ (holderScale 1 : ℝ) * holderGap 1 (x - z) :=
      mul_nonneg (by norm_num [holderScale]) (holderGap_nonneg 1 _)
    calc _ ≤ (holderScale 1 : ℝ) * holderGap 1 (x - z) *
          (|(2 * c₁ + 2 * c₂) * (J₁ x - J₁ z)| +
            |derivDifference u P.velocity 0 0 x * J₁ x -
              derivDifference u P.velocity 0 0 z * J₁ z| +
            |derivDifference v (planarStreamVelocity ψ) 0 0 x * J₁ x -
              derivDifference v (planarStreamVelocity ψ) 0 0 z * J₁ z| +
            |derivDifference v (planarStreamVelocity ψ) 0 1 x * J₂ x -
              derivDifference v (planarStreamVelocity ψ) 0 1 z * J₂ z|) :=
          mul_le_mul_of_nonneg_left (abs_sub_sub_sub_le _ _ _ _) hμg
      _ ≤ 4 * ε * energyThreshold +
          (ε * energyThreshold + ε * (holderGapBound 1 * Q)) +
          (ε * energyThreshold + ε * (holderGapBound 1 * Q)) +
          (ε * energyThreshold + ε * (holderGapBound 1 * Q)) := by
          rw [mul_add, mul_add, mul_add]; linarith
      _ ≤ _ := by
          have : 0 ≤ ε * energyThreshold := by positivity
          change _ ≤ ε * (10 * energyThreshold + 3 * holderGapBound 1 * Q)
          nlinarith
  · -- `ξ`: the coefficients `∂ᵧ(ū_E - ū)₁`, `∂ᵧ(u_E - ∇^⊥ψ)₁` of `ξ₁` and `∂ᵧ(u_E - ∇^⊥ψ)₀` of `η₁`
    have er : ∀ y ∈ quadrant,
        (rateDifference P (S.scale t) (S.profileStream t) (S.remainder t)).xi y +
          (rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
            stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)).xi y =
          (2 * c₁ + 2 * c₂) * (S.remainder t).xi y -
            derivDifference u P.velocity 1 1 y * (S.remainder t).xi y -
            derivDifference v (planarStreamVelocity ψ) 1 1 y * (S.remainder t).xi y -
            derivDifference v (planarStreamVelocity ψ) 1 0 y * (S.remainder t).eta y := by
      intro y hy
      have e1 := (hvd y hy).2
      have e2 := (hsv y hy).2.2.2
      have e3 := (hsv y hy).2.2.1
      simp only [rateDifference, rescaledStretch, stretchTerm, PerturbationState.sub_xi,
        Pi.sub_apply, derivDifference, hc₁def, hc₂def, hudef, hvdef]
      rw [← e2, e1, ← e3]
      ring
    change (holderScale 2 : ℝ) * holderGap 2 (x - z) * |((rateDifference P (S.scale t)
      (S.profileStream t) (S.remainder t)).xi x + (rescaledStretch (S.scale t) (S.stream t)
        (S.remainder t) - stretchTerm (streamVelocity ψ) (streamStrain ψ)
          (S.remainder t)).xi x) * holderWeight 2 x - ((rateDifference P (S.scale t)
      (S.profileStream t) (S.remainder t)).xi z + (rescaledStretch (S.scale t) (S.stream t)
        (S.remainder t) - stretchTerm (streamVelocity ψ) (streamStrain ψ)
          (S.remainder t)).xi z) * holderWeight 2 z| ≤ _
    rw [er x hx, er z hz]
    set J₁ : ℝ^2 → ℝ := fun y ↦ (S.remainder t).eta y * holderWeight 2 y with hJ₁
    set J₂ : ℝ^2 → ℝ := fun y ↦ (S.remainder t).xi y * holderWeight 2 y with hJ₂
    have hsplit : ((2 * c₁ + 2 * c₂) * (S.remainder t).xi x -
            derivDifference u P.velocity 1 1 x * (S.remainder t).xi x -
            derivDifference v (planarStreamVelocity ψ) 1 1 x * (S.remainder t).xi x -
            derivDifference v (planarStreamVelocity ψ) 1 0 x * (S.remainder t).eta x) *
          holderWeight 2 x -
        ((2 * c₁ + 2 * c₂) * (S.remainder t).xi z -
            derivDifference u P.velocity 1 1 z * (S.remainder t).xi z -
            derivDifference v (planarStreamVelocity ψ) 1 1 z * (S.remainder t).xi z -
            derivDifference v (planarStreamVelocity ψ) 1 0 z * (S.remainder t).eta z) *
          holderWeight 2 z =
        (2 * c₁ + 2 * c₂) * (J₂ x - J₂ z) -
          (derivDifference u P.velocity 1 1 x * J₂ x -
            derivDifference u P.velocity 1 1 z * J₂ z) -
          (derivDifference v (planarStreamVelocity ψ) 1 1 x * J₂ x -
            derivDifference v (planarStreamVelocity ψ) 1 1 z * J₂ z) -
          (derivDifference v (planarStreamVelocity ψ) 1 0 x * J₁ x -
            derivDifference v (planarStreamVelocity ψ) 1 0 z * J₁ z) := by
      simp only [hJ₁, hJ₂]; ring
    rw [hsplit]
    have hJ2 : (holderScale 2 : ℝ) * (|J₂ x - J₂ z| * holderGap 2 (x - z)) ≤ energyThreshold :=
      hJs 2
    have hJ1 : (holderScale 2 : ℝ) * (|J₁ x - J₁ z| * holderGap 2 (x - z)) ≤
        2 * energyThreshold := by
      have h := hJs 1
      change (holderScale 1 : ℝ) * (|(S.remainder t).eta x * holderWeight 1 x -
        (S.remainder t).eta z * holderWeight 1 z| * holderGap 1 (x - z)) ≤ _ at h
      simp only [hJ₁]
      rw [← hψ12, ← hg12]
      have hμ : (holderScale 2 : ℝ) = 2 * holderScale 1 := by norm_num [holderScale]
      rw [hμ, mul_assoc]
      linarith
    have hM2 : |J₂ z| ≤ remainderHolderBound := hMk 2
    have hM1 : |J₁ z| ≤ remainderHolderBound := by
      have h := hMk 1
      simp only [hJ₁, ← hψ12]; exact h
    have hM'2 : 1 ≤ ‖x‖ → 1 ≤ ‖z‖ → ‖x - z‖ < 1 / 2 →
        |J₂ z| ≤ remainderRatioBound * holderWeight 0 x := hM'k 2 (by decide)
    have hM'1 : 1 ≤ ‖x‖ → 1 ≤ ‖z‖ → ‖x - z‖ < 1 / 2 →
        |J₁ z| ≤ remainderRatioBound * holderWeight 0 x := by
      intro a b c
      have h := hM'k 1 (by decide) a b c
      simp only [hJ₁, ← hψ12]; exact h
    have t2 := holderScale_mul_holderGap_mul_abs_derivDifference_mul_sub_le (j := 2) hx hxz
      hPVx hPVz hPH 1 1 hJ2 hM2 hM'2
    have t3 := holderScale_mul_holderGap_mul_abs_derivDifference_mul_sub_le (j := 2) hx hxz
      hUVx hUVz hUH 1 1 hJ2 hM2 hM'2
    have t4 := holderScale_mul_holderGap_mul_abs_derivDifference_mul_sub_le (j := 2) hx hxz
      hUVx hUVz hUH 1 0 hJ1 hM1 hM'1
    have hc : |2 * c₁ + 2 * c₂| ≤ 4 * ε := by
      have := abs_add_le (2 * c₁) (2 * c₂)
      rw [abs_mul, abs_mul, abs_two] at this
      linarith
    have t1 : (holderScale 2 : ℝ) * holderGap 2 (x - z) * |(2 * c₁ + 2 * c₂) * (J₂ x - J₂ z)| ≤
        4 * ε * energyThreshold := by
      rw [abs_mul]
      calc (holderScale 2 : ℝ) * holderGap 2 (x - z) * (|2 * c₁ + 2 * c₂| * |J₂ x - J₂ z|)
          = |2 * c₁ + 2 * c₂| * ((holderScale 2 : ℝ) * (|J₂ x - J₂ z| * holderGap 2 (x - z))) := by
            ring
        _ ≤ 4 * ε * energyThreshold := mul_le_mul hc hJ2 (mul_nonneg (by norm_num [holderScale])
            (mul_nonneg (abs_nonneg _) (holderGap_nonneg 2 _))) (by positivity)
    have hμg : (0 : ℝ) ≤ (holderScale 2 : ℝ) * holderGap 2 (x - z) :=
      mul_nonneg (by norm_num [holderScale]) (holderGap_nonneg 2 _)
    calc _ ≤ (holderScale 2 : ℝ) * holderGap 2 (x - z) *
          (|(2 * c₁ + 2 * c₂) * (J₂ x - J₂ z)| +
            |derivDifference u P.velocity 1 1 x * J₂ x -
              derivDifference u P.velocity 1 1 z * J₂ z| +
            |derivDifference v (planarStreamVelocity ψ) 1 1 x * J₂ x -
              derivDifference v (planarStreamVelocity ψ) 1 1 z * J₂ z| +
            |derivDifference v (planarStreamVelocity ψ) 1 0 x * J₁ x -
              derivDifference v (planarStreamVelocity ψ) 1 0 z * J₁ z|) :=
          mul_le_mul_of_nonneg_left (abs_sub_sub_sub_le _ _ _ _) hμg
      _ ≤ 4 * ε * energyThreshold +
          (ε * energyThreshold + ε * (holderGapBound 2 * Q)) +
          (ε * energyThreshold + ε * (holderGapBound 2 * Q)) +
          (ε * (2 * energyThreshold) + ε * (holderGapBound 2 * Q)) := by
          rw [mul_add, mul_add, mul_add]; linarith
      _ ≤ _ := by
          have : 0 ≤ ε * energyThreshold := by positivity
          change _ ≤ ε * (10 * energyThreshold + 3 * holderGapBound 2 * Q)
          nlinarith


/-- **The field `tendency` of `TwoPointComparisons`** from the comparisons, Part I, Section 6.4.9:
given `InnerComparisons` with the constant `K` and the threshold `ν₁ ≥ 1`, a bound `M_F` of the
Hölder seminorms `[F̄ᵢ,ⱼ ψⱼ]_{gⱼ}` of the ranges of the linear modes, and the Hölder form `hW` of
the finite-rank velocity comparison on the pairs of the active disc (the jet-corrected difference
of the Euler and the planar velocity terms on `Ŵ₂`), under `P.Spec` and the certificate bundle,
on the pairs of the active disc `μ_{h,j} gⱼ |δ(Comp_j ψⱼ)| ≤ K' (δ + ν^{-γ})` with
`K' = K (4 + n max(M_F, 0) + 10 E_* + 3 G Q)`, `G = Σ Gⱼ`, `Q = 3 · 600 E_* Σ μ_{g,i}⁻¹ +
401 · 10⁴ E_* Σ μ_{g,i}⁻¹`. The residual, finite-rank and coupling differences enter through the
Hölder parts of their `Xⱼ` bounds, the linear modes through `|aᵢ(Ω(ω₁)) - aᵢ(ω₁)| M_F`, and the
rate and the stretching differences through the product estimate with the Hölder forms of the
profile and the perturbation velocity comparisons. `exists_twoPointComparisons` uses the result
for the Hölder components of the energy. -/
theorem InnerComparisons.exists_tendencyComparison {ν₂ K ν₁ γ : ℝ}
    (IC : InnerComparisons P D B χ ν₂ K ν₁ γ) (hP : P.Spec) (C : Certificates P D B)
    (hK : 0 ≤ K) (hν₁ : 1 ≤ ν₁) {MF : ℝ}
    (hF : ∀ i j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x ≠ z →
      |(P.modeRange D.approx i).component j x * holderWeight j x -
          (P.modeRange D.approx i).component j z * holderWeight j z| * holderGap j (x - z) ≤ MF)
    (hW : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ,
        IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j,
        ∀ q ∈ (EnergyComponent.holder j).domain,
          ‖q.1‖ ≤ S.activeRadius B t → ‖q.2‖ ≤ S.activeRadius B t →
          |(velocityTermDifference (S.scale t) (S.stream t) ψ
                (S.finiteRankPart P D χ ν t)).component j q.1 * holderWeight j q.1 -
              (velocityTermDifference (S.scale t) (S.stream t) ψ
                (S.finiteRankPart P D χ ν t)).component j q.2 * holderWeight j q.2| *
            holderGap j (q.1 - q.2) ≤ K * (δ + ν ^ (-γ))) :
    ∃ K' ν₁', 0 ≤ K' ∧ 1 ≤ ν₁' ∧ ∀ ν, ν₁' ≤ ν → ∀ δ, δ ≤ ν₁'⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ,
        IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j,
        ∀ q ∈ (EnergyComponent.holder j).domain,
          (‖q.1‖ ≤ 2 * S.support t ∨ ‖q.2‖ ≤ 2 * S.support t) →
          ‖q.1‖ ≤ S.activeRadius B t → ‖q.2‖ ≤ S.activeRadius B t →
          (holderScale j : ℝ) * holderGap j (q.1 - q.2) *
              |(S.comparisonForcing P D χ ν ψ t).component j q.1 * holderWeight j q.1 -
                (S.comparisonForcing P D χ ν ψ t).component j q.2 * holderWeight j q.2| ≤
            K' * (δ + ν ^ (-γ)) := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have hEψ := remainderHolderBound_nonneg
  have hEr := remainderRatioBound_nonneg
  have hn : (0 : ℝ) ≤ D.approx.rank := Nat.cast_nonneg _
  set Q := 3 * remainderHolderBound + 401 * remainderRatioBound with hQdef
  have hQ : 0 ≤ Q := by positivity
  set G : ℝ := ∑ k, holderGapBound k with hGdef
  have hGk : ∀ k, 0 ≤ holderGapBound k := fun k ↦ holderGap_nonneg k _
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun k _ ↦ hGk k
  have hGj : ∀ k, holderGapBound k ≤ G := fun k ↦
    Finset.single_le_sum (f := fun k ↦ holderGapBound k) (fun k _ ↦ hGk k) (Finset.mem_univ k)
  set MF0 := max MF 0 with hMF0
  have hMF0' : 0 ≤ MF0 := le_max_right _ _
  refine ⟨K * (4 + D.approx.rank * MF0 + 10 * energyThreshold + 3 * G * Q),
    max ν₁ (max 3 (4 * B.spaceTime.support + 1)), by positivity,
    hν₁.trans (le_max_left _ _), fun ν hν δ hδ S t ht ψ hψ j q hq _ h1 h2 ↦ ?_⟩
  -- the thresholds and the energy
  have hν1 : ν₁ ≤ ν := (le_max_left _ _).trans hν
  have hν3 : 3 ≤ ν := ((le_max_left _ _).trans (le_max_right _ _)).trans hν
  have hνL : 4 * B.spaceTime.support < ν := by
    have := ((le_max_right 3 (4 * B.spaceTime.support + 1)).trans (le_max_right _ _)).trans hν
    linarith
  have hδ1 : δ ≤ ν₁⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _))
  have hν0 : 0 < ν := by linarith
  have hs := ht.history.toIsSupportedHistory
  have hEt : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t
      ⟨ht.mem.1, le_rfl⟩).trans ht.energy_lt.le
  have hEf : S.energy P χ ν t ≠ ⊤ := (hEt.trans_lt ENNReal.ofReal_lt_top).ne
  have hct : S.IsComparisonTime P D χ ν ν₂ δ t := ⟨ht.history, ht.mem, hEt⟩
  obtain ⟨hx, hz, hxz⟩ := hq
  have hR1 := hs.norm_lt_cutoffRadius_of_le_activeRadius hνL ht.mem h1
  have hR2 := hs.norm_lt_cutoffRadius_of_le_activeRadius hνL ht.mem h2
  have hcp := hs.isComparisonPoint_of_le_activeRadius hP C hν0 hνL ht.mem hEf hψ hx h1
  set σ := δ + ν ^ (-γ) with hσdef
  have hσ : 0 ≤ σ := add_nonneg hs.delta_pos.le (Real.rpow_nonneg hν0.le _)
  set ε := K * σ with hεdef
  have hε : 0 ≤ ε := mul_nonneg hK hσ
  -- the comparisons at the pair
  have hPV := IC.profileVelocity ν hν1 δ hδ1 S t hct
  have hc₂ : |rescaledStrain (S.scale t) (S.stream t) - streamStrain ψ| ≤ ε := by
    rw [hcp.perturbationStrain]; exact IC.strain ν hν1 δ hδ1 S t ht
  have hJs : ∀ k, (holderScale k : ℝ) * (|(S.remainder t).component k q.1 * holderWeight k q.1 -
      (S.remainder t).component k q.2 * holderWeight k q.2| * holderGap k (q.1 - q.2)) ≤
        energyThreshold := fun k ↦ holderScale_mul_abs_sub_le hE0 k
    ((holderScale_mul_weightedHolder_le_modifiedEnergy₄ ν _ _ k).trans hEt) hx hz
  have hMk : ∀ k, |(S.remainder t).component k q.2 * holderWeight k q.2| ≤
      remainderHolderBound := fun k ↦ by
    rw [abs_mul, abs_of_nonneg (holderWeight_pos k
      (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hz)).le]
    exact S.abs_remainder_mul_holderWeight_le hEt (by linarith) hz k
  have hM'k : ∀ k, k ≠ 0 → 1 ≤ ‖q.1‖ → 1 ≤ ‖q.2‖ → ‖q.1 - q.2‖ < 1 / 2 →
      |(S.remainder t).component k q.2 * holderWeight k q.2| ≤
        remainderRatioBound * holderWeight 0 q.1 := fun k hk a b c ↦
    S.abs_remainder_mul_holderWeight_le_mul_holderWeight_zero hEt hz a b c hk
  have pRS := holderScale_mul_holderGap_mul_abs_rateStretch_sub_le hP hψ j hx hz hxz
    (hPV.1 q.1 hx hR1) (hPV.1 q.2 hz hR2)
    (IC.perturbationVelocity ν hν1 δ hδ1 S t ht ψ hψ q.1 hx hR1)
    (IC.perturbationVelocity ν hν1 δ hδ1 S t ht ψ hψ q.2 hz hR2)
    (IC.profileVelocityHolder ν hν1 δ hδ1 S t hct q.1 hx q.2 hz h1 h2)
    (IC.perturbationVelocityHolder ν hν1 δ hδ1 S t ht ψ hψ q.1 hx q.2 hz h1 h2)
    hPV.2 hc₂ hJs hMk hM'k
  -- the other pieces
  have pres := (IC.residual ν hν1 δ hδ1 S t hct j).holder q.1 hx q.2 hz hxz
  have pfr := (IC.finiteRank ν hν1 δ hδ1 S t ht j).holder q.1 hx q.2 hz hxz
  have pcoup := (IC.coupling ν hν1 δ hδ1 S t hct _ hcp.remainderStream j).holder q.1 hx q.2 hz hxz
  have pvtd := hW ν hν1 δ hδ1 S t ht ψ hψ j q ⟨hx, hz, hxz⟩ h1 h2
  have pmodes := abs_sum_smul_modeRange_sub_le (P := P) (j := j) (M := MF0) hε
    (c := fun i ↦ D.approx.functional i
      (mainSource (S.scale t) (S.remainder t).omega (S.remainderStream t)) -
      D.approx.functional i (S.remainder t).omega)
    (fun i ↦ IC.linearModes ν hν1 δ hδ1 S t hct i)
    (fun i ↦ (hF i j q.1 hx q.2 hz hxz).trans (le_max_left MF 0))
  -- the sum
  rw [SplitHistory.comparisonForcing_component (x := q.1) j,
    SplitHistory.comparisonForcing_component (x := q.2) j]
  have hμ : (holderScale j : ℝ) ≤ 1 := by fin_cases j <;> norm_num [holderScale]
  have hμ0 : (0 : ℝ) ≤ holderScale j := by fin_cases j <;> norm_num [holderScale]
  have hg0 := holderGap_nonneg j (q.1 - q.2)
  have hμg : 0 ≤ (holderScale j : ℝ) * holderGap j (q.1 - q.2) := mul_nonneg hμ0 hg0
  refine (holderScale_mul_abs_sub_pieces_le hμ0 hμ hg0 pres pfr pcoup pvtd pmodes pRS).trans ?_
  have h3 : ε * (10 * energyThreshold + 3 * holderGapBound j * Q) ≤
      ε * (10 * energyThreshold + 3 * G * Q) := by
    gcongr; exact hGj j
  rw [hεdef] at h3 ⊢
  nlinarith

end Euler.BoundaryBlowup
