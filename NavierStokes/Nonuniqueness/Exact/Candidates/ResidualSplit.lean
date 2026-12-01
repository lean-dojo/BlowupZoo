/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.ResidualPressure
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.OperatorNodes
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.TraceFormSplit

/-!
# (4.77) from a split of the residuals by table fields

## Motivation

The bound (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is reduced to the trace of
the product of two Gram matrices: of the fields `q_j^U` and of the residuals
`E_j = residualEvenP j` (`even_residual_le_of_residualEvenP`). The operator part of `E_j` lives on
all of `ℝ³` in the compactified variable, and the forcing `Q ψ̄_j` on the ball `B(0, 32)` in Bessel
modes. Which finite data about the two parts, each against a third field `P_j`, give (4.77)?

## The idea

With `Φ_j` the stored field and `p_j` its stored pressure, `E_j = -(A_j + Q ψ̄_j)` for
`A_j = 𝓛^U Φ_j - ∇p_j`. This `A_j` is level 8's operator `fieldOperator` of the November profile
and of the stored field with its pressure array negated (`operatorEven j`). For any square
integrable fields `P_j`,

`A_j + Q ψ̄_j = (A_j - P_j) + (P_j + Q ψ̄_j)`.

The first part is small on all of `ℝ³` when `P_j` is close to `A_j`, and a certificate bounds its
norm by an exact rule in the compactified variables. The second part is `P_j + Q ψ̄_j` on the
ball, where a radial rule encloses its Gram matrix, and `P_j` outside the ball, where `Q` vanishes
and only the norm of `P_j` is needed. The trace form of the sum is bounded by Young's inequality
with a weight `t > 0`, the parts known by norms through the Cauchy-Schwarz inequality, and the
Gram matrix of the `q_j^U` through its entrywise enclosure. What is left is one inequality
between finitely many numbers.

## Main results

* `FiniteRank.DecayingCoefficients.scalePressure`, `cartesianVelocity_scalePressure`,
  `cartesianPressure_scalePressure` (scope: all stored fields of level 8's even layout, all real
  factors): the field with its pressure array multiplied by `c` has the same velocity and `c`
  times the pressure.

The others are about one example, the November data.

* `November.operatorEven`: the stored even field `j` with its pressure array negated.
* `November.residualEvenP_eq_neg_fieldOperator`: at every point,
  `residualEvenP j = -(fieldOperator profile (operatorEven j) + Q ψ̄_j)`.
* `November.even_residual_le_of_split` (conditional): `EvenResidualLe` from square integrable `X_j`,
  `Y_j` with `residualEvenP j = -(X_j + Y_j)` and the Young bound of the two trace forms.
* `November.even_residual_le_of_fields` (conditional): `EvenResidualLe` from any square integrable
  fields `P_j` and: bounds `x_j` of the norms of `A_j - P_j`; an entrywise enclosure `G ± η` of the
  Gram matrix of the fields `P_j + Q ψ̄_j` on the ball; bounds `p_j` of the norms of `P_j` outside
  the ball; an entrywise enclosure `C ± ε` of the Gram matrix of the `q_j^U`; and one inequality
  between these numbers.
* `November.even_residual_le_of_tables` (conditional): the same for the fields of trigonometric
  tables with the parities of the velocity tables.

## Relations

`residualEvenP_eq_neg`, `even_residual_le_of_residualEvenP` (`Candidates/ResidualPressure.lean`);
`DecayingCoefficients.fieldOperator`, `memLp_two_fieldOperator`, `tableField`,
`memLp_two_tableField`, `VelocityParity` are level 8's
(`Profile/FiniteRank/OperatorTrig.lean`, `OperatorEnergy.lean`, `OperatorNodes.lean`); the
trace form lemmas are `PDE.Analysis.sum_sum_integral_inner_mul_integral_inner_add_le`,
`abs_integral_inner_le_mul`, `integral_inner_add_eq_setIntegral_add`, `mul_le_mul_of_abs_le`,
`mul_add_le_of_abs_sub_le`. The hypothesis `hX` of `even_residual_le_of_tables` has the left side of
level 8's `integral_sq_fieldOperator_sub_eq_evSplitForm` (the exact rule), `hG` is what the node
kernel `Forcing.forcingNodeOut` with table rows gives after the radial rule, `hout` is the left
side of `integral_compl_ball_tableField`, and `hC` is `evenQ_gram_enclosure`
(`Forcing/EvenQEnclosure.lean`). Level 8 does the same split for its own data in
`even_residual_gram_of_split`, with norms on both sides. Its `paperEvenField` is
`scalePressure (-1)` of its stored field up to `neg_one_smul`.

## What stays open

The four hypotheses of `even_residual_le_of_tables` are the three certificate families and the built
enclosure of (4.84). The three families are `ExactCert/OperatorRows/`,
`ExactCert/InverseResidualBall/` and `ExactCert/InverseResidualOutside/`, and with them (4.77)
is `November.even_residual_le` (`ExactCert/OperatorRows/EvenResidualBound.lean`).

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Lemma 3 and Remark 8, p. 33; (4.77),
  p. 43; Section 6.4, p. 64.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal RealInnerProductSpace

/-! ### A stored field with its pressure array rescaled -/

namespace NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients

variable {M L : ℕ} (B : DecayingCoefficients M L) (c : ℝ)

/-- The stored field with its pressure array multiplied by `c`. The three velocity arrays and
the scale are kept. With `c = -1` the stored pressure changes its sign. -/
def scalePressure : DecayingCoefficients M L :=
  { B with pressure := c • B.pressure }

/-- Rescaling the pressure array keeps the scale. -/
@[simp] theorem scalePressure_scale : (B.scalePressure c).scale = B.scale := rfl

/-- Rescaling the pressure array multiplies it by the factor. -/
@[simp] theorem scalePressure_pressure : (B.scalePressure c).pressure = c • B.pressure := rfl

/-- Rescaling the pressure array does not change the velocity. -/
theorem cartesianVelocity_scalePressure :
    (B.scalePressure c).cartesianVelocity = B.cartesianVelocity := rfl

/-- The Cartesian pressure of the field with the pressure array multiplied by `c` is `c` times
the Cartesian pressure. -/
theorem cartesianPressure_scalePressure :
    (B.scalePressure c).cartesianPressure = c • B.cartesianPressure := by
  funext x
  simp only [cartesianPressure, pressureCoefficients,
    SpectralProfile.CandidateCoefficients.cartesianPressure, scalePressure_pressure,
    scalePressure_scale, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

end NavierStokes.Nonuniqueness.FiniteRank.DecayingCoefficients

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank PDE.Analysis

/-! ### The operator part of the residual -/

/-- The stored even inverse field `j` with its pressure array negated. Its operator
`fieldOperator profile (operatorEven j)` is `𝓛^U Φ_j - ∇p_j`, the operator part of the residual
`residualEvenP j` up to the sign. -/
def operatorEven (j : Fin 18) : DecayingCoefficients 300 150 :=
  (rawInverseEven j).scalePressure (-1)

/-- The field `operatorEven j` has the scale `22` of the stored field. -/
theorem operatorEven_scale (j : Fin 18) : (operatorEven j).scale = 22 :=
  rawInverseEven_scale j

/-- The scale of `operatorEven j` is positive. -/
theorem operatorEven_scale_pos (j : Fin 18) : 0 < (operatorEven j).scale :=
  rawInverseEven_scale_pos j

/-- **The residual with its stored pressure is minus the operator part minus the forcing**: at
every point,

`residualEvenP j = -(fieldOperator profile (operatorEven j) + Q ψ̄_j)`,

with level 8's operator `fieldOperator A B = 𝓛_A B + ∇π_B` at the November profile and the
stored field with its pressure negated. -/
theorem residualEvenP_eq_neg_fieldOperator (j : Fin 18) (x : ℝ^3) :
    residualEvenP j x =
      -(DecayingCoefficients.fieldOperator profile (operatorEven j) x + Q x (psiEven j x)) := by
  have hp : gradient (operatorEven j).cartesianPressure x = -gradient (pressureEven j) x := by
    rw [operatorEven, DecayingCoefficients.cartesianPressure_scalePressure,
      NavierStokes.gradient_const_smul_field, Pi.smul_apply, neg_one_smul]
    rfl
  have hv : (operatorEven j).cartesianVelocity = (rawInverseEven j).cartesianVelocity := rfl
  rw [residualEvenP_eq_neg, DecayingCoefficients.fieldOperator, hp, hv]
  abel

/-! ### (4.77) from a split -/

/-- **(4.77) from a split of the residuals.** Let `X j`, `Y j` be square integrable with
`residualEvenP j = -(X j + Y j)` at every point. If for some `t > 0`

`(1 + t) ∑ᵢⱼ ⟨qᵢ, qⱼ⟩ ⟨Xᵢ, Xⱼ⟩ + (1 + 1/t) ∑ᵢⱼ ⟨qᵢ, qⱼ⟩ ⟨Yᵢ, Yⱼ⟩ ≤ (4.54·10⁻⁴)²`,

then `Θ_r^U ≤ 4.54·10⁻⁴`. The two sums are the trace forms of the two parts against the Gram
matrix of the fields `q_j^U`. -/
theorem even_residual_le_of_split {X Y : Fin 18 → ℝ^3 → ℝ^3} (hX : ∀ j, MemLp (X j) 2 volume)
    (hY : ∀ j, MemLp (Y j) 2 volume) (hE : ∀ j x, residualEvenP j x = -(X j x + Y j x))
    {t : ℝ} (ht : 0 < t)
    (h : (1 + t) * ∑ i, ∑ j, (∫ y, ⟪qEven i y, qEven j y⟫) * (∫ y, ⟪X i y, X j y⟫) +
        (1 + 1 / t) * ∑ i, ∑ j, (∫ y, ⟪qEven i y, qEven j y⟫) * (∫ y, ⟪Y i y, Y j y⟫) ≤
      (454 / 10 ^ 6) ^ 2) : EvenResidualLe := by
  have e : ∀ i j, ∫ y, ⟪residualEvenP i y, residualEvenP j y⟫ =
      ∫ y, ⟪X i y + Y i y, X j y + Y j y⟫ := fun i j ↦ by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [hE i y, hE j y, inner_neg_neg]
  refine even_residual_le_of_residualEvenP (le_trans ?_ h)
  simp only [e]
  exact sum_sum_integral_inner_mul_integral_inner_add_le memLp_two_qEven hX hY ht

/-- **(4.77) from fields `P_j` and four kinds of numbers.** Let `P j` be square integrable
fields and `t > 0`. Suppose that

* `x j ≥ 0` bounds the norm of `fieldOperator profile (operatorEven j) - P j` over `ℝ³`;
* the Gram matrix of the fields `P j + Q ψ̄_j` on the ball `B(0, 32)` is within `η` of `G`, entry
  by entry;
* `p j ≥ 0` bounds the norm of `P j` outside the ball;
* the Gram matrix of the fields `q_j^U` is within `ε` of `C`, entry by entry;
* `(1 + t) ∑ᵢⱼ (|Cᵢⱼ| + εᵢⱼ) xᵢ xⱼ + (1 + 1/t) ∑ᵢⱼ (Cᵢⱼ Gᵢⱼ + |Cᵢⱼ| ηᵢⱼ + εᵢⱼ (|Gᵢⱼ| + ηᵢⱼ) +
  (|Cᵢⱼ| + εᵢⱼ) pᵢ pⱼ) ≤ (4.54·10⁻⁴)²`.

Then `Θ_r^U ≤ 4.54·10⁻⁴`. The fields `P j` are free: they only have to make the numbers small. -/
theorem even_residual_le_of_fields (P : Fin 18 → ℝ^3 → ℝ^3) (hP : ∀ j, MemLp (P j) 2 volume)
    {C ε G η : Fin 18 → Fin 18 → ℝ} {x p : Fin 18 → ℝ} {t : ℝ} (ht : 0 < t)
    (hx0 : ∀ j, 0 ≤ x j) (hp0 : ∀ j, 0 ≤ p j)
    (hC : ∀ i j, |(∫ y, ⟪qEven i y, qEven j y⟫) - C i j| ≤ ε i j)
    (hX : ∀ j, ∫ y, ‖DecayingCoefficients.fieldOperator profile (operatorEven j) y - P j y‖ ^ 2 ≤
      x j ^ 2)
    (hG : ∀ i j, |(∫ y in Metric.ball (0 : ℝ^3) 32,
      ⟪P i y + Q y (psiEven i y), P j y + Q y (psiEven j y)⟫) - G i j| ≤ η i j)
    (hout : ∀ j, ∫ y in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖P j y‖ ^ 2 ≤ p j ^ 2)
    (hfinal : (1 + t) * ∑ i, ∑ j, (|C i j| + ε i j) * (x i * x j) +
        (1 + 1 / t) * ∑ i, ∑ j, (C i j * G i j + |C i j| * η i j + ε i j * (|G i j| + η i j) +
          (|C i j| + ε i j) * (p i * p j)) ≤ (454 / 10 ^ 6) ^ 2) : EvenResidualLe := by
  have hA : ∀ j, MemLp (DecayingCoefficients.fieldOperator profile (operatorEven j)) 2 volume :=
    fun j ↦ (operatorEven j).memLp_two_fieldOperator profile (operatorEven_scale_pos j)
      profile_scale_pos
  have hXm : ∀ j, MemLp
      (fun y ↦ DecayingCoefficients.fieldOperator profile (operatorEven j) y - P j y) 2 volume :=
    fun j ↦ (hA j).sub (hP j)
  have hYm : ∀ j, MemLp (fun y ↦ P j y + Q y (psiEven j y)) 2 volume :=
    fun j ↦ (hP j).add (memLp_two_Q_psiEven j)
  have hQ0 : ∀ (j : Fin 18) (y : ℝ^3), y ∉ Metric.ball (0 : ℝ^3) 32 →
      Q y (psiEven j y) = 0 := by
    intro j y hy
    have h32 : 32 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
    simp [Q_eq_zero_of_le h32]
  have hcabs : ∀ i j, |∫ y, ⟪qEven i y, qEven j y⟫| ≤ |C i j| + ε i j := fun i j ↦ by
    have h := abs_sub_abs_le_abs_sub (∫ y, ⟪qEven i y, qEven j y⟫) (C i j)
    linarith [hC i j]
  refine even_residual_le_of_split hXm hYm (fun j y ↦ ?_) ht
    (le_trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (add_nonneg zero_le_one ht.le))
      (mul_le_mul_of_nonneg_left ?_ (add_nonneg zero_le_one (one_div_nonneg.mpr ht.le)))) hfinal)
  · simp only [residualEvenP_eq_neg_fieldOperator]
    abel
  · refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_abs_le (hcabs i j)
      (abs_integral_inner_le_mul (hXm i) (hXm j) (hx0 i) (hx0 j) (hX i) (hX j))
  · refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [integral_inner_add_eq_setIntegral_add measurableSet_ball (hP i) (hP j)
      (memLp_two_Q_psiEven i) (memLp_two_Q_psiEven j) (hQ0 i) (hQ0 j)]
    exact mul_add_le_of_abs_sub_le (hC i j) (hG i j)
      (abs_integral_inner_le_mul ((hP i).restrict _) ((hP j).restrict _) (hp0 i) (hp0 j)
        (hout i) (hout j))

/-- **(4.77) from tables.** The statement of `even_residual_le_of_fields` for the fields
`P j = tableField 22 (p j)` of trigonometric tables with the parities of the velocity tables: the
form in which the three certificate families give their numbers. -/
theorem even_residual_le_of_tables {Dβ Dθ : ℕ} (tab : Fin 18 → Fin 3 → TrigPoly2 Dβ Dθ ℝ)
    (htab : ∀ j, VelocityParity (tab j))
    {C ε G η : Fin 18 → Fin 18 → ℝ} {x p : Fin 18 → ℝ} {t : ℝ} (ht : 0 < t)
    (hx0 : ∀ j, 0 ≤ x j) (hp0 : ∀ j, 0 ≤ p j)
    (hC : ∀ i j, |(∫ y, ⟪qEven i y, qEven j y⟫) - C i j| ≤ ε i j)
    (hX : ∀ j, ∫ y, ‖DecayingCoefficients.fieldOperator profile (operatorEven j) y -
      tableField 22 (tab j) y‖ ^ 2 ≤ x j ^ 2)
    (hG : ∀ i j, |(∫ y in Metric.ball (0 : ℝ^3) 32,
      ⟪tableField 22 (tab i) y + Q y (psiEven i y),
        tableField 22 (tab j) y + Q y (psiEven j y)⟫) - G i j| ≤ η i j)
    (hout : ∀ j, ∫ y in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖tableField 22 (tab j) y‖ ^ 2 ≤ p j ^ 2)
    (hfinal : (1 + t) * ∑ i, ∑ j, (|C i j| + ε i j) * (x i * x j) +
        (1 + 1 / t) * ∑ i, ∑ j, (C i j * G i j + |C i j| * η i j + ε i j * (|G i j| + η i j) +
          (|C i j| + ε i j) * (p i * p j)) ≤ (454 / 10 ^ 6) ^ 2) : EvenResidualLe :=
  even_residual_le_of_fields (fun j ↦ tableField 22 (tab j))
    (fun j ↦ memLp_two_tableField (by norm_num) (htab j)) ht hx0 hp0 hC hX hG hout hfinal

end NavierStokes.Nonuniqueness.Exact.November
