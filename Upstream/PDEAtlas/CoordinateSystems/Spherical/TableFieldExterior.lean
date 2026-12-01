/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.CoordinateSystems.Spherical.TableField
public import PDE.CoordinateSystems.Spherical.CompactifiedQuadrant
public import PDE.CoordinateSystems.Spherical.AxisymmetricIntegration
public import PDE.CoordinateSystems.Spherical.AxisymmetricField
public import PDE.CoordinateSystems.Spherical.Axisymmetric
public import PDE.CoordinateSystems.Spherical.FrameIntegration
public import PDE.CoordinateSystems.Spherical.Inverse
public import PDE.CoordinateSystems.Axisymmetric.Isometry
public import PDE.CoordinateSystems.RadialCompactification

/-!
# The integral over the complement of a ball in the compactified radius

## Motivation

A function on `ℝ³` whose values, in the compactified radius `β = arctan (r / s)` and the polar
angle `θ`, are a profile `G β θ` has the integral `4π s³ ∫₀^{π/2} ∫₀^{π/2} G sin θ dθ dβ` over
the whole space. A field that is a sum of a part supported in a ball and a part known through
tables has to be integrated in two pieces, the ball and its complement. What is the integral
over the complement of the ball of radius `s tan β₀`?

## The idea

The same formula, with the integral in `β` over `[β₀, π/2]` only. The function is set to zero
on the axis and in the ball; what is left is still invariant under the rotations about the
axis, so its integral is `2π` times an integral over the half plane `(r, θ)`. For `r` below the
radius of the ball the integral in `θ` is zero, for `r` above it is the folded integral of the
profile. The substitution `r = s tan β` maps `r ≥ s tan β₀` to `β ≥ β₀`. No regularity of the
function is used, and nothing has to be integrable in `β` beforehand, because the integrand in
`r` is an indicator times a continuous function.

For fields known through tables the profile is a sum of products of tables. The integral in
`β` of such a product over any interval is exact on the `2N` points of the period, at every
`θ`, so the double integral is a sum over these points of integrals in `θ`, whatever the
parities of the tables are. If the two tables of each product have the same parities in `θ`,
the sine rule turns each of these integrals into a sum over nodes in `θ`.

## Main results

* `setIntegral_compl_ball_eq_quadrant_of_compactified` (scope: all integrable functions with a
  continuous profile that is even under `θ ↦ π - θ`, all scales `s > 0`, all `β₀ ∈ (0, π/2)`):
  `∫_{|x| ≥ s tan β₀} f = 4π s³ ∫_{β₀}^{π/2} ∫₀^{π/2} G β θ sin θ dθ dβ`.
* `IsTableField.setIntegral_compl_ball_inner_eq_quadrant` (all pairs of fields known through
  tables with one scale and one pair of parity patterns): the pairing of the two fields over
  the complement of the ball is `4π κ³` times the integral over `[β₀, π/2] × [0, π/2]` of the
  sum of the three products of tables against `sin θ`.
* `PDE.Analysis.intervalPeriodWeight`, `integral_trigSum_eq_intervalPeriodRule`,
  `TrigPoly2.integral_eval_β_eq_intervalPeriodRule` (all intervals, all trigonometric
  polynomials of degree below `N`): the rule on the `2N` points of the period for the integral
  over any interval; `intervalPeriodWeight_zero_pi_div_two`: for `[0, π/2]` the weights are
  `quarterPeriodWeight`.
* `TrigPoly2.integral_sum_mul_mul_sin_eq_rule`,
  `TrigPoly2.integral_integral_sum_mul_mul_sin_eq_intervalPeriodRule`,
  `TrigPoly2.integral_integral_sum_mul_mul_sin_eq_sum_integral` (all finite families of pairs
  of tables, all intervals in `β`; `N > Mβ + Nβ` for the rule in `β`). For pairs with
  componentwise equal parities in `θ` about `0` and `π/2`, and `P ≥ (Mθ + Nθ) / 2`, `P > 0`:
  the sine rule in `θ` at one `β`, and the integral of `(∑_c p_c q_c) sin θ` over
  `[x₀, x₁] × [0, π/2]` as a sum over the nodes `(j π/N, m π/(2P))`. With no condition on
  the parities: the same integral as a sum over the nodes `j π/N` in `β` of the integrals in
  `θ`, with no node in `θ`.
* `IsTableField.setIntegral_compl_ball_inner_eq_sum_integral`,
  `IsTableField.integral_inner_eq_sum_integral` (all pairs of fields known through tables with
  one scale `κ > 0` and one pair of parity patterns, `N > Mβ + Nβ`): the pairing over the
  complement of the ball, and over `ℝ³`, is `4π κ³` times a sum over the nodes `j π/N`, with
  the weights of `[β₀, π/2]` and of `[0, π/2]`, of the integrals in `θ` of the sum of the
  products of the tables against `sin θ`. This is the form for a certificate that has the
  rows in `θ` of the tables at the nodes in `β`. An `example` has the pairing over the
  complement with nodes in `θ` too, the nodes `(j π/N, m π/(2P))` of the whole-space rule
  with the weights of the interval `[β₀, π/2]`.

## Relations

The first statement is PDEAtlas's `integral_eq_quadrant_of_compactified`
(`PDE/CoordinateSystems/Spherical/CompactifiedQuadrant.lean`) with the ball taken out, and its
proof follows that one: `integral_volume_of_axisymmetric`, `integral_comp_scaled_tan`,
`intervalIntegral_congr_Ioo`. Two steps of that proof are private lemmas there (the value at a
point from the profile, and the invariance of the function set to zero on the axis); they are
proved again inside the proof here, for the set "off the axis and off the ball". The second
statement uses `IsTableField.sum_eval_mul_eval_pi_sub` and
`IsTableField.weighted_inner_eq_sum_eval` of `TableField.lean`. The rule on the period is
`sum_periodRuleWeight_mul_trigSum` (`PeriodRule.lean`, staged) with the moments of an interval,
and the rule for products over an interval follows the proof of
`TrigPoly2.integral_integral_sum_mul_mul_sin_eq_periodRule`, its case `[0, π/2]`, in that
module, with SymLean's `integral_integral_eq_sum_sum`. The sine rule for a sum of products is
`IsEvenCosineSeries.integral_mul_sin_eq_rule` with PDEAtlas's
`TrigPoly2.isEvenAtθ_mul_of_parity` and `TrigPoly2.isEvenCosineSeries_θ` and SymLean's
`IsEvenCosineSeries.sum`. The rule with the integral in `θ` kept uses the rule for an interval
in both variables, for the table `sinθ · ∑_c p_c q_c` (PDEAtlas's `sinθ`, `eval_sinθ`,
`eval_eq_sum_sectionθ`, `continuous_eval_β`). The rule over `ℝ³` with the integral in `θ` kept
comes from
`IsTableField.integral_inner_eq_periodRule` (`TableField.lean`). BlowupZoo needs the rules for
the Gram matrix of the raw residual columns of the odd family, which is split at the ball of
radius `32`, and for the pairings with the eigenfunction of the table parts of these columns,
of the residuals of the inverse fields and of the raw residual of the eigenpair
(`NavierStokes/Nonuniqueness/Exact/Candidates/OddResidualTable.lean`).

## What stays open

The weights `intervalPeriodWeight N β₀ (π/2)` are not enclosed: they are sums of the moments
`∫_{β₀}^{π/2} cos (k x)`, `∫_{β₀}^{π/2} sin (k x)`, which involve `sin (k β₀)` and `cos (k β₀)`.
They do not vanish at the nodes below `β₀`: in floating point their absolute values off the
interval add up to `1.5·10⁻³` for `N = 4016`, against `0.602` on it, so errors of the
integrals in `θ` at those nodes enter with that factor. `integral_trigSum_eq_quarterPeriodRule`,
`TrigPoly2.integral_eval_β_eq_quarterPeriodRule` and
`TrigPoly2.integral_integral_sum_mul_mul_sin_eq_periodRule` of `PeriodRule.lean` are the case
`[0, π/2]` of three rules here (`intervalPeriodWeight_zero_pi_div_two` and three `example`s);
that module is not edited and keeps its proofs. The integral in `θ` of a product of two
series of Laurent rows against `sin θ` is not evaluated here. The integral over the ball
itself is not stated in the compactified radius.
-/

@[expose] public noncomputable section

/-! ### The rule on the period for an interval -/

namespace PDE.Analysis

open CAS.Analysis
open Finset Real

/-- The weight of the node `j π / N`, `j = 0, …, 2N - 1`, in the rule for `∫_{x₀}^{x₁} f` on the
full period: the interpolatory rule of the moments `∫_{x₀}^{x₁} cos (k x)` and
`∫_{x₀}^{x₁} sin (k x)`. For `[0, π/2]` these are the moments of `quarterPeriodWeight`. -/
noncomputable def intervalPeriodWeight (N : ℕ) (x₀ x₁ : ℝ) (j : ℕ) : ℝ :=
  periodRuleWeight N (fun k ↦ ∫ x in x₀..x₁, Real.cos (k * x))
    (fun k ↦ ∫ x in x₀..x₁, Real.sin (k * x)) j

/-- **The integral over any interval from samples on the full period.** A trigonometric
polynomial `f = ∑_{k ≤ D} (a_k cos (kx) + b_k sin (kx))` of degree `D < N`, of any parity, is
integrated over `[x₀, x₁]` exactly by its values at the `2N` points `j π / N`. -/
theorem integral_trigSum_eq_intervalPeriodRule {D N : ℕ} (hDN : D < N) (a b : ℕ → ℝ)
    (x₀ x₁ : ℝ) :
    ∫ x in x₀..x₁, trigSum (range (D + 1)) a b x =
      ∑ j ∈ range (2 * N),
        intervalPeriodWeight N x₀ x₁ j * trigSum (range (D + 1)) a b (j * π / N) := by
  unfold intervalPeriodWeight
  rw [sum_periodRuleWeight_mul_trigSum hDN _ _ (by simp)]
  simp only [trigSum]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- **The integral in `β` of a table over any interval from samples on the full period**: for
a table of degree `Mβ < N` in `β`, every `θ` and every interval `[x₀, x₁]`. -/
theorem TrigPoly2.integral_eval_β_eq_intervalPeriodRule {Mβ Mθ : ℕ} {R : Type} [Field R]
    [Algebra R ℝ] (p : TrigPoly2 Mβ Mθ R) {N : ℕ} (hN : Mβ < N) (θ x₀ x₁ : ℝ) :
    ∫ β in x₀..x₁, p.eval β θ =
      ∑ j : Fin (2 * N), intervalPeriodWeight N x₀ x₁ j * p.eval (j * π / N) θ := by
  have h : ∀ β, p.eval β θ = trigSum (range (Mβ + 1)) (p.sectionβ θ 0) (p.sectionβ θ 1) β :=
    fun β ↦ p.eval_eq_sum_sectionβ θ β
  simp only [h]
  rw [integral_trigSum_eq_intervalPeriodRule hN,
    Fin.sum_univ_eq_sum_range (fun j ↦ intervalPeriodWeight N x₀ x₁ j *
      trigSum (range (Mβ + 1)) (p.sectionβ θ 0) (p.sectionβ θ 1) (j * π / N))]

/-- For the interval `[0, π/2]` the weights are those of `quarterPeriodWeight`: the moments of
the interval are `quarterCosineMoment` and `quarterSineMoment`. -/
theorem intervalPeriodWeight_zero_pi_div_two (N j : ℕ) :
    intervalPeriodWeight N 0 (π / 2) j = quarterPeriodWeight N j := by
  unfold intervalPeriodWeight quarterPeriodWeight
  simp only [integral_cos_nat_mul_zero_to_pi_div_two, integral_sin_nat_mul_zero_to_pi_div_two]

/-- The quarter-period rule of `PeriodRule.lean` is the rule for the interval `[0, π/2]`. -/
example : type_of% @integral_trigSum_eq_quarterPeriodRule := by
  intro D N hDN a b
  rw [integral_trigSum_eq_intervalPeriodRule hDN]
  simp only [intervalPeriodWeight_zero_pi_div_two]

/-- The quarter-period rule for a table is the rule for the interval `[0, π/2]`. -/
example : type_of% @TrigPoly2.integral_eval_β_eq_quarterPeriodRule := by
  intro Mβ Mθ R _ _ p N hN θ
  rw [p.integral_eval_β_eq_intervalPeriodRule hN]
  simp only [intervalPeriodWeight_zero_pi_div_two]

/-! ### Sums of products of tables: the rule in `β` for an interval -/

section Products

variable {Mβ Mθ Nβ Nθ : ℕ} {R : Type} [Field R] [Algebra R ℝ] {ι : Type*}

/-- **The sine rule in `θ` for a sum of products of tables**, at every `β`. For families `p`,
`q` of tables with componentwise equal parities in `θ` about `0` and about `π/2`, and
`P ≥ (Mθ + Nθ) / 2`, `P > 0`, the integral over `[0, π/2]` of `(∑_c p_c q_c)(β, θ) sin θ` is
the sum over the nodes `m π/(2P)`, `m ≤ P`, of the values of `∑_c p_c q_c` against the weights
`quarterSinWeight P`: by the parities the sum of the products is a combination of the cosines
`cos (2kθ)`, `k ≤ (Mθ + Nθ) / 2`. -/
theorem TrigPoly2.integral_sum_mul_mul_sin_eq_rule (s : Finset ι)
    (p : ι → TrigPoly2 Mβ Mθ R) (q : ι → TrigPoly2 Nβ Nθ R) {P : ℕ} (hP : 0 < P)
    (hMP : (Mθ + Nθ) / 2 ≤ P)
    (hθ0 : ∀ c ∈ s, ∃ e, TrigPoly2.ParityAtθ 0 e (p c) ∧ TrigPoly2.ParityAtθ 0 e (q c))
    (hθπ : ∀ c ∈ s, ∃ e,
      TrigPoly2.ParityAtθ (π / 2) e (p c) ∧ TrigPoly2.ParityAtθ (π / 2) e (q c))
    (β : ℝ) :
    ∫ θ in (0 : ℝ)..(π / 2), (∑ c ∈ s, (p c).eval β θ * (q c).eval β θ) * Real.sin θ =
      ∑ m : Fin (P + 1), quarterSinWeight P m *
        ∑ c ∈ s, (p c).eval β (m * π / (2 * P)) * (q c).eval β (m * π / (2 * P)) := by
  have hser : IsEvenCosineSeries ((Mθ + Nθ) / 2)
      (fun θ ↦ ∑ c ∈ s, (p c).eval β θ * (q c).eval β θ) :=
    (IsEvenCosineSeries.sum s fun c hc ↦ TrigPoly2.isEvenCosineSeries_θ
      (TrigPoly2.isEvenAtθ_mul_of_parity (hθ0 c hc))
      (TrigPoly2.isEvenAtθ_mul_of_parity (hθπ c hc)) β).congr
      fun θ ↦ by simp only [TrigPoly2.eval_mul]
  exact hser.integral_mul_sin_eq_rule hP hMP

/-- **Exact rule for products over an interval in `β`.** For families `p`, `q` of tables with
componentwise equal parities in `θ` about `0` and about `π/2`, and no condition in `β`, the rule
on the `2N` points `j π/N` of the full period in `β` with the weights of the interval
`[x₀, x₁]`, `N > Mβ + Nβ`, and the sine rule in `θ` with `P ≥ (Mθ + Nθ) / 2`, `P > 0`,
integrate `(∑_c p_c q_c) sin θ` over `[x₀, x₁] × [0, π/2]`. For `[0, π/2]` this is
`TrigPoly2.integral_integral_sum_mul_mul_sin_eq_periodRule`. -/
theorem TrigPoly2.integral_integral_sum_mul_mul_sin_eq_intervalPeriodRule (s : Finset ι)
    (p : ι → TrigPoly2 Mβ Mθ R) (q : ι → TrigPoly2 Nβ Nθ R) {N P : ℕ} (hN : Mβ + Nβ < N)
    (hP : 0 < P) (hMP : (Mθ + Nθ) / 2 ≤ P)
    (hθ0 : ∀ c ∈ s, ∃ e, TrigPoly2.ParityAtθ 0 e (p c) ∧ TrigPoly2.ParityAtθ 0 e (q c))
    (hθπ : ∀ c ∈ s, ∃ e,
      TrigPoly2.ParityAtθ (π / 2) e (p c) ∧ TrigPoly2.ParityAtθ (π / 2) e (q c))
    (x₀ x₁ : ℝ) :
    ∫ β in x₀..x₁, ∫ θ in (0 : ℝ)..(π / 2),
        (∑ c ∈ s, (p c).eval β θ * (q c).eval β θ) * Real.sin θ =
      ∑ j : Fin (2 * N), ∑ m : Fin (P + 1),
        intervalPeriodWeight N x₀ x₁ j * quarterSinWeight P m *
          ∑ c ∈ s, (p c).eval (j * π / N) (m * π / (2 * P)) *
            (q c).eval (j * π / N) (m * π / (2 * P)) := by
  obtain ⟨T, hT⟩ : ∃ T : TrigPoly2 (Mβ + Nβ) (Mθ + Nθ) R, T = ∑ c ∈ s, (p c).mul (q c) :=
    ⟨_, rfl⟩
  have hf : ∀ β θ, ∑ c ∈ s, (p c).eval β θ * (q c).eval β θ = T.eval β θ := fun β θ ↦ by
    simp only [hT, TrigPoly2.eval_sum, TrigPoly2.eval_mul]
  have hθ := TrigPoly2.integral_sum_mul_mul_sin_eq_rule s p q hP hMP hθ0 hθπ
  simp only [hf] at hθ ⊢
  exact integral_integral_eq_sum_sum univ univ (fun j : Fin (2 * N) ↦ (j : ℝ) * π / N)
    (fun m : Fin (P + 1) ↦ (m : ℝ) * π / (2 * P)) (fun j ↦ intervalPeriodWeight N x₀ x₁ j)
    (fun m ↦ quarterSinWeight P m) hθ
    (fun m _ ↦ T.integral_eval_β_eq_intervalPeriodRule hN _ _ _)
    (fun m _ ↦ (T.continuous_eval_β _).intervalIntegrable _ _)

/-- The rule for products on `[0, π/2]²` of `PeriodRule.lean` is the rule for the interval
`[0, π/2]`. -/
example : type_of% @TrigPoly2.integral_integral_sum_mul_mul_sin_eq_periodRule := by
  intro _ _ _ _ _ _ _ ι s p q N P hN hP hMP hθ0 hθπ
  rw [TrigPoly2.integral_integral_sum_mul_mul_sin_eq_intervalPeriodRule s p q hN hP hMP hθ0
    hθπ]
  simp only [intervalPeriodWeight_zero_pi_div_two]

/-- **The rule for products over an interval in `β`, the integral in `θ` kept.** For families
`p`, `q` of tables, with no condition on their parities, and `N > Mβ + Nβ`,

`∫_{x₀}^{x₁} ∫₀^{π/2} (∑_c p_c q_c) sin θ dθ dβ = ∑_{j < 2N} V_j I_j`,
`I_j = ∫₀^{π/2} (∑_c p_c q_c)(j π/N, θ) sin θ dθ`,

with `V = intervalPeriodWeight N x₀ x₁`. No node in `θ` is left: a program that knows the rows
in `θ` of the tables at the nodes `j π/N` can integrate the products of the series in closed
form; that closed form is not stated here. The integrand is the table `sin θ · ∑_c p_c q_c`,
a trigonometric polynomial in each variable: the rule on the period for `[0, π/2]` in `θ`
turns both sides into sums over nodes in `θ`, and the rule for `[x₀, x₁]` in `β` at each of
these nodes makes them equal. -/
theorem TrigPoly2.integral_integral_sum_mul_mul_sin_eq_sum_integral (s : Finset ι)
    (p : ι → TrigPoly2 Mβ Mθ R) (q : ι → TrigPoly2 Nβ Nθ R) {N : ℕ} (hN : Mβ + Nβ < N)
    (x₀ x₁ : ℝ) :
    ∫ β in x₀..x₁, ∫ θ in (0 : ℝ)..(π / 2),
        (∑ c ∈ s, (p c).eval β θ * (q c).eval β θ) * Real.sin θ =
      ∑ j : Fin (2 * N), intervalPeriodWeight N x₀ x₁ j *
        ∫ θ in (0 : ℝ)..(π / 2),
          (∑ c ∈ s, (p c).eval (j * π / N) θ * (q c).eval (j * π / N) θ) * Real.sin θ := by
  obtain ⟨S, hS⟩ : ∃ S : TrigPoly2 (0 + (Mβ + Nβ)) (1 + (Mθ + Nθ)) R,
      S = (TrigPoly2.sinθ : TrigPoly2 0 1 R).mul (∑ c ∈ s, (p c).mul (q c)) := ⟨_, rfl⟩
  have hf : ∀ β θ, (∑ c ∈ s, (p c).eval β θ * (q c).eval β θ) * Real.sin θ = S.eval β θ :=
    fun β θ ↦ by
      rw [hS, TrigPoly2.eval_mul, TrigPoly2.eval_sinθ, TrigPoly2.eval_sum, mul_comm]
      simp only [TrigPoly2.eval_mul]
  obtain ⟨P, hP⟩ : ∃ P : ℕ, 1 + (Mθ + Nθ) < P := ⟨_, Nat.lt_succ_self _⟩
  have hθ : ∀ β, ∫ θ in (0 : ℝ)..(π / 2), S.eval β θ =
      ∑ n : Fin (2 * P), intervalPeriodWeight P 0 (π / 2) n * S.eval β (n * π / P) :=
    fun β ↦ by
      have h : ∀ θ, S.eval β θ =
          trigSum (range (1 + (Mθ + Nθ) + 1)) (S.sectionθ β 0) (S.sectionθ β 1) θ :=
        fun θ ↦ S.eval_eq_sum_sectionθ β θ
      simp only [h]
      rw [integral_trigSum_eq_intervalPeriodRule hP,
        Fin.sum_univ_eq_sum_range (fun n ↦ intervalPeriodWeight P 0 (π / 2) n *
          trigSum (range (1 + (Mθ + Nθ) + 1)) (S.sectionθ β 0) (S.sectionθ β 1) (n * π / P))]
  simp only [hf, hθ]
  rw [intervalIntegral.integral_finsetSum fun n _ ↦
    ((S.continuous_eval_β _).intervalIntegrable _ _).const_mul _]
  simp only [intervalIntegral.integral_const_mul,
    S.integral_eval_β_eq_intervalPeriodRule (show 0 + (Mβ + Nβ) < N by omega), mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun n _ ↦ by ring

end Products

end PDE.Analysis

/-! ### The complement of a ball -/

namespace PDE.CoordinateSystems.Spherical

open MeasureTheory Set Real Metric PDE.Analysis PDE.Analysis.TrigPoly2
open scoped RealInnerProductSpace

/-- **The integral over the complement of a ball in the compactified radius.** Let `f` be
integrable on `ℝ³` and `s > 0`, and let the weighted values
`sin² β / cos⁴ β · f (point (s tan β) θ φ)` be, for `β ∈ (0, π/2)` and `θ ∈ (0, π)`, a
continuous profile `G β θ` that is even under `θ ↦ π - θ`. Then for `β₀ ∈ (0, π/2)`

`∫_{|x| ≥ s tan β₀} f = 4π s³ ∫_{β₀}^{π/2} ∫₀^{π/2} G β θ sin θ dθ dβ`.

It is `integral_eq_quadrant_of_compactified` for the function set to zero in the ball: the
integral in `θ` at the radius `r` vanishes for `r < s tan β₀`, and `r = s tan β` maps the rest
to `β ≥ β₀`. -/
theorem setIntegral_compl_ball_eq_quadrant_of_compactified {f : ℝ^3 → ℝ} (hf : Integrable f)
    {s : ℝ} (hs : 0 < s) {G : ℝ → ℝ → ℝ} (hGc : Continuous (Function.uncurry G))
    (hG : ∀ β ∈ Ioo 0 (π / 2), ∀ θ ∈ Ioo 0 π, ∀ φ : ℝ,
      sin β ^ 2 / cos β ^ 4 * f (point (s * tan β) θ φ) = G β θ)
    (hsym : ∀ β θ, G β (π - θ) = G β θ) {β₀ : ℝ} (hβ₀ : β₀ ∈ Ioo 0 (π / 2)) :
    ∫ x in (ball (0 : ℝ^3) (s * tan β₀))ᶜ, f x =
      4 * π * s ^ 3 * ∫ β in β₀..(π / 2), ∫ θ in (0 : ℝ)..(π / 2), G β θ * sin θ := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = s * tan β₀ := ⟨_, rfl⟩
  rw [← hR]
  -- the set off the axis and off the ball
  obtain ⟨A, hA⟩ : ∃ A : Set ℝ^3, A = symmetryAxisᶜ ∩ (ball (0 : ℝ^3) R)ᶜ := ⟨_, rfl⟩
  have hAmeas : MeasurableSet A := by
    rw [hA]
    exact isClosed_symmetryAxis.measurableSet.compl.inter measurableSet_ball.compl
  have hmemA : ∀ x : ℝ^3, x ∈ A ↔ x ∉ symmetryAxis ∧ R ≤ ‖x‖ := fun x ↦ by
    rw [hA, mem_inter_iff, mem_compl_iff, mem_compl_iff, mem_ball_zero_iff, not_lt]
  have hae : A.indicator f =ᵐ[volume] (ball (0 : ℝ^3) R)ᶜ.indicator f := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp volume_symmetryAxis] with x hx
    by_cases hb : x ∈ (ball (0 : ℝ^3) R)ᶜ
    · rw [indicator_of_mem (show x ∈ A by rw [hA]; exact ⟨hx, hb⟩), indicator_of_mem hb]
    · rw [indicator_of_notMem (fun h : x ∈ A ↦ hb (by rw [hA] at h; exact h.2)),
        indicator_of_notMem hb]
  -- the value at a point of positive radius, from the profile
  have hval : ∀ {r θ : ℝ}, 0 < r → θ ∈ Ioo 0 π → ∀ φ : ℝ, f (point r θ φ) =
      cos (arctan (r / s)) ^ 4 / sin (arctan (r / s)) ^ 2 * G (arctan (r / s)) θ := by
    intro r θ hr hθ φ
    have hβ : arctan (r / s) ∈ Ioo 0 (π / 2) :=
      ⟨arctan_pos.mpr (div_pos hr hs), arctan_lt_pi_div_two _⟩
    have hsin : sin (arctan (r / s)) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi hβ.1 (hβ.2.trans (by linarith [pi_pos]))).ne'
    have hcos : cos (arctan (r / s)) ≠ 0 := (cos_arctan_pos _).ne'
    rw [← hG _ hβ θ hθ φ, tan_arctan, mul_div_cancel₀ _ hs.ne']
    field_simp
  -- the function set to zero off `A` is invariant under the rotations about the axis
  have hrot : IsInvariantUnderAxisRotation (A.indicator f) := by
    intro φ x
    have hax : axisRotation φ x ∈ symmetryAxis ↔ x ∈ symmetryAxis := by simp [symmetryAxis]
    have hnorm : ‖axisRotation φ x‖ = ‖x‖ := (axialRotation φ).norm_map x
    have hiff : axisRotation φ x ∈ A ↔ x ∈ A := by rw [hmemA, hmemA, hax, hnorm]
    by_cases hx : x ∈ A
    · have hx1 := ((hmemA x).mp hx).1
      have hx0 := ne_zero_of_notMem_symmetryAxis hx1
      have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hθ := polarAngle_mem_Ioo hx1
      have hpt : axisRotation φ x = point ‖x‖ (polarAngle x) (φ + azimuthalAngle x) := by
        conv_lhs => rw [← point_norm_polarAngle_azimuthalAngle hx0]
        rw [← axisRotation_point ‖x‖ (polarAngle x) (azimuthalAngle x),
          ← axisRotation_point ‖x‖ (polarAngle x) (φ + azimuthalAngle x), axisRotation_add]
      rw [indicator_of_mem (hiff.mpr hx), indicator_of_mem hx, hpt, hval hr hθ,
        ← hval hr hθ (azimuthalAngle x), point_norm_polarAngle_azimuthalAngle hx0]
    · rw [indicator_of_notMem (fun h ↦ hx (hiff.mp h)), indicator_of_notMem hx]
  -- the fold of the polar integral of the profile
  have hfold : ∀ β, ∫ θ in (0 : ℝ)..π, G β θ * sin θ =
      2 * ∫ θ in (0 : ℝ)..(π / 2), G β θ * sin θ := by
    intro β
    have hc : Continuous fun θ ↦ G β θ * sin θ :=
      (hGc.comp (continuous_const.prodMk continuous_id)).mul continuous_sin
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (π / 2))
      (hc.intervalIntegrable (π / 2) π), two_mul]
    congr 1
    calc ∫ θ in (π / 2)..π, G β θ * sin θ = ∫ θ in (π / 2)..π, G β (π - θ) * sin (π - θ) := by
          simp only [hsym, sin_pi_sub]
      _ = _ := by
          rw [intervalIntegral.integral_comp_sub_left (fun θ ↦ G β θ * sin θ), sub_self,
            show π - π / 2 = π / 2 by ring]
  -- the polar integral at the radius `r`: zero below `R`, the folded profile from `R` on
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun r ↦
      2 * (cos (arctan (r / s)) ^ 4 / sin (arctan (r / s)) ^ 2 * r ^ 2) *
        ∫ θ in (0 : ℝ)..(π / 2), G (arctan (r / s)) θ * sin θ := ⟨_, rfl⟩
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      ∫ θ in (0 : ℝ)..π, A.indicator f (point r θ 0) * r ^ 2 * sin θ = (Ici R).indicator Φ r := by
    intro r hr
    by_cases hrR : R ≤ r
    · rw [indicator_of_mem (show r ∈ Ici R from hrR), hΦ]
      calc ∫ θ in (0 : ℝ)..π, A.indicator f (point r θ 0) * r ^ 2 * sin θ
          = ∫ θ in (0 : ℝ)..π, (cos (arctan (r / s)) ^ 4 / sin (arctan (r / s)) ^ 2 * r ^ 2) *
              (G (arctan (r / s)) θ * sin θ) :=
            intervalIntegral_congr_Ioo pi_pos.le fun θ hθ ↦ by
              have hm : point r θ 0 ∈ A :=
                (hmemA _).mpr ⟨point_notMem_symmetryAxis hr hθ 0, by rw [norm_point hr]; exact hrR⟩
              rw [indicator_of_mem hm, hval hr hθ]
              ring
        _ = _ := by rw [intervalIntegral.integral_const_mul, hfold]; ring
    · rw [indicator_of_notMem (show r ∉ Ici R from hrR)]
      have hz : ∀ θ : ℝ, A.indicator f (point r θ 0) * r ^ 2 * sin θ = 0 := fun θ ↦ by
        have hm : point r θ 0 ∉ A := fun h ↦
          hrR (by have h2 := ((hmemA _).mp h).2; rwa [norm_point hr] at h2)
        rw [indicator_of_notMem hm, zero_mul, zero_mul]
      simp only [hz, intervalIntegral.integral_zero]
  -- the profile in `β`: zero below `β₀`
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ → ℝ, Θ = fun β ↦
      2 * s ^ 3 * ∫ θ in (0 : ℝ)..(π / 2), G β θ * sin θ := ⟨_, rfl⟩
  have hsub : ∀ β ∈ Ioo (0 : ℝ) (π / 2),
      s / cos β ^ 2 * (Ici R).indicator Φ (s * tan β) = (Ici β₀).indicator Θ β := by
    intro β hβ
    have hmem : β ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hβ.1, pi_pos], hβ.2⟩
    have hmem₀ : β₀ ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hβ₀.1, pi_pos], hβ₀.2⟩
    by_cases hb : β₀ ≤ β
    · have hRle : R ≤ s * tan β := by
        rw [hR]
        exact mul_le_mul_of_nonneg_left ((strictMonoOn_tan.le_iff_le hmem₀ hmem).mpr hb) hs.le
      have hβ' : arctan (s * tan β / s) = β := by
        rw [mul_div_cancel_left₀ _ hs.ne', arctan_tan hmem.1 hmem.2]
      have hcos : cos β ≠ 0 := (cos_pos_of_mem_Ioo hmem).ne'
      have hsin : sin β ≠ 0 := (sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).ne'
      rw [indicator_of_mem (show s * tan β ∈ Ici R from hRle),
        indicator_of_mem (show β ∈ Ici β₀ from hb), hΦ, hΘ]
      simp only [hβ']
      rw [tan_eq_sin_div_cos]
      field_simp
    · have hRlt : ¬R ≤ s * tan β := by
        rw [hR, not_le]
        exact mul_lt_mul_of_pos_left (strictMonoOn_tan hmem hmem₀ (not_le.mp hb)) hs
      rw [indicator_of_notMem (show s * tan β ∉ Ici R from hRlt),
        indicator_of_notMem (show β ∉ Ici β₀ from hb), mul_zero]
  have hset : Ioo (0 : ℝ) (π / 2) ∩ Ici β₀ = Ico β₀ (π / 2) := by
    ext β
    simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hβ₀.1.trans_le h.1, h.2⟩, h.1⟩⟩
  -- the chain
  have h1 : ∫ x in (ball (0 : ℝ^3) R)ᶜ, f x = ∫ x, A.indicator f x := by
    rw [← integral_indicator measurableSet_ball.compl]
    exact (integral_congr_ae hae).symm
  have h2 : ∫ x, A.indicator f x = 2 * π * ∫ r in Ioi (0 : ℝ), (Ici R).indicator Φ r := by
    rw [integral_volume_of_axisymmetric hrot (hf.indicator hAmeas)]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi hinner
  have h3 : ∫ r in Ioi (0 : ℝ), (Ici R).indicator Φ r =
      ∫ β in Ioo (0 : ℝ) (π / 2), (Ici β₀).indicator Θ β := by
    rw [integral_comp_scaled_tan hs]
    exact setIntegral_congr_fun measurableSet_Ioo hsub
  have h4 : ∫ β in Ioo (0 : ℝ) (π / 2), (Ici β₀).indicator Θ β =
      2 * s ^ 3 * ∫ β in β₀..(π / 2), ∫ θ in (0 : ℝ)..(π / 2), G β θ * sin θ := by
    rw [setIntegral_indicator measurableSet_Ici, hset, integral_Ico_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hβ₀.2.le, hΘ]
    exact intervalIntegral.integral_const_mul _ _
  rw [h1, h2, h3, h4]
  ring

namespace IsTableField

variable {κ : ℝ} {e₀ eπ : Fin 3 → Bool} {F H : ℝ^3 → ℝ^3} {Mβ Mθ Nβ Nθ : ℕ}
  {p : Fin 3 → TrigPoly2 Mβ Mθ ℝ} {q : Fin 3 → TrigPoly2 Nβ Nθ ℝ}

/-- **The pairing of two fields known through tables over the complement of a ball.** For two
fields known through the tables `p`, `q` with one scale `κ > 0` and one pair of parity
patterns, and `β₀ ∈ (0, π/2)`,

`∫_{|x| ≥ κ tan β₀} ⟨F, H⟩ = 4π κ³ ∫_{β₀}^{π/2} ∫₀^{π/2} (∑_k p_k q_k) sin θ dθ dβ`.

It is `setIntegral_compl_ball_eq_quadrant_of_compactified` for the pairing, whose weighted
values are the sum of the products of the tables. -/
theorem setIntegral_compl_ball_inner_eq_quadrant (hF : IsTableField κ e₀ eπ F p)
    (hH : IsTableField κ e₀ eπ H q) (hκ : 0 < κ) {β₀ : ℝ} (hβ₀ : β₀ ∈ Ioo 0 (π / 2)) :
    ∫ x in (ball (0 : ℝ^3) (κ * tan β₀))ᶜ, ⟪F x, H x⟫ =
      4 * π * κ ^ 3 * ∫ β in β₀..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
        (∑ k, (p k).eval β θ * (q k).eval β θ) * sin θ :=
  setIntegral_compl_ball_eq_quadrant_of_compactified
    (f := fun x ↦ ⟪F x, H x⟫) (G := fun β θ ↦ ∑ k, (p k).eval β θ * (q k).eval β θ)
    (integrable_inner_of_memLp_two hF.memLp hH.memLp) hκ
    (continuous_finsetSum _ fun k _ ↦ (p k).continuous_eval.mul (q k).continuous_eval)
    (fun _ hβ _ hθ φ ↦ hF.weighted_inner_eq_sum_eval hH hβ hθ φ)
    (hF.sum_eval_mul_eval_pi_sub hH) hβ₀

/-- The pairing over the complement of the ball of radius `κ tan β₀`, `κ > 0`,
`β₀ ∈ (0, π/2)`, with nodes in `θ` too: for `N > Mβ + Nβ` and `P ≥ (Mθ + Nθ) / 2`, `P > 0`, it
is `4π κ³` times the sum over the nodes `(j π/N, m π/(2P))` of
the whole-space rule (`IsTableField.integral_inner_eq_periodRule`), with the weights of the
interval `[β₀, π/2]` in the place of those of `[0, π/2]`. It is the formula for the quadrant
with the rule for an interval; no certificate uses this form. -/
example (hF : IsTableField κ e₀ eπ F p) (hH : IsTableField κ e₀ eπ H q) (hκ : 0 < κ) {β₀ : ℝ}
    (hβ₀ : β₀ ∈ Ioo 0 (π / 2)) {N P : ℕ} (hN : Mβ + Nβ < N) (hP : 0 < P)
    (hMP : (Mθ + Nθ) / 2 ≤ P) :
    ∫ x in (ball (0 : ℝ^3) (κ * tan β₀))ᶜ, ⟪F x, H x⟫ =
      4 * π * κ ^ 3 * ∑ j : Fin (2 * N), ∑ m : Fin (P + 1),
        intervalPeriodWeight N β₀ (π / 2) j * CAS.Analysis.quarterSinWeight P m *
          ∑ k, (p k).eval (j * π / N) (m * π / (2 * P)) *
            (q k).eval (j * π / N) (m * π / (2 * P)) := by
  rw [hF.setIntegral_compl_ball_inner_eq_quadrant hH hκ hβ₀,
    integral_integral_sum_mul_mul_sin_eq_intervalPeriodRule Finset.univ p q hN hP hMP
      (fun k _ ↦ ⟨_, hF.parityθ₀ k, hH.parityθ₀ k⟩)
      (fun k _ ↦ ⟨_, hF.parityθπ k, hH.parityθπ k⟩)]

/-- **The pairing of two fields known through tables over the complement of a ball, with the
rule in `β` only.** For two fields known through the tables `p`, `q` with one scale `κ > 0`
and one pair of parity patterns, `β₀ ∈ (0, π/2)` and `N > Mβ + Nβ`,

`∫_{|x| ≥ κ tan β₀} ⟨F, H⟩ = 4π κ³ ∑_{j < 2N} V_j ∫₀^{π/2} (∑_k p_k q_k)(j π/N, θ) sin θ dθ`

with the weights `V = intervalPeriodWeight N β₀ (π/2)` of the interval `[β₀, π/2]` on the `2N`
points of the period. The rule has no remainder: the product of the tables is a trigonometric
polynomial of degree below `N` in `β`. The integral in `θ` stays, so of the tables a
certificate needs only the rows in `θ` at the nodes `j π/N`; the weights `V_j` are not
enclosed, and the integral in `θ` of a product of two rows is not evaluated here. -/
theorem setIntegral_compl_ball_inner_eq_sum_integral (hF : IsTableField κ e₀ eπ F p)
    (hH : IsTableField κ e₀ eπ H q) (hκ : 0 < κ) {β₀ : ℝ} (hβ₀ : β₀ ∈ Ioo 0 (π / 2)) {N : ℕ}
    (hN : Mβ + Nβ < N) :
    ∫ x in (ball (0 : ℝ^3) (κ * tan β₀))ᶜ, ⟪F x, H x⟫ =
      4 * π * κ ^ 3 * ∑ j : Fin (2 * N), intervalPeriodWeight N β₀ (π / 2) j *
        ∫ θ in (0 : ℝ)..(π / 2),
          (∑ k, (p k).eval (j * π / N) θ * (q k).eval (j * π / N) θ) * sin θ := by
  rw [hF.setIntegral_compl_ball_inner_eq_quadrant hH hκ hβ₀,
    integral_integral_sum_mul_mul_sin_eq_sum_integral Finset.univ p q hN]

/-- **The pairing over `ℝ³` of two fields known through tables, with the rule in `β` only.** In
the setting of `IsTableField.integral_inner_eq_periodRule`, for `N > Mβ + Nβ`,

`∫ ⟨F, H⟩ = 4π κ³ ∑_{j < 2N} W_j ∫₀^{π/2} (∑_k p_k q_k)(j π/N, θ) sin θ dθ`

with `W = quarterPeriodWeight N`, the weights of the interval `[0, π/2]`. It is the node sum of
`IsTableField.integral_inner_eq_periodRule` with the sine rule read backwards at each node in
`β`. -/
theorem integral_inner_eq_sum_integral (hF : IsTableField κ e₀ eπ F p)
    (hH : IsTableField κ e₀ eπ H q) (hκ : 0 < κ) {N : ℕ} (hN : Mβ + Nβ < N) :
    ∫ x, ⟪F x, H x⟫ =
      4 * π * κ ^ 3 * ∑ j : Fin (2 * N), quarterPeriodWeight N j *
        ∫ θ in (0 : ℝ)..(π / 2),
          (∑ k, (p k).eval (j * π / N) θ * (q k).eval (j * π / N) θ) * sin θ := by
  have hθ0 : ∀ k ∈ Finset.univ, ∃ e, ParityAtθ 0 e (p k) ∧ ParityAtθ 0 e (q k) :=
    fun k _ ↦ ⟨_, hF.parityθ₀ k, hH.parityθ₀ k⟩
  have hθπ : ∀ k ∈ Finset.univ, ∃ e,
      ParityAtθ (π / 2) e (p k) ∧ ParityAtθ (π / 2) e (q k) :=
    fun k _ ↦ ⟨_, hF.parityθπ k, hH.parityθπ k⟩
  have hP : 0 < (Mθ + Nθ) / 2 + 1 := Nat.succ_pos _
  have hMP : (Mθ + Nθ) / 2 ≤ (Mθ + Nθ) / 2 + 1 := Nat.le_succ _
  have h := integral_integral_sum_mul_mul_sin_eq_intervalPeriodRule Finset.univ p q hN hP hMP
    hθ0 hθπ 0 (π / 2)
  have h' := integral_integral_sum_mul_mul_sin_eq_sum_integral Finset.univ p q hN 0 (π / 2)
  simp only [intervalPeriodWeight_zero_pi_div_two] at h h'
  rw [hF.integral_inner_eq_periodRule hH hκ hN hP hMP, ← h, h']

end IsTableField

end PDE.CoordinateSystems.Spherical
