/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.Expansion
public import NavierStokes.Nonuniqueness.Ball.AngularCollected
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.FrameOperator
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Integral.IntervalCauchySchwarz
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The pairing of two Bessel fields through a matrix expansion, as a radial integral

## Motivation

The matrix (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63) has the entries
`⟨ψ_k, Q ψ_j⟩_Ω` for the eigenfunctions of the ball, computed "using numerical integration".
The authors' code integrates in the polar angle in closed form and in the radius by quadrature.
Which one-dimensional integrals does an entry consist of, for a `Q` given by a trigonometric
expansion of its six frame entries?

## The idea

A Bessel field has the frame coefficients `Rᵢ(r) aᵢ(θ)` on the meridian, and an entry of the
matrix is `∑ q_{mn} f_m(π r / 2R₀) g_n(θ)` inside the ball of radius `R₀`. The pairing is
invariant under the rotations about the axis, so the ball integral is `2π` times the integral
over `(r, θ)`, and the integrand is a finite sum of products of a function of `r` and a function
of `θ`. Integrating in `θ` first leaves

`2π ∫₀^{R₀} r² ∑ᵢⱼ Rᵢ(r) R'ⱼ(r) ∑ₘₙ q_{mn} f_m(π r / 2R₀) (∫₀^π aᵢ a'ⱼ g_n sin θ dθ) dr`.

## Main results

For every expansion with radial Dirichlet families, every radius and all Bessel fields (scope:
all):

* `Expansion.operator_eq_frameOperator`: the operator field is the frame operator of the matrix.
* `Expansion.integrableOn_inner_operator`: the pairing of two continuous fields is integrable on
  every ball.
* `Expansion.integral_ball_inner_besselBasis_operator`: the pairing in the variables `(r, θ)`.
* `Expansion.angularIntegral`, `Expansion.radialFunction`,
  `Expansion.integral_ball_inner_besselBasis_operator_eq_radial`: the pairing as the integral of
  a radial function whose angular factors are integrals over `(0, π)`.
* `Expansion.contDiff_radialFunction`: the radial function is smooth.
* `Expansion.angularIntegral_swap`: the angular integral does not change when the two fields
  and the two frame indices are exchanged.
* `Expansion.abs_angularIntegral_le_sqrt_mul_sqrt`: an angular integral is at most the product
  of the norms of the two angular factors in `L²(sin θ dθ)`.
* `TrigFamily.term`, `TrigFamily.mode_eq_term`, `Expansion.angularIntegral_eq_collected` (all
  degrees `l, l' ≤ 99`): every angular integral is a rational number plus `π` times a rational
  number, given by finite lists.

## Relations

The frame coefficients `basisFrameRadial`, `basisFrameAngular` with
`besselBasis_point_eq_frame` are level 8's (`NavierStokes/Nonuniqueness/Ball/ModeIntegrals.lean`).
Level 8 proves the same reduction for its own coefficient structure
(`integral_ball_inner_besselBasis_cartesianOperator_eq_radial`); with `Expansion.ofMarch` it is
the case of the March bases. The expansion of a product of two angular factors in cosines and
sines is level 8's `collectedAngularTerms` (`Ball/AngularCollected.lean`), and the moments are
`TrigTerm.ratMoment`, `TrigTerm.piMoment` of PDEAtlas. The ball integral is
`PDE.CoordinateSystems.Spherical.integral_ball_inner_frameOperator_eq_frame` (staged). For the
November data, `November.evenMatrixQ_apply` and `November.oddMatrixQ_apply`
(`Ball/MatrixProblem.lean`) express the entries of (6.6) by these pairings.

## What stays open

The values of the angular integrals are not computed here. For five of the six entries of the
November `Q` they are in level 8's table (`Ball/AngularTable.lean`); for `Q₂₃` no table is
built. The radial integral is treated in `Compensation/EntryQuadrature.lean` by the seven-point
rule with its remainder; the values of the rule are not computed.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): (6.6), p. 63; Section 7.2, p. 66.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Ball NavierStokes.SpectralProfile
open PDE.Analysis PDE.Analysis.SpecialFunctions
open scoped RealInnerProductSpace ContDiff

namespace NavierStokes.Nonuniqueness.Exact

namespace TrigFamily

/-- The `n`-th function of a family as one trigonometric term with coefficient `1`. -/
def term : TrigFamily → ℕ → TrigTerm
  | cosEven, n => ⟨1, 2 * n, false⟩
  | sinEven, n => ⟨1, 2 * n + 2, true⟩
  | sinOdd, n => ⟨1, 2 * n + 1, true⟩
  | cosOdd, n => ⟨1, 2 * n + 1, false⟩

/-- A function of a family is the value of its term. -/
theorem mode_eq_term (f : TrigFamily) (n : ℕ) (θ : ℝ) : f.mode n θ = (f.term n).eval θ := by
  cases f <;> simp [mode, term, TrigTerm.eval]

end TrigFamily

end NavierStokes.Nonuniqueness.Exact

namespace NavierStokes.Nonuniqueness.Ball

/-- The slot of an entry of a symmetric matrix does not depend on the order of its two
indices. -/
theorem compensationSlot_comm (i j : Fin 3) : compensationSlot i j = compensationSlot j i := by
  fin_cases i <;> fin_cases j <;> rfl

end NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.Expansion

variable {M L : ℕ} (Q : Expansion M L)

/-- The operator field of an expansion is the frame operator of its matrix. -/
theorem operator_eq_frameOperator (R₀ : ℝ) : Q.operator R₀ = frameOperator (Q.matrix R₀) :=
  rfl

/-- The pairing of two continuous fields through the operator field is integrable on every
ball. -/
theorem integrableOn_inner_operator (h : Q.RadialDirichlet) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {u v : ℝ^3 → ℝ^3} (hu : Continuous u) (hv : Continuous v) (R : ℝ) :
    IntegrableOn (fun x ↦ ⟪u x, Q.operator R₀ x (v x)⟫) (ball 0 R) := by
  obtain ⟨Cu, hCu⟩ := (isCompact_closedBall (0 : ℝ^3) R).exists_bound_of_continuousOn
    hu.continuousOn
  obtain ⟨Cv, hCv⟩ := (isCompact_closedBall (0 : ℝ^3) R).exists_bound_of_continuousOn
    hv.continuousOn
  have happly : Measurable fun x ↦ Q.operator R₀ x (v x) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp
      ((Q.measurable_operator h hR₀).prodMk hv.measurable)
  refine Measure.integrableOn_of_bounded (M := Cu * (Q.operatorBudget * Cv))
    measure_ball_lt_top.ne (Measurable.inner hu.measurable happly).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_
  have hx' : x ∈ closedBall (0 : ℝ^3) R := ball_subset_closedBall hx
  have hbudget : 0 ≤ Q.operatorBudget := (norm_nonneg _).trans (Q.norm_operator_le R₀ x)
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hQv : ‖Q.operator R₀ x (v x)‖ ≤ Q.operatorBudget * Cv :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (Q.norm_operator_le R₀ x)
      (hCv x hx') (norm_nonneg _) hbudget)
  exact mul_le_mul (hCu x hx') hQv (norm_nonneg _) ((norm_nonneg _).trans (hCu x hx'))

/-- **The pairing of two Bessel fields in spherical coordinates.** On the ball of radius `R`,

`∫ ⟪ψ, Q ψ'⟫ = 2π ∫₀ᴿ r² ∫₀^π (∑ᵢⱼ Rᵢ(r) aᵢ(θ) Qᵢⱼ(r, θ) R'ⱼ(r) a'ⱼ(θ)) sin θ dθ dr`,

with the frame coefficients `Rᵢ aᵢ` of `ψ = besselBasis R k l α` and `R'ⱼ a'ⱼ` of `ψ'`. -/
theorem integral_ball_inner_besselBasis_operator (h : Q.RadialDirichlet) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {R : ℝ} (hR : 0 < R) {k k' : ModeKind} {l l' : ℕ} {α α' : ℝ} (hk : BasisParameters k l α)
    (hk' : BasisParameters k' l' α') :
    ∫ x in ball (0 : ℝ^3) R, ⟪besselBasis R k l α x,
        Q.operator R₀ x (besselBasis R k' l' α' x)⟫ =
      2 * π * ∫ r in (0 : ℝ)..R, r ^ 2 * ∫ θ in (0 : ℝ)..π,
        (∑ i, ∑ j, (basisFrameRadial R k l α r i * basisFrameAngular k l θ i) *
          Q.matrix R₀ r θ i j *
            (basisFrameRadial R k' l' α' r j * basisFrameAngular k' l' θ j)) * sin θ :=
  integral_ball_inner_frameOperator_eq_frame (Q.matrix R₀) hR.le
    (besselBasis_isEquivariantUnderAxisRotation R k l α)
    (besselBasis_isEquivariantUnderAxisRotation R k' l' α')
    (Q.integrableOn_inner_operator h hR₀ (continuous_besselBasis R k l α)
      (continuous_besselBasis R k' l' α') R) _ _
    (fun _ hr θ _ ↦ besselBasis_point_eq_frame hR.ne' hk hr.1.ne' θ)
    (fun _ hr θ _ ↦ besselBasis_point_eq_frame hR.ne' hk' hr.1.ne' θ)

/-- The angular integral `∫₀^π aᵢ(θ) a'ⱼ(θ) g_n(θ) sin θ dθ` of the angular factors of two
Bessel fields against the `n`-th angular function of the entry at row `i`, column `j`. -/
def angularIntegral (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) (n : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, basisFrameAngular k l θ i * basisFrameAngular k' l' θ j *
    (Q.angular (compensationSlot i j)).mode n θ * sin θ

/-- The angular integral does not change when the two Bessel fields and the two frame indices
are exchanged: the matrix of the expansion is symmetric. -/
theorem angularIntegral_swap (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3)
    (n : ℕ) : Q.angularIntegral k l k' l' i j n = Q.angularIntegral k' l' k l j i n := by
  rw [angularIntegral, angularIntegral, compensationSlot_comm i j]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  ring

/-- **An angular integral is at most the product of the norms of the two angular factors** in
`L²(sin θ dθ)`, by the Cauchy–Schwarz inequality: the angular functions of the expansion are
cosines and sines. The squares of the norms are level 8's `massAngularIntegral`, with the values
`2/(2l+1)` for `S_l` and `2l(l+1)/(2l+1)` for `S_l'` (`massAngularIntegral_self`). -/
theorem abs_angularIntegral_le_sqrt_mul_sqrt (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ)
    (i j : Fin 3) (n : ℕ) :
    |Q.angularIntegral k l k' l' i j n| ≤
      √(massAngularIntegral k l k l i) * √(massAngularIntegral k' l' k' l' j) :=
  PDE.Analysis.abs_intervalIntegral_mul_mul_le_sqrt_mul_sqrt Real.pi_pos.le
    (continuous_basisFrameAngular k l i) (continuous_basisFrameAngular k' l' j)
    ((Q.angular _).contDiff_mode n).continuous continuous_sin
    (fun _ hx ↦ Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
    (fun x _ ↦ (Q.angular _).abs_mode_le_one n x)

/-- The radial integrand of the pairing on the ball of radius `R₀`:
`r² ∑ᵢⱼ Rᵢ(r) R'ⱼ(r) ∑ₘₙ q_{mn} f_m(π r / 2R₀) ∫₀^π aᵢ a'ⱼ g_n sin θ`. -/
def radialFunction (R₀ : ℝ) (k : ModeKind) (l : ℕ) (α : ℝ) (k' : ModeKind) (l' : ℕ) (α' r : ℝ) :
    ℝ :=
  r ^ 2 * ∑ i, ∑ j, basisFrameRadial R₀ k l α r i * basisFrameRadial R₀ k' l' α' r j *
    ∑ m : Fin M, ∑ n : Fin L, Q.coefficient (compensationSlot i j) m n *
      (Q.radial (compensationSlot i j)).mode m (π * r / (2 * R₀)) *
        Q.angularIntegral k l k' l' i j n

/-- The radial integrand is smooth. -/
theorem contDiff_radialFunction (R₀ : ℝ) (k : ModeKind) (l : ℕ) (α : ℝ) (k' : ModeKind) (l' : ℕ)
    (α' : ℝ) : ContDiff ℝ ∞ (Q.radialFunction R₀ k l α k' l' α') := by
  unfold radialFunction
  refine (contDiff_id.pow 2).mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_)
  refine ((contDiff_basisFrameRadial R₀ k l α i).mul
    (contDiff_basisFrameRadial R₀ k' l' α' j)).mul
      (ContDiff.sum fun m _ ↦ ContDiff.sum fun n _ ↦ ?_)
  exact (contDiff_const.mul (((Q.radial _).contDiff_mode m).comp (by fun_prop))).mul
    contDiff_const

/-- **The pairing of two Bessel fields as a radial integral.** On the ball of radius `R₀` of
the expansion,

`∫_{B(0,R₀)} ⟪ψ, Q ψ'⟫ = 2π ∫₀^{R₀} radialFunction(r) dr`:

the integral in the polar angle is taken first, and it enters through the numbers
`angularIntegral`. This is the form in which the matrix (6.6) is computed. -/
theorem integral_ball_inner_besselBasis_operator_eq_radial (h : Q.RadialDirichlet) {R₀ : ℝ}
    (hR₀ : 0 < R₀) {k k' : ModeKind} {l l' : ℕ} {α α' : ℝ} (hk : BasisParameters k l α)
    (hk' : BasisParameters k' l' α') :
    ∫ x in ball (0 : ℝ^3) R₀, ⟪besselBasis R₀ k l α x,
        Q.operator R₀ x (besselBasis R₀ k' l' α' x)⟫ =
      2 * π * ∫ r in (0 : ℝ)..R₀, Q.radialFunction R₀ k l α k' l' α' r := by
  rw [Q.integral_ball_inner_besselBasis_operator h hR₀ hR₀ hk hk']
  congr 1
  refine intervalIntegral_congr_Ioo hR₀.le fun r hr ↦ ?_
  simp only [radialFunction]
  congr 1
  have hentry (θ : ℝ) (i j : Fin 3) : Q.matrix R₀ r θ i j =
      ∑ m : Fin M, ∑ n : Fin L, Q.coefficient (compensationSlot i j) m n *
        (Q.radial (compensationSlot i j)).mode m (π * r / (2 * R₀)) *
          (Q.angular (compensationSlot i j)).mode n θ := by
    simp only [matrix, symmetricMatrixFromSix_apply, entry, hr.2.le, ↓reduceIte, normalizedEntry]
  set C : Fin 3 × Fin 3 × Fin M × Fin L → ℝ := fun p ↦
    basisFrameRadial R₀ k l α r p.1 * basisFrameRadial R₀ k' l' α' r p.2.1 *
      (Q.coefficient (compensationSlot p.1 p.2.1) p.2.2.1 p.2.2.2 *
        (Q.radial (compensationSlot p.1 p.2.1)).mode p.2.2.1 (π * r / (2 * R₀))) with hC
  set g : Fin 3 × Fin 3 × Fin M × Fin L → ℝ → ℝ := fun p θ ↦
    basisFrameAngular k l θ p.1 * basisFrameAngular k' l' θ p.2.1 *
      (Q.angular (compensationSlot p.1 p.2.1)).mode p.2.2.2 θ * sin θ with hg
  have hpt (θ : ℝ) : (∑ i, ∑ j, (basisFrameRadial R₀ k l α r i * basisFrameAngular k l θ i) *
      Q.matrix R₀ r θ i j *
        (basisFrameRadial R₀ k' l' α' r j * basisFrameAngular k' l' θ j)) * sin θ =
      ∑ p, C p * g p θ := by
    simp only [hentry, Fintype.sum_prod_type, hC, hg, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hgc (p : Fin 3 × Fin 3 × Fin M × Fin L) : Continuous (g p) :=
    (((continuous_basisFrameAngular k l p.1).mul (continuous_basisFrameAngular k' l' p.2.1)).mul
      ((Q.angular _).contDiff_mode _).continuous).mul continuous_sin
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ,
    intervalIntegral.integral_finsetSum (f := fun p θ ↦ C p * g p θ) fun p _ ↦
      (continuous_const.mul (hgc p)).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul, Fintype.sum_prod_type, hC, hg,
    angularIntegral]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- **The angular integrals in closed form** ("closed-form angle"). For degrees `l, l' ≤ 99`
the angular integral of two Bessel fields against the `n`-th angular function of an entry is the
moment of a finite list of cosines and sines: a rational number plus `π` times a rational
number. The list is the product of the collected expansion of `aᵢ a'ⱼ` with the term of the
angular function. -/
theorem angularIntegral_eq_collected (k : ModeKind) {l : ℕ} (hl : l ≤ 99) (k' : ModeKind)
    {l' : ℕ} (hl' : l' ≤ 99) (i j : Fin 3) (n : ℕ) :
    Q.angularIntegral k l k' l' i j n =
      (((trigTermsMul (collectedAngularTerms k l k' l' i j)
          [(Q.angular (compensationSlot i j)).term n]).map TrigTerm.ratMoment).sum : ℚ) +
        π * (((trigTermsMul (collectedAngularTerms k l k' l' i j)
          [(Q.angular (compensationSlot i j)).term n]).map TrigTerm.piMoment).sum : ℚ) := by
  rw [← integral_trigTermsEval_mul_sin, angularIntegral]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [trigTermsEval_trigTermsMul, trigTermsEval_collectedAngularTerms k hl k' hl',
    TrigFamily.mode_eq_term, trigTermsEval_cons, trigTermsEval_nil, add_zero]

end NavierStokes.Nonuniqueness.Exact.Expansion
