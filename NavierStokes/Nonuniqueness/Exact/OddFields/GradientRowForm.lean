/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientColumnQuotients
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientAngularRule
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientSwirlRule

/-!
# The gradient pairing of two stored odd fields as a row form

## Motivation

The Gram matrix `D i j = ∫ ∑_k ⟨∂_k Φ_i, ∂_k Φ_j⟩` of the gradients of the 25 stored odd inverse
fields is behind (4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43).
`Exact/Candidates/OddGradientSplit.lean` writes it as a sum over the nodes `(β, θ)` of eighteen
weighted derivative tables. Can the sum over the nodes in `θ` be taken in closed form, so that
a kernel program only needs the numbers of a row in `β`?

## The idea

At a node in `β` each of the eighteen tables is a sum over the columns `l` of a number of the
row times a fixed function of `θ` (`GradientColumnSums.lean`, with the two entries with `cot θ`
in the regular form of `GradientColumnQuotients.lean`). The sum of the nine products of the
tables of two fields at an angle is therefore a sum of products of two combinations of the
angular functions: `meridionalPairing` for the radial and the polar component and
`swirlPairing` for the swirl. The sine rule on such a product is the double sum of the
coefficients times the Gram numbers of the angular functions, which are known in closed form:
`1/(4l+3)` and `μ_l/(4l+3)` on the diagonal for the scalar and the polar basis, the tangential
form for the entries `(θ, θ)` and `(φ, φ)`, the moments of the rule for the swirl sines and for
the cosines of their derivatives, and the Gram numbers of the regular quotients. This gives
the row forms `meridionalRowForm` and `swirlRowForm`. The masks of the two parts of a field
drop out: every column belongs to exactly one part, and a term of a row form has the two masks
of one column, or of the swirl. With the divergence overwrite `μ_l qb = -(rr + 2 qa)` the
meridional row form has three terms.

## Main results

* `swirlGradientGram` (definition, all `l`, `k`): the Gram number of the three tangential
  swirl entries.
* `meridionalPairing`, `swirlPairing`, `meridionalRowForm`, `swirlRowForm` (definitions, all
  `L`, all rows).
* `GradientColumnForms.sum_eval_mul_eval` (scope: all tables with the nine column forms at
  every angle, all `θ`): the sum of the nine products of two families of tables is the sum of
  the two pairings.
* `sum_quarterSinWeight_mul_meridionalPairing`, `sum_quarterSinWeight_mul_swirlPairing` (all
  `L`, all `P > 0` with `2L ≤ P`, all rows): the sine rule on the pairings gives the row forms.
* `GradientColumnForms.sum_quarterSinWeight_mul_sum_eval_mul` (the same scope, all tables with
  the nine column forms): the sine rule on the nine products.
* `sum_meridionalRowForm_partMask`, `sum_swirlRowForm_partMask` (all rows): the masks of the
  two parts drop out.
* `meridionalRowForm_eq_of_divergence` (all rows with `μ_l q_1 = -(r_0 + 2 q_0)`): the
  meridional row form with three terms.
* `Eigenpair.CandidateCoefficients.gradientRowForm` (definition),
  `sum_quarterSinWeight_mul_sum_partWeightedGradientTrig_mul` (all stored odd fields, all `β`,
  all `P > 0` with `2L ≤ P`), `integral_sum_inner_fderiv_eq_rowForm` (all pairs of stored odd
  fields of one positive scale, all `N` with `2M + 6 < 2N`): the gradient pairing is
  `4π s³ ∑_a τ_a gradientRowForm B B' (a π/(2N))`.
* `Eigenpair.CandidateCoefficients.angularEigenvalue_mul_gradQuotientRow_one`,
  `gradientRowForm_eq` (all stored odd fields, all `β`): the form with three meridional terms
  that a program evaluates.

## Relations

Uses `GradientColumnForms`, `partGradientColumnForms`, `gradRadialRow`, `gradQuotientRow`,
`gradRadialRow_zero_eq` (`Exact/OddFields/GradientColumnSums.lean`),
`GradientColumnForms.one_two`, `two_two` (`GradientColumnSums.lean`) with the staged
`PDE.Analysis.evenSineQuotient` and `polarOverSin` (`GradientAngularGram.lean`), `tangentialForm`,
`sum_quarterSinWeight_mul_tangentialForm` (`GradientAngularRule.lean`),
`sum_quarterSinWeight_mul_sum_scalar_mul_sum_scalar`, `_sum_polar_mul_sum_polar`,
`_sum_evenSineMode_mul_sum`, `_sum_evenCos_mul_sum` (`GradientRuleForms.lean`),
`sum_evenSineMode_mul_add_sum_quotient_mul_cos`,
`sum_quarterSinWeight_mul_sum_evenSineQuotient_mul_sum` (`GradientSwirlRule.lean`),
`evenSineQuotientGram` (`GradientSwirlQuotientGram.lean`), `sum_partMask_mul_partMask`
(`AngularGram.lean`), `integral_sum_inner_fderiv_pair_eq_nodes`,
`sum_partWeightedGradientTrig_mul` (`Exact/Candidates/OddGradientSplit.lean`). The mass twin is
`sum_quarterSinWeight_mul_partPhi_mul` (`Exact/OddFields/MassRows.lean`).
`GradientRowFamily.lean`, `GradientRowBound.lean`, `GradientRowAssembly.lean`,
`GradientRowFinal.lean` and `GradientMatrix.lean` use this module.

## What stays open

The quadratic form of a family as the row form of the combined rows is
`sum_sum_mul_mul_gradientRowForm` (`GradientRowFamily.lean`).
`swirlGradientGram` has the Gram number of the quotients as the sum `evenSineQuotientGram`, not
as a sum of `1/(2j-1)` over an interval. No row number is evaluated or enclosed here.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open MeasureTheory CAS.Analysis PDE.Analysis Finset
open scoped RealInnerProductSpace

variable {Nβ Nθ L : ℕ}

/-! ### The pairings of two rows at an angle and the row forms -/

/-- The Gram number of the three tangential swirl entries `(φ, θ)`, `(r, φ)`, `(θ, φ)` of the
columns `l`, `k`: `(2l+2)(2k+2)/2 · (m_|l-k| + m_(l+k+2))` for the cosines of the
`θ`-derivative of the swirl sines, with `m_i = 1/(1-4i²)`, plus the Gram number
`evenSineQuotientGram l k` of the regular quotients `sin((2l+2)θ)/sin θ`. -/
def swirlGradientGram (l k : ℕ) : ℝ :=
  (2 * (l : ℝ) + 2) * (2 * (k : ℝ) + 2) / 2 *
      (quarterSinMoment (max l k - min l k) + quarterSinMoment (l + k + 2)) +
    evenSineQuotientGram l k

/-- The sum of the products of the entries `(r, r)`, `(θ, r)`, `(r, θ)`, `(θ, θ)`, `(φ, φ)` of
two rows at the angle `θ`, without the weight `sin θ`: `r c l` are the numbers of the radial
column and `q c l` the numbers of the entries with `1/r`, for the radial component `c = 0` and
the polar component `c = 1`. -/
def meridionalPairing (L : ℕ) (r q r' q' : Fin 3 → Fin L → ℝ) (θ : ℝ) : ℝ :=
  (∑ l : Fin L, r 0 l * scalarAngularBasis L l θ) *
        (∑ k : Fin L, r' 0 k * scalarAngularBasis L k θ) +
      (∑ l : Fin L, r 1 l * polarAngularBasis L l θ) *
        (∑ k : Fin L, r' 1 k * polarAngularBasis L k θ) +
      (∑ l : Fin L, (q 0 l + q 1 l) * polarAngularBasis L l θ) *
        (∑ k : Fin L, (q' 0 k + q' 1 k) * polarAngularBasis L k θ) +
    tangentialForm L (q 0) (q 1) (q' 0) (q' 1) θ

/-- The sum of the products of the swirl entries `(φ, r)`, `(φ, θ)`, `(r, φ)`, `(θ, φ)` of two
rows at the angle `θ`, without the weight `sin θ`: the entries `(r, φ)` and `(θ, φ)` together
are the products of the combinations of the regular quotients, since `sin² θ + cos² θ = 1`. -/
def swirlPairing (L : ℕ) (r q r' q' : Fin 3 → Fin L → ℝ) (θ : ℝ) : ℝ :=
  (∑ l : Fin L, r 2 l * evenSineMode l θ) * (∑ k : Fin L, r' 2 k * evenSineMode k θ) +
      (∑ l : Fin L, (2 * (l : ℝ) + 2) * q 2 l * Real.cos ((2 * (l : ℝ) + 2) * θ)) *
        (∑ k : Fin L, (2 * (k : ℝ) + 2) * q' 2 k * Real.cos ((2 * (k : ℝ) + 2) * θ)) +
    (∑ l : Fin L, q 2 l * evenSineQuotient l θ) * (∑ k : Fin L, q' 2 k * evenSineQuotient k θ)

/-- The row form of the radial and the polar component of two rows: with `μ_l = (2l+1)(2l+2)`,
`∑_l (r_0 r_0' + μ_l r_1 r_1' + (μ_l + 2) q_0 q_0' + 2 μ_l (q_0 q_1' + q_1 q_0') +
μ_l² q_1 q_1') / (4l+3)`. -/
def meridionalRowForm (r q r' q' : Fin 3 → Fin L → ℝ) : ℝ :=
  ∑ l : Fin L, (r 0 l * r' 0 l + angularEigenvalue l * (r 1 l * r' 1 l) +
    (angularEigenvalue l + 2) * (q 0 l * q' 0 l) +
    2 * angularEigenvalue l * (q 0 l * q' 1 l + q 1 l * q' 0 l) +
    angularEigenvalue l ^ 2 * (q 1 l * q' 1 l)) / (4 * (l : ℝ) + 3)

/-- The row form of the swirl of two rows:
`∑_l ∑_k (r_2(l) r_2'(k) angularGram 2 l k + q_2(l) q_2'(k) swirlGradientGram l k)`. -/
def swirlRowForm (r q r' q' : Fin 3 → Fin L → ℝ) : ℝ :=
  ∑ l : Fin L, ∑ k : Fin L,
    (r 2 l * r' 2 k * angularGram 2 l k + q 2 l * q' 2 k * swirlGradientGram l k)

/-! ### The nine products at an angle -/

/-- **The sum of the nine products of two families of tables with the column forms**, at every
angle `θ`: if the nine sums of `GradientColumnForms` hold at every angle for `W` with the mask
`m` and the row numbers `R`, `Q`, and for `W'` with `m'`, `R'`, `Q'`, then
`∑_{ij} W_ij W'_ij = meridionalPairing + swirlPairing` of the masked rows. The two entries with
`cot θ` are taken in the regular form, and the entries `(r, φ)` and `(θ, φ)` are joined by
`sum_evenSineMode_mul_add_sum_quotient_mul_cos`. -/
theorem GradientColumnForms.sum_eval_mul_eval {W W' : Fin 3 → Fin 3 → TrigPoly2 Nβ Nθ ℝ}
    {m R Q m' R' Q' : Fin 3 → Fin L → ℝ} {β : ℝ}
    (hF : ∀ t : ℝ, GradientColumnForms L W m R Q β t)
    (hF' : ∀ t : ℝ, GradientColumnForms L W' m' R' Q' β t) (θ : ℝ) :
    ∑ c : Fin 3 × Fin 3, (W c.1 c.2).eval β θ * (W' c.1 c.2).eval β θ =
      meridionalPairing L (fun c l ↦ m c l * R c l) (fun c l ↦ m c l * Q c l)
          (fun c l ↦ m' c l * R' c l) (fun c l ↦ m' c l * Q' c l) θ +
        swirlPairing L (fun c l ↦ m c l * R c l) (fun c l ↦ m c l * Q c l)
          (fun c l ↦ m' c l * R' c l) (fun c l ↦ m' c l * Q' c l) θ := by
  have h := hF θ
  have h' := hF' θ
  have h12 : (W 1 2).eval β θ =
      -∑ l : Fin L, m 2 l * Q 2 l * (evenSineQuotient l θ * Real.cos θ) :=
    GradientColumnForms.one_two hF (E := fun l ↦ evenSineQuotient l)
      (fun l ↦ continuous_evenSineQuotient l) (fun l t ↦ (sin_mul_evenSineQuotient l t).symm) θ
  have h12' : (W' 1 2).eval β θ =
      -∑ l : Fin L, m' 2 l * Q' 2 l * (evenSineQuotient l θ * Real.cos θ) :=
    GradientColumnForms.one_two hF' (E := fun l ↦ evenSineQuotient l)
      (fun l ↦ continuous_evenSineQuotient l) (fun l t ↦ (sin_mul_evenSineQuotient l t).symm) θ
  have h22 : (W 2 2).eval β θ = ∑ l : Fin L, (m 0 l * Q 0 l * scalarAngularBasis L l θ +
      m 1 l * Q 1 l * (polarOverSin L l θ * Real.cos θ)) :=
    GradientColumnForms.two_two hF (K := polarOverSin L) (fun l ↦ continuous_polarOverSin L l)
      (fun l t ↦ polarAngularBasis_eq_sin_mul L l t) θ
  have h22' : (W' 2 2).eval β θ = ∑ l : Fin L, (m' 0 l * Q' 0 l * scalarAngularBasis L l θ +
      m' 1 l * Q' 1 l * (polarOverSin L l θ * Real.cos θ)) :=
    GradientColumnForms.two_two hF' (K := polarOverSin L) (fun l ↦ continuous_polarOverSin L l)
      (fun l t ↦ polarAngularBasis_eq_sin_mul L l t) θ
  have e21 : ∀ x : Fin L → ℝ,
      ∑ l : Fin L, x l * ((2 * (l : ℝ) + 2) * Real.cos ((2 * (l : ℝ) + 2) * θ)) =
        ∑ l : Fin L, (2 * (l : ℝ) + 2) * x l * Real.cos ((2 * (l : ℝ) + 2) * θ) :=
    fun x ↦ sum_congr rfl fun l _ ↦ by ring
  have hsw : (∑ l : Fin L, m 2 l * Q 2 l * evenSineMode l θ) *
        (∑ k : Fin L, m' 2 k * Q' 2 k * evenSineMode k θ) +
      (∑ l : Fin L, m 2 l * Q 2 l * (evenSineQuotient l θ * Real.cos θ)) *
        (∑ k : Fin L, m' 2 k * Q' 2 k * (evenSineQuotient k θ * Real.cos θ)) =
      (∑ l : Fin L, m 2 l * Q 2 l * evenSineQuotient l θ) *
        ∑ k : Fin L, m' 2 k * Q' 2 k * evenSineQuotient k θ :=
    sum_evenSineMode_mul_add_sum_quotient_mul_cos (fun l ↦ m 2 l * Q 2 l)
      (fun k ↦ m' 2 k * Q' 2 k) θ
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  rw [h.zero_zero, h.zero_one, h.zero_two, h.one_zero, h.one_one, h12, h.two_zero, h.two_one,
    h22, h'.zero_zero, h'.zero_one, h'.zero_two, h'.one_zero, h'.one_one, h12', h'.two_zero,
    h'.two_one, h22', e21 (fun l ↦ m 2 l * Q 2 l), e21 (fun l ↦ m' 2 l * Q' 2 l)]
  simp only [meridionalPairing, swirlPairing, tangentialForm]
  linear_combination hsw

/-! ### The sine rule on the pairings -/

/-- **The sine rule on the meridional pairing.** For every `L`, every `P > 0` with `2L ≤ P` and
all rows, the sum over the nodes `n π/(2P)` of `[0, π/2]` of the sine weight times
`meridionalPairing` is `meridionalRowForm`: the rule on two combinations of the scalar basis,
twice on two combinations of the polar basis, and on the tangential form. -/
theorem sum_quarterSinWeight_mul_meridionalPairing {L P : ℕ} (hP : 0 < P) (hLP : 2 * L ≤ P)
    (r q r' q' : Fin 3 → Fin L → ℝ) :
    ∑ n : Fin (P + 1), quarterSinWeight P n *
        meridionalPairing L r q r' q' (n * Real.pi / (2 * P)) =
      meridionalRowForm r q r' q' := by
  simp only [meridionalPairing, mul_add, sum_add_distrib]
  rw [sum_quarterSinWeight_mul_sum_scalar_mul_sum_scalar hP hLP (r 0) (r' 0),
    sum_quarterSinWeight_mul_sum_polar_mul_sum_polar hP hLP (r 1) (r' 1),
    sum_quarterSinWeight_mul_sum_polar_mul_sum_polar hP hLP (fun l ↦ q 0 l + q 1 l)
      (fun k ↦ q' 0 k + q' 1 k),
    sum_quarterSinWeight_mul_tangentialForm hP hLP (q 0) (q 1) (q' 0) (q' 1),
    meridionalRowForm, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun l _ ↦ by ring

/-- **The sine rule on the swirl pairing.** For every `L`, every `P > 0` with `2L ≤ P` and all
rows, the sum over the nodes `n π/(2P)` of `[0, π/2]` of the sine weight times `swirlPairing`
is `swirlRowForm`: the rule on two combinations of the swirl sines, of the cosines of their
derivatives and of their regular quotients. -/
theorem sum_quarterSinWeight_mul_swirlPairing {L P : ℕ} (hP : 0 < P) (hLP : 2 * L ≤ P)
    (r q r' q' : Fin 3 → Fin L → ℝ) :
    ∑ n : Fin (P + 1), quarterSinWeight P n *
        swirlPairing L r q r' q' (n * Real.pi / (2 * P)) =
      swirlRowForm r q r' q' := by
  simp only [swirlPairing, mul_add, sum_add_distrib]
  rw [sum_quarterSinWeight_mul_sum_evenSineMode_mul_sum hP hLP (r 2) (r' 2),
    sum_quarterSinWeight_mul_sum_evenCos_mul_sum hP hLP (fun l ↦ (2 * (l : ℝ) + 2) * q 2 l)
      (fun k ↦ (2 * (k : ℝ) + 2) * q' 2 k),
    sum_quarterSinWeight_mul_sum_evenSineQuotient_mul_sum hP hLP (q 2) (q' 2), swirlRowForm,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [swirlGradientGram]
  ring

/-- **The sine rule on the nine products of two families of tables with the column forms.**
For every `L`, every `P > 0` with `2L ≤ P` and tables `W`, `W'` with the nine sums of
`GradientColumnForms` at every angle, the sum over the nodes `n π/(2P)` of the sine weight
times `∑_{ij} W_ij W'_ij` is `meridionalRowForm + swirlRowForm` of the masked rows. It is
`GradientColumnForms.sum_eval_mul_eval` at each node and the rule on the two pairings. -/
theorem GradientColumnForms.sum_quarterSinWeight_mul_sum_eval_mul
    {W W' : Fin 3 → Fin 3 → TrigPoly2 Nβ Nθ ℝ} {m R Q m' R' Q' : Fin 3 → Fin L → ℝ} {β : ℝ}
    (hF : ∀ t : ℝ, GradientColumnForms L W m R Q β t)
    (hF' : ∀ t : ℝ, GradientColumnForms L W' m' R' Q' β t) {P : ℕ} (hP : 0 < P)
    (hLP : 2 * L ≤ P) :
    ∑ n : Fin (P + 1), quarterSinWeight P n * ∑ c : Fin 3 × Fin 3,
        (W c.1 c.2).eval β (n * Real.pi / (2 * P)) *
          (W' c.1 c.2).eval β (n * Real.pi / (2 * P)) =
      meridionalRowForm (fun c l ↦ m c l * R c l) (fun c l ↦ m c l * Q c l)
          (fun c l ↦ m' c l * R' c l) (fun c l ↦ m' c l * Q' c l) +
        swirlRowForm (fun c l ↦ m c l * R c l) (fun c l ↦ m c l * Q c l)
          (fun c l ↦ m' c l * R' c l) (fun c l ↦ m' c l * Q' c l) := by
  have e : ∀ n : Fin (P + 1), quarterSinWeight P n * ∑ c : Fin 3 × Fin 3,
      (W c.1 c.2).eval β (n * Real.pi / (2 * P)) *
        (W' c.1 c.2).eval β (n * Real.pi / (2 * P)) =
      quarterSinWeight P n * meridionalPairing L (fun c l ↦ m c l * R c l)
          (fun c l ↦ m c l * Q c l) (fun c l ↦ m' c l * R' c l) (fun c l ↦ m' c l * Q' c l)
          (n * Real.pi / (2 * P)) +
        quarterSinWeight P n * swirlPairing L (fun c l ↦ m c l * R c l)
          (fun c l ↦ m c l * Q c l) (fun c l ↦ m' c l * R' c l) (fun c l ↦ m' c l * Q' c l)
          (n * Real.pi / (2 * P)) := fun n ↦ by
    rw [GradientColumnForms.sum_eval_mul_eval hF hF', mul_add]
  rw [sum_congr rfl fun n _ ↦ e n, sum_add_distrib,
    sum_quarterSinWeight_mul_meridionalPairing hP hLP,
    sum_quarterSinWeight_mul_swirlPairing hP hLP]

/-! ### The masks of the two parts -/

/-- **The masks of the two parts drop out of the meridional row form**: for all rows, the sum
over the two parts of `meridionalRowForm` of the rows with the mask of the part is
`meridionalRowForm` of the rows. The masks of the radial and of the polar component of a part
are equal, a term has two masks of one column, and each column belongs to exactly one part. -/
theorem sum_meridionalRowForm_partMask (R Q R' Q' : Fin 3 → Fin L → ℝ) :
    ∑ i : Fin 2, meridionalRowForm (fun c l ↦ partMask i c l * R c l)
        (fun c l ↦ partMask i c l * Q c l) (fun c l ↦ partMask i c l * R' c l)
        (fun c l ↦ partMask i c l * Q' c l) =
      meridionalRowForm R Q R' Q' := by
  have h1 : ∀ (i : Fin 2) (l : ℕ), partMask i 1 l = partMask i 0 l := fun _ _ ↦ rfl
  have hi : ∀ i : Fin 2, meridionalRowForm (fun c l ↦ partMask i c l * R c l)
      (fun c l ↦ partMask i c l * Q c l) (fun c l ↦ partMask i c l * R' c l)
      (fun c l ↦ partMask i c l * Q' c l) =
      ∑ l : Fin L, partMask i 0 l * partMask i 0 l *
        ((R 0 l * R' 0 l + angularEigenvalue l * (R 1 l * R' 1 l) +
          (angularEigenvalue l + 2) * (Q 0 l * Q' 0 l) +
          2 * angularEigenvalue l * (Q 0 l * Q' 1 l + Q 1 l * Q' 0 l) +
          angularEigenvalue l ^ 2 * (Q 1 l * Q' 1 l)) / (4 * (l : ℝ) + 3)) := fun i ↦ by
    rw [meridionalRowForm]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [h1 i l]
    ring
  rw [sum_congr rfl fun i _ ↦ hi i, sum_comm, meridionalRowForm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← sum_mul, sum_partMask_mul_partMask 0 (Or.inr rfl), one_mul]

/-- **The masks of the two parts drop out of the swirl row form**: for all rows, the sum over
the two parts of `swirlRowForm` of the rows with the mask of the part is `swirlRowForm` of the
rows. All columns of the swirl belong to the second part. -/
theorem sum_swirlRowForm_partMask (R Q R' Q' : Fin 3 → Fin L → ℝ) :
    ∑ i : Fin 2, swirlRowForm (fun c l ↦ partMask i c l * R c l)
        (fun c l ↦ partMask i c l * Q c l) (fun c l ↦ partMask i c l * R' c l)
        (fun c l ↦ partMask i c l * Q' c l) =
      swirlRowForm R Q R' Q' := by
  have hi : ∀ i : Fin 2, swirlRowForm (fun c l ↦ partMask i c l * R c l)
      (fun c l ↦ partMask i c l * Q c l) (fun c l ↦ partMask i c l * R' c l)
      (fun c l ↦ partMask i c l * Q' c l) =
      ∑ l : Fin L, ∑ k : Fin L, partMask i 2 l * partMask i 2 k *
        (R 2 l * R' 2 k * angularGram 2 l k + Q 2 l * Q' 2 k * swirlGradientGram l k) :=
    fun i ↦ by
      rw [swirlRowForm]
      exact sum_congr rfl fun l _ ↦ sum_congr rfl fun k _ ↦ by ring
  rw [sum_congr rfl fun i _ ↦ hi i, sum_comm, swirlRowForm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_mul, sum_partMask_mul_partMask 2 (Or.inl rfl), one_mul]

/-! ### The meridional row form under the divergence overwrite -/

/-- **The meridional row form with three terms.** For rows with `μ_l q_1(l) = -(r_0(l) +
2 q_0(l))` in every column, as the divergence overwrite gives, and the same for the second
row, `meridionalRowForm = ∑_l (2 r_0 r_0' + μ_l r_1 r_1' + (μ_l - 2) q_0 q_0') / (4l+3)`. The
terms with `q_1` are replaced column by column. -/
theorem meridionalRowForm_eq_of_divergence (r q r' q' : Fin 3 → Fin L → ℝ)
    (h : ∀ l : Fin L, angularEigenvalue l * q 1 l = -(r 0 l + 2 * q 0 l))
    (h' : ∀ l : Fin L, angularEigenvalue l * q' 1 l = -(r' 0 l + 2 * q' 0 l)) :
    meridionalRowForm r q r' q' =
      ∑ l : Fin L, (2 * (r 0 l * r' 0 l) + angularEigenvalue l * (r 1 l * r' 1 l) +
        (angularEigenvalue l - 2) * (q 0 l * q' 0 l)) / (4 * (l : ℝ) + 3) := by
  rw [meridionalRowForm]
  refine sum_congr rfl fun l _ ↦ ?_
  linear_combination ((angularEigenvalue l * q' 1 l + 2 * q' 0 l) / (4 * (l : ℝ) + 3)) * h l -
    (r 0 l / (4 * (l : ℝ) + 3)) * h' l

namespace CandidateCoefficients

variable {M : ℕ} (B B' : CandidateCoefficients M L)

/-! ### The row form of two stored odd fields -/

/-- The row form of the gradients of two stored odd fields at the angle `β`: with
`rr = gradRadialRow 0`, `θr = gradRadialRow 1`, `φr = gradRadialRow 2`, `qa = gradQuotientRow 0`,
`qb = gradQuotientRow 1`, `qc = gradQuotientRow 2` at the column `l` and primes for the second
field, `∑_l (rr rr' + μ_l θr θr' + (μ_l + 2) qa qa' + 2 μ_l (qa qb' + qb qa') +
μ_l² qb qb') / (4l+3)` plus the swirl sum
`∑_l ∑_k (φr_l φr'_k angularGram 2 l k + qc_l qc'_k swirlGradientGram l k)`. -/
def gradientRowForm (β : ℝ) : ℝ :=
  meridionalRowForm (fun c l ↦ B.gradRadialRow c l β) (fun c l ↦ B.gradQuotientRow c l β)
      (fun c l ↦ B'.gradRadialRow c l β) (fun c l ↦ B'.gradQuotientRow c l β) +
    swirlRowForm (fun c l ↦ B.gradRadialRow c l β) (fun c l ↦ B.gradQuotientRow c l β)
      (fun c l ↦ B'.gradRadialRow c l β) (fun c l ↦ B'.gradQuotientRow c l β)

/-- **The sine rule on the eighteen products of the weighted derivative tables of two stored
odd fields is the row form**, for every `β` and every `P > 0` with `2L ≤ P`: the sum over the
nodes `n π/(2P)` of the sine weight times `∑_p W_p W'_p` over the eighteen tables of the two
parts is `gradientRowForm B B' β`. Each part has the column forms with its mask
(`partGradientColumnForms`), and the masks drop out. -/
theorem sum_quarterSinWeight_mul_sum_partWeightedGradientTrig_mul {P : ℕ} (hP : 0 < P)
    (hLP : 2 * L ≤ P) (β : ℝ) :
    ∑ n : Fin (P + 1), quarterSinWeight P n * ∑ p : Fin 2 × (Fin 3 × Fin 3),
        (B.partWeightedGradientTrig p).eval β (n * Real.pi / (2 * P)) *
          (B'.partWeightedGradientTrig p).eval β (n * Real.pi / (2 * P)) =
      B.gradientRowForm B' β := by
  have hi : ∀ i : Fin 2, ∑ n : Fin (P + 1), quarterSinWeight P n * ∑ c : Fin 3 × Fin 3,
      (B.partWeightedGradientTrig (i, c)).eval β (n * Real.pi / (2 * P)) *
        (B'.partWeightedGradientTrig (i, c)).eval β (n * Real.pi / (2 * P)) =
      meridionalRowForm (fun c l ↦ partMask i c l * B.gradRadialRow c l β)
          (fun c l ↦ partMask i c l * B.gradQuotientRow c l β)
          (fun c l ↦ partMask i c l * B'.gradRadialRow c l β)
          (fun c l ↦ partMask i c l * B'.gradQuotientRow c l β) +
        swirlRowForm (fun c l ↦ partMask i c l * B.gradRadialRow c l β)
          (fun c l ↦ partMask i c l * B.gradQuotientRow c l β)
          (fun c l ↦ partMask i c l * B'.gradRadialRow c l β)
          (fun c l ↦ partMask i c l * B'.gradQuotientRow c l β) := fun i ↦ by
    have h := GradientColumnForms.sum_quarterSinWeight_mul_sum_eval_mul
      (fun t ↦ B.partGradientColumnForms i β t) (fun t ↦ B'.partGradientColumnForms i β t)
      hP hLP
    exact h
  have hsum : ∀ n : Fin (P + 1), quarterSinWeight P n * ∑ p : Fin 2 × (Fin 3 × Fin 3),
      (B.partWeightedGradientTrig p).eval β (n * Real.pi / (2 * P)) *
        (B'.partWeightedGradientTrig p).eval β (n * Real.pi / (2 * P)) =
      ∑ i : Fin 2, quarterSinWeight P n * ∑ c : Fin 3 × Fin 3,
        (B.partWeightedGradientTrig (i, c)).eval β (n * Real.pi / (2 * P)) *
          (B'.partWeightedGradientTrig (i, c)).eval β (n * Real.pi / (2 * P)) := fun n ↦ by
    rw [Fintype.sum_prod_type, mul_sum]
  have hm := sum_meridionalRowForm_partMask (fun c l ↦ B.gradRadialRow c l β)
    (fun c l ↦ B.gradQuotientRow c l β) (fun c l ↦ B'.gradRadialRow c l β)
    (fun c l ↦ B'.gradQuotientRow c l β)
  have hw := sum_swirlRowForm_partMask (fun c l ↦ B.gradRadialRow c l β)
    (fun c l ↦ B.gradQuotientRow c l β) (fun c l ↦ B'.gradRadialRow c l β)
    (fun c l ↦ B'.gradQuotientRow c l β)
  rw [sum_congr rfl fun n _ ↦ hsum n, sum_comm, sum_congr rfl fun i _ ↦ hi i, sum_add_distrib,
    hm, hw, gradientRowForm]

/-- **The gradient pairing of two stored odd fields is a sum of row forms.** For stored odd
fields `B`, `B'` with the same positive scale `s` and every `N` with `2M + 6 < 2N`,
`∫ ∑_k ⟨∂_k v, ∂_k v'⟩ = 4π s³ ∑_a τ_a gradientRowForm B B' (a π/(2N))` with the weights
`τ = quarterTrapezoidWeight N` of the trapezoid rule on `[0, π/2]`. It is
`integral_sum_inner_fderiv_pair_eq_nodes` with `2L + 1` intervals in `θ`, where the sum over
the nodes in `θ` is the row form. No remainder, and no number of nodes in `θ` is left. -/
theorem integral_sum_inner_fderiv_eq_rowForm (hs : 0 < B.scale) (hss : B'.scale = B.scale)
    {N : ℕ} (hN : 2 * M + 3 + 3 < 2 * N) :
    ∫ x, ∑ k : Fin 3, ⟪fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ B'.cartesianVelocity x (EuclideanSpace.single k 1)⟫ =
      4 * Real.pi * B.scale ^ 3 * ∑ a : Fin (N + 1),
        quarterTrapezoidWeight N a * B.gradientRowForm B' (a * Real.pi / (2 * N)) := by
  rw [B.integral_sum_inner_fderiv_pair_eq_nodes B' hs hss hN (P := 2 * L + 1) le_rfl]
  refine congrArg _ (sum_congr rfl fun a _ ↦ ?_)
  rw [← B.sum_quarterSinWeight_mul_sum_partWeightedGradientTrig_mul B' (P := 2 * L + 1)
    (by omega) (by omega), mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [B.sum_partWeightedGradientTrig_mul B', mul_assoc]

/-! ### The form a program evaluates -/

/-- **The divergence overwrite in the row numbers**: for every stored odd field, every column
and every `β`, `μ_l gradQuotientRow 1 l β = -(gradRadialRow 0 l β + 2 gradQuotientRow 0 l β)`.
It is `gradRadialRow_zero_eq`. -/
theorem angularEigenvalue_mul_gradQuotientRow_one (l : Fin L) (β : ℝ) :
    angularEigenvalue l * B.gradQuotientRow 1 l β =
      -(B.gradRadialRow 0 l β + 2 * B.gradQuotientRow 0 l β) := by
  rw [B.gradRadialRow_zero_eq l β, gradQuotientRow, gradQuotientRow]
  ring

/-- **The row form with three meridional terms**, for all stored odd fields `B`, `B'` and every
`β`: `gradientRowForm B B' β = ∑_l (2 rr rr' + μ_l θr θr' + (μ_l - 2) qa qa') / (4l+3)` plus the
swirl row form. The numbers `gradQuotientRow 1` of the polar component are not needed. -/
theorem gradientRowForm_eq (β : ℝ) :
    B.gradientRowForm B' β =
      ∑ l : Fin L, (2 * (B.gradRadialRow 0 l β * B'.gradRadialRow 0 l β) +
          angularEigenvalue l * (B.gradRadialRow 1 l β * B'.gradRadialRow 1 l β) +
          (angularEigenvalue l - 2) * (B.gradQuotientRow 0 l β * B'.gradQuotientRow 0 l β)) /
          (4 * (l : ℝ) + 3) +
        swirlRowForm (fun c l ↦ B.gradRadialRow c l β) (fun c l ↦ B.gradQuotientRow c l β)
          (fun c l ↦ B'.gradRadialRow c l β) (fun c l ↦ B'.gradQuotientRow c l β) := by
  rw [gradientRowForm, meridionalRowForm_eq_of_divergence (fun c l ↦ B.gradRadialRow c l β)
    (fun c l ↦ B.gradQuotientRow c l β) (fun c l ↦ B'.gradRadialRow c l β)
    (fun c l ↦ B'.gradQuotientRow c l β)
    (fun l ↦ B.angularEigenvalue_mul_gradQuotientRow_one l β)
    (fun l ↦ B'.angularEigenvalue_mul_gradQuotientRow_one l β)]

end CandidateCoefficients

end NavierStokes.SpectralProfile.Eigenpair
