/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.EntryIntegral
public import NavierStokes.Nonuniqueness.Ball.QGram.GramIntegrand
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.FrameOperatorGram
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The Gram matrix of the fields `Q ψ` on the ball as a radial integral, for any expansion

## Motivation

The bounds (4.84), (4.79), (4.80), (4.83) and (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, p. 43) rest on the Gram matrix `∫_Ω ⟪Q ψ̄_j, Q ψ̄_k⟫` of the fields
`q_j = λ̄_j⁻¹ Q ψ̄_j` on the ball `Ω = B(0, 32)`. Which one-dimensional integrals does an entry
consist of, for a `Q` given by a trigonometric expansion of its six frame entries and two finite
combinations of ball modes?

## The idea

A combination of ball modes has the frame coefficients `cⱼ(r, θ) = ∑ₐ wₐ Rₐⱼ(r) Sₐⱼ(θ)` on the
meridian, and `Q` acts on them as its matrix. The pairing `⟪Q ψ, Q ψ'⟫` is invariant under the
rotations about the axis, so the ball integral is `2π` times the integral over `(r, θ)`:

`∫_{B(0,R₀)} ⟪Q ψ, Q ψ'⟫ = 2π ∫₀^{R₀} r² (∫₀^π ∑ᵢ (∑ⱼ Qᵢⱼ cⱼ) (∑ₖ Qᵢₖ c'ₖ) sin θ dθ) dr`.

The inner integral is the angular pairing at the radius `r`. Inside the ball the matrix is its
expansion without the cutoff, which is smooth on the whole line, and the radial integrand is
defined with it. Each row of `Q c` is a finite sum of products of a function of `r` and a
function of `θ`, so the angular pairing is a finite sum of radial factors times constant angular
integrals, and the radial integrand is smooth. The angular integrals are bounded by the norms of
the angular factors of the modes, because the angular functions of `Q` are cosines and sines.

## Main results

* `Expansion.smoothMatrix`, `Expansion.matrix_eq_smoothMatrix` (scope: all expansions, all
  radii): the matrix without the cutoff.
* `Expansion.gramAngularPairing`, `Expansion.gramRadialFunction` (scope: all expansions, all
  frame coefficients): the angular pairing at a radius and the radial integrand.
* `Expansion.integral_ball_inner_operator_operator_eq_radial` (scope: all expansions with radial
  Dirichlet families, all radii `R₀ > 0`, all continuous equivariant fields with frame
  coefficients on the meridian): `∫_{B(0,R₀)} ⟪Q u, Q v⟫ = 2π ∫₀^{R₀} gramRadialFunction`.
* `Expansion.integral_ball_gram_combination_eq` (scope: all such expansions, all pairs of finite
  combinations of Bessel fields of the ball of radius `32`): the same for combinations.
* `Expansion.gramRadialFunction_combination_eq`, `Expansion.contDiff_gramRadialFunction_combination`
  (scope: all expansions, all pairs of finite combinations): the separated form, and smoothness
  on the whole line.
* `Expansion.abs_gramAngularIntegral_le` (scope: all expansions, all terms): an angular integral
  of two terms is at most the product of the norms of the two angular factors of the modes.
* `Expansion.gramAngularPairing_node_eq` (scope: all expansions): at the radius `32 u / v` the
  entries are evaluated at `u π / (2 v)`.
* `Expansion.ofMarch_smoothMatrix`, `Expansion.ofMarch_gramRadialFunction` (scope: all coefficient
  structures of level 8): level 8's integrand
  is the case of the March expansion, and an `example` derives level 8's
  `integral_ball_gram_combination_eq`.

## Relations

The ball integral is `integral_ball_inner_frameOperator_frameOperator_eq_frame` of the
namespace `PDE.CoordinateSystems.Spherical` (staged). The combinations and their frame
coefficients are level 8's `combinationFrame`,
`combination_point_eq_frame`, `isEquivariantUnderAxisRotation_combination`,
`continuous_combination` (`NavierStokes/Nonuniqueness/Ball/QGram/GramIntegrand.lean`), and so are
`integral_sum_mul_sum_mul_sin`, `abs_integral_mul_mul_sin_le` and `angularNormSq`. The expansion
and its operator are those of `Compensation/Expansion.lean`. Level 8 proves the same statements
for its own coefficient structure (`gramRadialFunction`, `integral_ball_gram_combination_eq`,
`gramRadialFunction_combination_eq`, `abs_gramAngularIntegral_le`); the proofs here are level
8's with the modes `TrigFamily.mode` of the expansion in the place of the fixed modes.
`Forcing/GramRemainder.lean` bounds the derivatives of the radial integrand and applies the
radial rule.

## What stays open

The values of the angular pairing at the nodes are not computed here. The fields `ψ̄_j` of the
November data are classes of `L²(Ω)`; that they agree almost everywhere on `Ω` with combinations
of Bessel fields is `November.psiEven_ae`, `psiOdd_ae` (`Forcing/NovemberFieldRows.lean`), not
used here.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): (4.22), p. 33; Section 4.5.1, p. 43;
  Section 6.1, pp. 60-61.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical PDE.Fluid.Stokes.Ball
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Ball (compensationSlot symmetricMatrixFromSix_apply
  basisFrameRadial basisFrameAngular BasisParameters contDiff_basisFrameRadial
  continuous_basisFrameAngular combinationFrame combination_point_eq_frame
  isEquivariantUnderAxisRotation_combination continuous_combination
  integral_sum_mul_sum_mul_sin abs_integral_mul_mul_sin_le angularNormSq gramMatrix)
open scoped RealInnerProductSpace ContDiff

namespace NavierStokes.Nonuniqueness.Exact.Expansion

variable {M L : ℕ} (Q : Expansion M L)

/-! ### The matrix without the cutoff and the radial integrand -/

/-- The matrix of the six entries in the spherical frame without the cutoff at the radius `R₀`:
its entries are the finite expansions at `π r / (2 R₀)` for every `r`. -/
def smoothMatrix (R₀ r θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  symmetricMatrixFromSix fun slot ↦ Q.normalizedEntry slot (π * r / (2 * R₀)) θ

/-- Inside the closed ball of radius `R₀` the matrix of the expansion is the matrix without the
cutoff. -/
theorem matrix_eq_smoothMatrix {R₀ r : ℝ} (hr : r ≤ R₀) (θ : ℝ) :
    Q.matrix R₀ r θ = Q.smoothMatrix R₀ r θ := by
  simp only [matrix, entry, hr, ↓reduceIte, smoothMatrix]

/-- The angular pairing `∫₀^π ∑ᵢ (∑ⱼ Sᵢⱼ cⱼ) (∑ₖ Sᵢₖ dₖ) sin θ dθ` at the radius `r` of two
fields with frame coefficients `c`, `d` on the meridian, for the matrix `S` without the
cutoff. -/
def gramAngularPairing (R₀ : ℝ) (c d : ℝ → ℝ → Fin 3 → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, (∑ i, (∑ j, Q.smoothMatrix R₀ r θ i j * c r θ j) *
    (∑ k, Q.smoothMatrix R₀ r θ i k * d r θ k)) * sin θ

/-- The radial integrand of the pairing `⟪Q u, Q v⟫` of two fields with frame coefficients `c`,
`d` on the meridian: `r²` times the angular pairing at `r`. -/
def gramRadialFunction (R₀ : ℝ) (c d : ℝ → ℝ → Fin 3 → ℝ) (r : ℝ) : ℝ :=
  r ^ 2 * Q.gramAngularPairing R₀ c d r

/-- **The angular pairing at a rational node.** At the radius `32 u / v` the entries of the
matrix are evaluated at `u π / (2 v)`. The identity holds for `v = 0` too, with the conventions
of the division. -/
theorem gramAngularPairing_node_eq {u v : ℕ} (c d : ℝ → ℝ → Fin 3 → ℝ) :
    Q.gramAngularPairing 32 c d (32 * u / v) =
      ∫ θ in (0 : ℝ)..π,
        (∑ i, (∑ j, Q.normalizedEntry (compensationSlot i j) (u * π / (2 * v)) θ *
            c (32 * u / v) θ j) *
          (∑ k, Q.normalizedEntry (compensationSlot i k) (u * π / (2 * v)) θ *
            d (32 * u / v) θ k)) * sin θ := by
  have ht : π * (32 * u / v) / (2 * 32) = u * π / (2 * v) := by ring
  unfold gramAngularPairing smoothMatrix
  simp only [symmetricMatrixFromSix_apply, ht]

/-! ### The ball integral -/

/-- For an expansion with radial Dirichlet families and `R₀ > 0`, the pairing `⟪Q u, Q v⟫` of the
images of two continuous fields is integrable on every ball. -/
theorem integrableOn_inner_operator_operator (h : Q.RadialDirichlet) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {u v : ℝ^3 → ℝ^3} (hu : Continuous u) (hv : Continuous v) (R : ℝ) :
    IntegrableOn (fun x ↦ ⟪Q.operator R₀ x (u x), Q.operator R₀ x (v x)⟫) (ball 0 R) := by
  obtain ⟨Cu, hCu⟩ := (isCompact_closedBall (0 : ℝ^3) R).exists_bound_of_continuousOn
    hu.continuousOn
  obtain ⟨Cv, hCv⟩ := (isCompact_closedBall (0 : ℝ^3) R).exists_bound_of_continuousOn
    hv.continuousOn
  have happly {w : ℝ^3 → ℝ^3} (hw : Continuous w) :
      Measurable fun x ↦ Q.operator R₀ x (w x) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp
      ((Q.measurable_operator h hR₀).prodMk hw.measurable)
  have hbound {w : ℝ^3 → ℝ^3} {C : ℝ} (hC : ∀ x ∈ closedBall (0 : ℝ^3) R, ‖w x‖ ≤ C) (x : ℝ^3)
      (hx : x ∈ closedBall (0 : ℝ^3) R) : ‖Q.operator R₀ x (w x)‖ ≤ Q.operatorBudget * C :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (Q.norm_operator_le R₀ x)
      (hC x hx) (norm_nonneg _) ((norm_nonneg _).trans (Q.norm_operator_le R₀ x)))
  refine Measure.integrableOn_of_bounded
    (M := (Q.operatorBudget * Cu) * (Q.operatorBudget * Cv)) measure_ball_lt_top.ne
    (Measurable.inner (happly hu) (happly hv)).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_
  have hx' : x ∈ closedBall (0 : ℝ^3) R := ball_subset_closedBall hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hbound hCu x hx') (hbound hCv x hx')
    (norm_nonneg _) ((norm_nonneg _).trans (hbound hCu x hx')))

/-- **The Gram pairing of two fields as a radial integral.** For an expansion with radial
Dirichlet families on the ball of radius `R₀ > 0`, and two continuous fields `u`, `v` that are
equivariant under the rotations about the axis and have the frame coefficients `c`, `d` on the
meridian half-disc,

`∫_{B(0,R₀)} ⟪Q u, Q v⟫ = 2π ∫₀^{R₀} gramRadialFunction(r) dr`.

The pairing is invariant under the rotations, and inside the ball the matrix is its expansion
without the cutoff. -/
theorem integral_ball_inner_operator_operator_eq_radial (h : Q.RadialDirichlet) {R₀ : ℝ}
    (hR₀ : 0 < R₀) {u v : ℝ^3 → ℝ^3} (hu : IsEquivariantUnderAxisRotation u)
    (hv : IsEquivariantUnderAxisRotation v) (hu' : Continuous u) (hv' : Continuous v)
    (c d : ℝ → ℝ → Fin 3 → ℝ)
    (hc : ∀ r ∈ Ioo 0 R₀, ∀ θ ∈ Ioo 0 π, u (point r θ 0) = ∑ i, c r θ i • frame θ 0 i)
    (hd : ∀ r ∈ Ioo 0 R₀, ∀ θ ∈ Ioo 0 π, v (point r θ 0) = ∑ i, d r θ i • frame θ 0 i) :
    ∫ x in ball (0 : ℝ^3) R₀, ⟪Q.operator R₀ x (u x), Q.operator R₀ x (v x)⟫ =
      2 * π * ∫ r in (0 : ℝ)..R₀, Q.gramRadialFunction R₀ c d r := by
  refine (integral_ball_inner_frameOperator_frameOperator_eq_frame (Q.matrix R₀) (Q.matrix R₀)
    hR₀.le hu hv (Q.integrableOn_inner_operator_operator h hR₀ hu' hv' R₀) c d hc hd).trans ?_
  congr 1
  refine intervalIntegral_congr_Ioo hR₀.le fun r hr ↦ ?_
  simp only [gramRadialFunction, gramAngularPairing, Q.matrix_eq_smoothMatrix hr.2.le]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The Gram entries as radial integrals.** For an expansion with radial Dirichlet families
and two finite combinations of Bessel fields of the ball of radius `32`,

`∫_{B(0,32)} ⟪Q ψ, Q ψ'⟫ = 2π ∫₀³² gramRadialFunction(r) dr`

with the frame coefficients `combinationFrame` of the two combinations. -/
theorem integral_ball_gram_combination_eq (h : Q.RadialDirichlet) {k : ι → ModeKind}
    {l : ι → ℕ} {α : ι → ℝ} (hP : ∀ a, BasisParameters (k a) (l a) (α a)) (w : ι → ℝ)
    {k' : κ → ModeKind} {l' : κ → ℕ} {α' : κ → ℝ}
    (hP' : ∀ b, BasisParameters (k' b) (l' b) (α' b)) (w' : κ → ℝ) :
    ∫ x in ball (0 : ℝ^3) 32,
      ⟪Q.operator 32 x (∑ a, w a • besselBasis 32 (k a) (l a) (α a) x),
        Q.operator 32 x (∑ b, w' b • besselBasis 32 (k' b) (l' b) (α' b) x)⟫ =
      2 * π * ∫ r in (0 : ℝ)..32,
        Q.gramRadialFunction 32 (combinationFrame k l α w) (combinationFrame k' l' α' w') r :=
  Q.integral_ball_inner_operator_operator_eq_radial h (by norm_num)
    (isEquivariantUnderAxisRotation_combination k l α w)
    (isEquivariantUnderAxisRotation_combination k' l' α' w')
    (continuous_combination k l α w) (continuous_combination k' l' α' w')
    (combinationFrame k l α w) (combinationFrame k' l' α' w')
    (fun r hr θ _ ↦ combination_point_eq_frame hP w hr.1.ne' θ)
    (fun r hr θ _ ↦ combination_point_eq_frame hP' w' hr.1.ne' θ)

/-! ### Separation of the angular pairing -/

/-- The radial factor `wₐ qₘₙ Rₐⱼ(r) fₘ(π r / 64)` of the term `p = (m, j, a, n)` of row `i` of
`Q c`, with the entry at row `i`, column `j` and its radial family `f`. -/
def gramRadialTerm (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (i : Fin 3)
    (p : Fin M × Fin 3 × ι × Fin L) (r : ℝ) : ℝ :=
  w p.2.2.1 * Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2 *
    (basisFrameRadial 32 (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) r p.2.1 *
      (Q.radial (compensationSlot i p.2.1)).mode p.1 (π * r / (2 * 32)))

/-- The angular factor `Sₐⱼ(θ) gₙ(θ)` of the term `p = (m, j, a, n)` of row `i` of `Q c`, with
the angular family `g` of the entry at row `i`, column `j`. -/
def gramAngularTerm (k : ι → ModeKind) (l : ι → ℕ) (i : Fin 3)
    (p : Fin M × Fin 3 × ι × Fin L) (θ : ℝ) : ℝ :=
  basisFrameAngular (k p.2.2.1) (l p.2.2.1) θ p.2.1 *
    (Q.angular (compensationSlot i p.2.1)).mode p.2.2.2 θ

/-- The angular integral `∫₀^π Sₐⱼ gₙ S'_bₖ gₙ' sin θ dθ` of the terms `p`, `p'` of row `i`. -/
def gramAngularIntegral (k : ι → ModeKind) (l : ι → ℕ) (k' : κ → ModeKind) (l' : κ → ℕ)
    (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L) (p' : Fin M × Fin 3 × κ × Fin L) : ℝ :=
  ∫ θ in (0 : ℝ)..π, Q.gramAngularTerm k l i p θ * Q.gramAngularTerm k' l' i p' θ * sin θ

omit [Fintype ι] in
/-- The angular factors of the terms are continuous. -/
theorem continuous_gramAngularTerm (k : ι → ModeKind) (l : ι → ℕ) (i : Fin 3)
    (p : Fin M × Fin 3 × ι × Fin L) : Continuous (Q.gramAngularTerm k l i p) :=
  (continuous_basisFrameAngular _ _ _).mul ((Q.angular _).contDiff_mode _).continuous

omit [Fintype ι] in
/-- The radial factors of the terms are smooth. -/
theorem contDiff_gramRadialTerm (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (i : Fin 3)
    (p : Fin M × Fin 3 × ι × Fin L) : ContDiff ℝ ∞ (Q.gramRadialTerm k l α w i p) := by
  unfold gramRadialTerm
  exact contDiff_const.mul ((contDiff_basisFrameRadial _ _ _ _ _).mul
    (((Q.radial _).contDiff_mode _).comp (by fun_prop)))

/-- Row `i` of `Q c` for the frame coefficients of a combination, as a finite sum of radial
factors times angular factors. -/
theorem sum_smoothMatrix_mul_combinationFrame (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ)
    (i : Fin 3) (r θ : ℝ) :
    ∑ j, Q.smoothMatrix 32 r θ i j * combinationFrame k l α w r θ j =
      ∑ p : Fin M × Fin 3 × ι × Fin L,
        Q.gramRadialTerm k l α w i p r * Q.gramAngularTerm k l i p θ := by
  simp only [smoothMatrix, symmetricMatrixFromSix_apply, normalizedEntry,
    combinationFrame, Fintype.sum_prod_type, gramRadialTerm, gramAngularTerm, Finset.sum_mul,
    Finset.mul_sum]
  refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- **Separation of the Gram integrand.** The radial integrand of two combinations is
`r² ∑ᵢ ∑_{p, p'} uᵢₚ(r) vᵢₚ'(r) Iᵢₚₚ'` with the radial factors `gramRadialTerm` and the angular
integrals `gramAngularIntegral`. -/
theorem gramRadialFunction_combination_eq (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ)
    (k' : κ → ModeKind) (l' : κ → ℕ) (α' w' : κ → ℝ) (r : ℝ) :
    Q.gramRadialFunction 32 (combinationFrame k l α w) (combinationFrame k' l' α' w') r =
      r ^ 2 * ∑ i, ∑ p : Fin M × Fin 3 × ι × Fin L, ∑ p' : Fin M × Fin 3 × κ × Fin L,
        Q.gramRadialTerm k l α w i p r * Q.gramRadialTerm k' l' α' w' i p' r *
          Q.gramAngularIntegral k l k' l' i p p' := by
  unfold gramRadialFunction gramAngularPairing
  congr 1
  have hpt (θ : ℝ) : (∑ i, (∑ j, Q.smoothMatrix 32 r θ i j * combinationFrame k l α w r θ j) *
      (∑ j, Q.smoothMatrix 32 r θ i j * combinationFrame k' l' α' w' r θ j)) * sin θ =
      ∑ i, (∑ p : Fin M × Fin 3 × ι × Fin L,
        Q.gramRadialTerm k l α w i p r * Q.gramAngularTerm k l i p θ) *
        (∑ p' : Fin M × Fin 3 × κ × Fin L,
          Q.gramRadialTerm k' l' α' w' i p' r * Q.gramAngularTerm k' l' i p' θ) * sin θ := by
    rw [Finset.sum_mul]
    simp only [sum_smoothMatrix_mul_combinationFrame]
  have hc (i : Fin 3) : Continuous fun θ ↦ (∑ p : Fin M × Fin 3 × ι × Fin L,
      Q.gramRadialTerm k l α w i p r * Q.gramAngularTerm k l i p θ) *
        (∑ p' : Fin M × Fin 3 × κ × Fin L,
          Q.gramRadialTerm k' l' α' w' i p' r * Q.gramAngularTerm k' l' i p' θ) * sin θ :=
    ((continuous_finsetSum _ fun p _ ↦ (Q.continuous_gramAngularTerm k l i p).const_mul _).mul
      (continuous_finsetSum _ fun p _ ↦
        (Q.continuous_gramAngularTerm k' l' i p).const_mul _)).mul continuous_sin
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ,
    intervalIntegral.integral_finsetSum fun i _ ↦ (hc i).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun i _ ↦ integral_sum_mul_sum_mul_sin _ _ _ _
    (Q.continuous_gramAngularTerm k l i) (Q.continuous_gramAngularTerm k' l' i)

/-- **Smoothness.** The radial integrand of two combinations is smooth on the whole line. -/
theorem contDiff_gramRadialFunction_combination (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ)
    (k' : κ → ModeKind) (l' : κ → ℕ) (α' w' : κ → ℝ) :
    ContDiff ℝ ∞ (Q.gramRadialFunction 32 (combinationFrame k l α w)
      (combinationFrame k' l' α' w')) := by
  rw [show Q.gramRadialFunction 32 (combinationFrame k l α w) (combinationFrame k' l' α' w') = _
    from funext (Q.gramRadialFunction_combination_eq k l α w k' l' α' w')]
  exact (contDiff_id.pow 2).mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun p _ ↦
    ContDiff.sum fun p' _ ↦ ((Q.contDiff_gramRadialTerm k l α w i p).mul
      (Q.contDiff_gramRadialTerm k' l' α' w' i p')).mul contDiff_const)

/-! ### Bounds of the angular integrals -/

omit [Fintype ι] in
/-- The angular factors of the terms have at most the norms of the angular factors of the
modes, since the angular functions of the expansion are at most `1` in absolute value. -/
theorem integral_gramAngularTerm_sq_le (k : ι → ModeKind) (l : ι → ℕ) (i : Fin 3)
    (p : Fin M × Fin 3 × ι × Fin L) :
    ∫ θ in (0 : ℝ)..π, Q.gramAngularTerm k l i p θ ^ 2 * sin θ ≤
      angularNormSq (k p.2.2.1) (l p.2.2.1) p.2.1 := by
  have hA := continuous_basisFrameAngular (k p.2.2.1) (l p.2.2.1) p.2.1
  have i1 : IntervalIntegrable (fun θ ↦ Q.gramAngularTerm k l i p θ ^ 2 * sin θ) volume 0 π :=
    (((Q.continuous_gramAngularTerm k l i p).pow 2).mul continuous_sin).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ ↦ basisFrameAngular (k p.2.2.1) (l p.2.2.1) θ p.2.1 ^ 2 *
      sin θ) volume 0 π := ((hA.pow 2).mul continuous_sin).intervalIntegrable _ _
  refine intervalIntegral.integral_mono_on pi_pos.le i1 i2 fun θ hθ ↦ ?_
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hΘ : (Q.angular (compensationSlot i p.2.1)).mode p.2.2.2 θ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) ((Q.angular _).abs_mode_le_one _ _)
  unfold gramAngularTerm
  rw [mul_pow]
  calc basisFrameAngular (k p.2.2.1) (l p.2.2.1) θ p.2.1 ^ 2 *
        (Q.angular (compensationSlot i p.2.1)).mode p.2.2.2 θ ^ 2 * sin θ
      ≤ basisFrameAngular (k p.2.2.1) (l p.2.2.1) θ p.2.1 ^ 2 * 1 * sin θ := by gcongr
    _ = _ := by ring

omit [Fintype ι] [Fintype κ] in
/-- **The angular integrals of the terms are bounded by the norms of the angular factors** of
the modes in `L²(sin θ dθ)`, by the Cauchy-Schwarz inequality. -/
theorem abs_gramAngularIntegral_le (k : ι → ModeKind) (l : ι → ℕ) (k' : κ → ModeKind)
    (l' : κ → ℕ) (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L)
    (p' : Fin M × Fin 3 × κ × Fin L) :
    |Q.gramAngularIntegral k l k' l' i p p'| ≤
      √(angularNormSq (k p.2.2.1) (l p.2.2.1) p.2.1) *
        √(angularNormSq (k' p'.2.2.1) (l' p'.2.2.1) p'.2.1) :=
  (abs_integral_mul_mul_sin_le (Q.continuous_gramAngularTerm k l i p)
    (Q.continuous_gramAngularTerm k' l' i p')).trans
    (mul_le_mul (Real.sqrt_le_sqrt (Q.integral_gramAngularTerm_sq_le k l i p))
      (Real.sqrt_le_sqrt (Q.integral_gramAngularTerm_sq_le k' l' i p')) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))

/-! ### Level 8's Gram integrand is the case of the March expansion -/

/-- The matrix without the cutoff of the March expansion is level 8's `gramMatrix`. -/
theorem ofMarch_smoothMatrix (C : CompensationCoefficients M L) (r θ : ℝ) :
    (ofMarch C).smoothMatrix 32 r θ = gramMatrix C r θ := by
  simp only [smoothMatrix, gramMatrix, ofMarch_normalizedEntry,
    show π * r / (2 * 32) = π * r / 64 by ring]

/-- The radial integrand of the March expansion is level 8's `gramRadialFunction`. -/
theorem ofMarch_gramRadialFunction (C : CompensationCoefficients M L)
    (c d : ℝ → ℝ → Fin 3 → ℝ) (r : ℝ) :
    (ofMarch C).gramRadialFunction 32 c d r =
      NavierStokes.Nonuniqueness.Ball.gramRadialFunction C c d r := by
  simp only [gramRadialFunction, gramAngularPairing,
    NavierStokes.Nonuniqueness.Ball.gramRadialFunction, ofMarch_smoothMatrix]

/-- Level 8's `integral_ball_gram_combination_eq` is the case of the March expansion. The type
is that of level 8's theorem. -/
example : type_of% @NavierStokes.Nonuniqueness.Ball.integral_ball_gram_combination_eq := by
  intro ι κ _ _ M L C k l α hP w k' l' α' hP' w'
  have h := (ofMarch C).integral_ball_gram_combination_eq (radialDirichlet_ofMarch C) hP w
    hP' w'
  simpa only [ofMarch_operator, ofMarch_gramRadialFunction] using h

end NavierStokes.Nonuniqueness.Exact.Expansion
