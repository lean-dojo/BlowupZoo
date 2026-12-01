/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.BallRowExact
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallRadial
public import NavierStokes.Nonuniqueness.Exact.Forcing.NovemberAmplitude
public import NavierStokes.Nonuniqueness.Exact.Candidates.Inverse

/-!
# The integrand of a cross pair `⟨Q ψ, Φ⟩`: rotations, integrability, its value at a node

## Motivation

The bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 40 and
46) needs the cross matrix `X` of the pairings on the ball of radius `32` of the fields
`Q ψ̄_a`, for the 25 retained odd eigenfunctions `ψ̄_a`, with the 25 odd inverse fields `Φ_b`.
The node kernel gives, at a node of the radial rule, a number near an angular integral that is
written with the entries of `Q`, the frame components of `ψ̄_a` and the exact table of `Φ_b`
(`Forcing.nodeOut_cs_cross`). Is this the angular integral of the integrand `⟨Q ψ̄_a, Φ_b⟩` on
the sphere of the node? And does the integrand meet the two hypotheses of the rule of the
ball, invariance under the rotations about the axis and integrability?

## The idea

Take a field `ψ` that commutes with the rotations about the axis, an expansion `Q` and a field
`Φ` in the stored odd layout. The operator of `Q` is a matrix in the spherical frame, so `Q ψ`
commutes with the rotations off the axis. `Φ` commutes with them at every point. So the
pairing `⟨Q ψ, Φ⟩` is invariant. If `Q ψ` is square integrable on a set, the pairing is
integrable there, since `Φ` is square integrable on `ℝ³`; on a ball this holds for every
continuous `ψ`, because `Q` is bounded.

At a meridian point of radius `r ≤ R₀` where `ψ` has the frame components `f`, the frame
components of `Q ψ` are `∑_j E_kj f_j` with the entries `E` of the expansion at `π r / (2 R₀)`.
At a node `r = 32 u / v` the frame components of `Φ` are minus `2^σ` times its exact table. By
Parseval in the orthonormal frame the integrand at the point is minus the sum over `k` of
`(∑_j E_kj f_j)` times the exact table. The constant `2 (1 / √(2/π)) √(2π)` of the node kernel
is `2π`.

## Main results

* `Eigenpair.CandidateCoefficients.isEquivariantUnderAxisRotation_cartesianVelocity` (scope:
  all stored odd fields, all `M`, `L`): the field commutes with the rotations about the axis.
* `Expansion.inner_frame_operator_sum_frame` (all expansions, all radii `0 < r ≤ R₀`, all
  frame components `f`, all `0 < θ < π`): the frame components of the image of a frame vector.
* `Expansion.memLp_two_operator_apply` (all expansions with radial Dirichlet families, all
  continuous fields, all balls): `Q ψ` is square integrable on the ball.
* `Forcing.crossFun` (definition; all expansions, radii `R₀`, fields `ψ`, stored odd fields,
  scales `σ`): the integrand `⟨Q ψ, Φ⟩ / 2^σ`.
* `Forcing.isInvariantUnderAxisRotation_crossFun` (all expansions, all `ψ` that commute with
  the rotations, all stored odd fields): the integrand is invariant.
* `Forcing.integrableOn_crossFun` (all expansions, all `ψ` with `Q ψ` square integrable on the
  set, all stored odd fields of positive scale, all sets) and
  `Forcing.integrableOn_ball_crossFun_of_continuous` (all continuous `ψ`, all balls): the
  integrand is integrable.
* `Forcing.crossFun_point` (all expansions, all `0 < r ≤ R₀`, all `0 < θ < π`, all `ψ` with
  frame components `f` at the point, all stored odd fields): the integrand at a meridian
  point, the sum over the frame components of a component of `Q ψ` times a spherical
  component of the field.
* `Forcing.two_pi_mul_integral_crossFun_eq` (all expansions, all `ψ` with frame components `f`
  on the meridian of the node, all stored odd fields with 150 columns, all nodes
  `0 < u ≤ v`): `2π` times the angular integral of the integrand at `r = 32 u / v` is the
  integral of `nodeOut_cs_cross`.
* `November.isEquivariantUnderAxisRotation_oddPsiFun`, `continuous_oddPsiFun` (the 25
  retained odd eigenfunctions) and `two_pi_mul_integral_psiOdd_crossFun_eq` (these functions,
  all stored odd fields with 150 columns, all scales, all nodes of the rule with 40 panels):
  the node identity for the pair of `ψ̄_a` with a stored field.
* `November.oddCrossFun`, `oddCrossFun_eq` (one example): the integrand of the pair `(a, b)` of
  the cross matrix `X` is `crossFun` at the inverse field `Φ_b`.

## Relations

Uses `Forcing.isInvariantUnderAxisRotation_inner_of_off_axis` and
`Forcing.frameOperator_apply_axisRotation` (`Exact/InverseResidual/BallRadial.lean`),
`CandidateCoefficients.cartesianVelocity_axialRotation` and `memLp_two_cartesianVelocity`
(`Exact/Candidates/EigenpairRegularity.lean`), PDEAtlas's `frameOperator_point_frame` (staged),
`inner_eq_sum_frame`, `intervalIntegral_congr_Ioo`, `orthonormal_frame` and
`MeasureTheory.integrable_inner_of_memLp_two`, `Expansion.matrix_eq_smoothMatrix`
(`Exact/Forcing/GramIntegral.lean`), `Expansion.measurable_operator`, `norm_operator_le`
(`Exact/Compensation/Expansion.lean`), level 8's `isEquivariantUnderAxisRotation_combination`,
`continuous_combination` (`Ball/QGram/GramIntegrand.lean`) and `sqrt_two_pi_eq_psiScale`
(`Ball/QGram/EvenTableTarget.lean`), `oddPsiFun_eq` (`Exact/Forcing/NovemberAmplitude.lean`),
`oddPsiFun_point` (`Exact/Forcing/NovemberFieldRows.lean`),
`gramNode_spec`, `gramNode_bounds`, and `CandidateCoefficients.ballTableExact`,
`inner_frame_cartesianVelocity_point` (`Exact/OddFields/BallRowExact.lean`).
`November.inner_frame_Q_evenPsiFun` (`Exact/InverseResidual/BallTarget.lean`) is a case of
`Expansion.inner_frame_operator_sum_frame`; an `example` proves it. Level 8's twins for its own
data are `Determinant.isInvariantUnderAxisRotation_velCross` and `integrableOn_velCross`
(`Determinant/VelBallRule.lean`). The node theorem of a block of stored odd fields
(`November.crossBlock_node_cs`, `Exact/OddFields/BallBlockNode.lean`) uses
`two_pi_mul_integral_psiOdd_crossFun_eq` to rewrite the integral of `nodeOut_cs_cross`, and the
rule of the ball (`abs_integral_ball_sub_tabGramValue_le_of_radial`,
`Exact/Forcing/BallPairRule.lean`) takes the invariance and the integrability.
`Exact/Forcing/CrossRadial.lean` uses `crossFun_point` for the radial function.

## What stays open

Nothing in these statements. The radial function of the integrand and its smoothness are in
`Exact/Forcing/CrossRadial.lean`, the bounds of its derivatives in `CrossRadialBounds.lean`,
`CrossRadialField.lean` and `CrossRadialSums.lean`, and the constants of the radial rule for
the November data are the theorem `November.cross_rule_constants_of_rows`
(`Exact/Forcing/CrossRadialConstants.lean`).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Real
open PDE.Fluid.Stokes.Ball PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.SpectralProfile.Eigenpair
open scoped RealInnerProductSpace

namespace NavierStokes.SpectralProfile.Eigenpair

/-- **The field of a stored odd layout commutes with the rotations about the axis**, at every
point and for every coefficient array. It is `cartesianVelocity_axialRotation` in the form
`IsEquivariantUnderAxisRotation`, which the statements about pairings take. -/
theorem CandidateCoefficients.isEquivariantUnderAxisRotation_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) : IsEquivariantUnderAxisRotation B.cartesianVelocity := by
  intro φ x
  rw [← coe_axialRotation]
  exact B.cartesianVelocity_axialRotation φ x

end NavierStokes.SpectralProfile.Eigenpair

namespace NavierStokes.Nonuniqueness.Exact.Expansion

variable {M L : ℕ} (Q : Expansion M L)

/-- **The frame components of the image of a frame vector under the operator of an
expansion.** For `0 < r ≤ R₀` and `0 < θ < π`, component `k` of `Q` applied at `point r θ 0` to
the vector with frame components `f` is `∑_j E_kj(π r / (2 R₀), θ) f_j`, with the entries `E`
of the expansion. The operator acts on frame components by its matrix, and inside the ball the
matrix is the expansion without the cutoff. -/
theorem inner_frame_operator_sum_frame {R₀ r : ℝ} (hr0 : 0 < r) (hr : r ≤ R₀) (f : Fin 3 → ℝ)
    (k : Fin 3) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    ⟪frame θ 0 k, Q.operator R₀ (point r θ 0) (∑ j, f j • frame θ 0 j)⟫ =
      ∑ j, Q.normalizedEntry (compensationSlot k j) (π * r / (2 * R₀)) θ * f j := by
  have hQ : Q.operator R₀ (point r θ 0) = frameOperator (Q.matrix R₀) (point r θ 0) := rfl
  rw [hQ, frameOperator_point_frame _ hr0 hθ, (orthonormal_frame θ 0).inner_right_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Q.matrix_eq_smoothMatrix hr]
  simp only [Expansion.smoothMatrix, symmetricMatrixFromSix_apply]

/-- **The image of a continuous field under the operator of an expansion is square integrable
on every ball**, for an expansion with radial Dirichlet families and `R₀ > 0`: the operator is
measurable and bounded by `operatorBudget`, the field is bounded on the closed ball, and the
ball has finite measure. -/
theorem memLp_two_operator_apply (h : Q.RadialDirichlet) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {ψ : ℝ^3 → ℝ^3} (hψ : Continuous ψ) (R : ℝ) :
    MemLp (fun x ↦ Q.operator R₀ x (ψ x)) 2 (volume.restrict (ball (0 : ℝ^3) R)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ^3) R).exists_bound_of_continuousOn
    hψ.continuousOn
  have hmeas : Measurable fun x ↦ Q.operator R₀ x (ψ x) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp
      ((Q.measurable_operator h hR₀).prodMk hψ.measurable)
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℝ^3) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine MemLp.of_bound hmeas.aestronglyMeasurable (Q.operatorBudget * C) ?_
  refine (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (Q.norm_operator_le R₀ x)
    (hC x (ball_subset_closedBall hx)) (norm_nonneg _)
    ((norm_nonneg _).trans (Q.norm_operator_le R₀ x)))

end NavierStokes.Nonuniqueness.Exact.Expansion

namespace NavierStokes.Nonuniqueness.Exact.Forcing

variable {M L M' L' : ℕ}

/-- The constant of the node kernel for a field with modes and a field with a table:
`2 cψ √(2π) = 2π` for `cψ = 1 / √(2/π)`, since `√(2π) = 2 cψ`. This is level 8's
`sqrt_two_pi_eq_psiScale`, `√(2π) = 2 ψ_scale σ` with `ψ_scale = 1 / (σ √(2/π))`, after the
normalization `σ` cancels. -/
theorem two_mul_one_div_sqrt_mul_sqrt_two_pi : 2 * (1 / √(2 / π)) * √(2 * π) = 2 * π := by
  have h8 : √(2 * π) =
      2 * (1 / (eigenvectorNormalization * √(2 / π))) * eigenvectorNormalization :=
    sqrt_two_pi_eq_psiScale
  have hc : √(2 * π) = 2 * (1 / √(2 / π)) := by
    rw [h8, mul_assoc, one_div_mul_eq_div, ← div_div,
      div_self eigenvectorNormalization_pos.ne']
  rw [← hc]
  exact Real.mul_self_sqrt (by positivity)

/-- **The integrand of a cross pair**, over `2^σ`: the pairing `⟨Q ψ, Φ⟩` of the image of a
field `ψ` under the operator of an expansion `Q` on the ball of radius `R₀` with the Cartesian
field `Φ` of a stored odd layout `B`. -/
def crossFun (Q : Expansion M L) (R₀ : ℝ) (ψ : ℝ^3 → ℝ^3) (B : CandidateCoefficients M' L')
    (σ : ℕ) (x : ℝ^3) : ℝ :=
  ⟪Q.operator R₀ x (ψ x), B.cartesianVelocity x⟫ / 2 ^ σ

/-- **The integrand of a cross pair is invariant under the rotations about the axis**, for
every expansion, every field `ψ` that commutes with the rotations and every stored odd field.
`Q ψ` commutes with the rotations off the axis and `Φ` at every point, and on the axis a
rotation fixes the point. -/
theorem isInvariantUnderAxisRotation_crossFun (Q : Expansion M L) (R₀ : ℝ) {ψ : ℝ^3 → ℝ^3}
    (hψ : IsEquivariantUnderAxisRotation ψ) (B : CandidateCoefficients M' L') (σ : ℕ) :
    IsInvariantUnderAxisRotation (crossFun Q R₀ ψ B σ) := by
  intro φ x
  have h : ⟪Q.operator R₀ (axisRotation φ x) (ψ (axisRotation φ x)),
      B.cartesianVelocity (axisRotation φ x)⟫ =
        ⟪Q.operator R₀ x (ψ x), B.cartesianVelocity x⟫ :=
    isInvariantUnderAxisRotation_inner_of_off_axis (u := fun y ↦ Q.operator R₀ y (ψ y))
      (v := B.cartesianVelocity)
      (fun α _ hy ↦ frameOperator_apply_axisRotation (Q.matrix R₀) hψ α hy)
      (fun α y _ ↦ B.isEquivariantUnderAxisRotation_cartesianVelocity α y) φ x
  unfold crossFun
  rw [h]

/-- **The integrand of a cross pair is integrable on a set where `Q ψ` is square integrable**,
for every expansion and every stored odd field of positive scale: the stored field is square
integrable on `ℝ³`, and the pairing of two square integrable fields is integrable. -/
theorem integrableOn_crossFun (Q : Expansion M L) (R₀ : ℝ) {ψ : ℝ^3 → ℝ^3} {s : Set ℝ^3}
    (hψ : MemLp (fun x ↦ Q.operator R₀ x (ψ x)) 2 (volume.restrict s))
    (B : CandidateCoefficients M' L') (hB : 0 < B.scale) (σ : ℕ) :
    IntegrableOn (crossFun Q R₀ ψ B σ) s := by
  have h : Integrable (fun x ↦ ⟪Q.operator R₀ x (ψ x), B.cartesianVelocity x⟫ / 2 ^ σ)
      (volume.restrict s) :=
    (integrable_inner_of_memLp_two hψ
      ((B.memLp_two_cartesianVelocity hB).restrict s)).div_const _
  exact h

/-- **The integrand of a cross pair is integrable on every ball**, for an expansion with radial
Dirichlet families and `R₀ > 0`, every continuous field `ψ` (every combination of Bessel
fields) and every stored odd field of positive scale. It is `integrableOn_crossFun` with
`Expansion.memLp_two_operator_apply`. -/
theorem integrableOn_ball_crossFun_of_continuous (Q : Expansion M L) (h : Q.RadialDirichlet)
    {R₀ : ℝ} (hR₀ : 0 < R₀) {ψ : ℝ^3 → ℝ^3} (hψ : Continuous ψ)
    (B : CandidateCoefficients M' L') (hB : 0 < B.scale) (σ : ℕ) (R : ℝ) :
    IntegrableOn (crossFun Q R₀ ψ B σ) (ball (0 : ℝ^3) R) :=
  integrableOn_crossFun Q R₀ (Q.memLp_two_operator_apply h hR₀ hψ R) B hB σ

/-- **The integrand of a cross pair at a meridian point.** For `0 < r ≤ R₀` and `0 < θ < π`, if
`ψ` has the frame components `f` at `point r θ 0`, then `⟨Q ψ, Φ⟩ / 2^σ` at the point is the sum
over the frame components `i` of `∑_j E_ij(π r / (2 R₀), θ) f_j` times the spherical component
`i` of the stored field, over `2^σ`. It is Parseval in the frame with
`Expansion.inner_frame_operator_sum_frame` and `inner_frame_cartesianVelocity_point`. -/
theorem crossFun_point (Q : Expansion M L) {R₀ r : ℝ} (hr0 : 0 < r) (hr : r ≤ R₀)
    {ψ : ℝ^3 → ℝ^3} {f : Fin 3 → ℝ} (B : CandidateCoefficients M' L') (σ : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 π) (hψ : ψ (point r θ 0) = ∑ j, f j • frame θ 0 j) :
    crossFun Q R₀ ψ B σ (point r θ 0) =
      (∑ i, (∑ j, Q.normalizedEntry (compensationSlot i j) (π * r / (2 * R₀)) θ * f j) *
        B.sphericalVelocity r θ i) / 2 ^ σ := by
  have hk : ∀ i : Fin 3,
      ⟪frame θ 0 i, Q.operator R₀ (point r θ 0) (∑ j, f j • frame θ 0 j)⟫ *
          ⟪frame θ 0 i, B.cartesianVelocity (point r θ 0)⟫ =
        (∑ j, Q.normalizedEntry (compensationSlot i j) (π * r / (2 * R₀)) θ * f j) *
          B.sphericalVelocity r θ i := fun i ↦ by
    rw [Q.inner_frame_operator_sum_frame hr0 hr f i hθ,
      B.inner_frame_cartesianVelocity_point hr0 θ 0 i]
  unfold crossFun
  rw [inner_eq_sum_frame θ 0, hψ, Finset.sum_congr rfl fun i _ ↦ hk i]

/-- **The angular integral of the integrand at a node is the integral of the node kernel.**
Let `ψ` have the frame components `f θ` at the points `point (32 u / v) θ 0`, `0 < θ < π`, of
the meridian of a node with `0 < u ≤ v`. Then for every expansion `Q` on the ball of radius
`32` and every stored odd field `B` with 150 columns, `2π` times the integral over `[0, π]` of
the integrand against `sin θ` is `-2 (1 / √(2/π)) √(2π)` times the integral of
`∑_k (∑_j E_kj f_j) t_k sin θ`, with the entries `E` of `Q` at `u π / (2 v)` and the exact
table `t = B.ballTableExact σ u v`: the integral in the conclusion of `nodeOut_cs_cross`. At
each `θ` it is `crossFun_point`, and the exact table is minus the spherical component over
`2^σ` by its definition. -/
theorem two_pi_mul_integral_crossFun_eq (Q : Expansion M L) {ψ : ℝ^3 → ℝ^3}
    {f : ℝ → Fin 3 → ℝ} (B : CandidateCoefficients M' 150) (σ : ℕ) {u v : ℕ} (hu : 0 < u)
    (huv : u ≤ v)
    (hψ : ∀ θ ∈ Set.Ioo (0 : ℝ) π, ψ (point (32 * u / v) θ 0) = ∑ j, f θ j • frame θ 0 j) :
    2 * π * ∫ θ in (0 : ℝ)..π, crossFun Q 32 ψ B σ (point (32 * u / v) θ 0) * sin θ =
      -(2 * (1 / √(2 / π)) * √(2 * π) * ∫ θ in (0 : ℝ)..π,
        (∑ k, (∑ j, Q.normalizedEntry (compensationSlot k j) (u * π / (2 * v)) θ * f θ j) *
          B.ballTableExact σ u v k θ) * sin θ) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hr0 : (0 : ℝ) < 32 * u / v := by positivity
  have hr32 : (32 : ℝ) * u / v ≤ 32 := by
    rw [div_le_iff₀ hvR]
    have : (u : ℝ) ≤ v := by exact_mod_cast huv
    linarith
  have ht : π * (32 * (u : ℝ) / v) / (2 * 32) = u * π / (2 * v) := by ring
  have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      crossFun Q 32 ψ B σ (point (32 * u / v) θ 0) * sin θ =
        -((∑ k, (∑ j, Q.normalizedEntry (compensationSlot k j) (u * π / (2 * v)) θ * f θ j) *
          B.ballTableExact σ u v k θ) * sin θ) := by
    intro θ hθ
    have hsum : crossFun Q 32 ψ B σ (point (32 * u / v) θ 0) =
        -∑ k, (∑ j, Q.normalizedEntry (compensationSlot k j) (u * π / (2 * v)) θ * f θ j) *
          B.ballTableExact σ u v k θ := by
      rw [crossFun_point Q hr0 hr32 B σ hθ (hψ θ hθ), ht, Finset.sum_div,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [CandidateCoefficients.ballTableExact]
      ring
    rw [hsum, neg_mul]
  rw [two_mul_one_div_sqrt_mul_sqrt_two_pi, intervalIntegral_congr_Ioo pi_pos.le hpt,
    intervalIntegral.integral_neg, mul_neg]

end NavierStokes.Nonuniqueness.Exact.Forcing

namespace NavierStokes.Nonuniqueness.Exact.November

/-- **The integrand of the cross pair `(a, b)` of the November data**, over `2^σ`: the pairing
of `Q ψ̄_a`, with the smooth function `oddPsiFun a` of the retained odd eigenfunction, with the
raw odd inverse field `Φ_b`. The entry `X a b` of the cross matrix is its integral over the
ball of radius `32`, times `2^σ` and over the eigenvalue. -/
def oddCrossFun (σ : ℕ) (a b : Fin 25) (x : ℝ^3) : ℝ :=
  ⟪Q x (oddPsiFun a x), (rawInverseOdd b).cartesianVelocity x⟫ / 2 ^ σ

/-- The integrand of the November data is `Forcing.crossFun` for the November expansion on the
ball of radius `32`, the function `oddPsiFun a` and the stored field `rawInverseOdd b`. Both
sides are the same expression. -/
theorem oddCrossFun_eq (σ : ℕ) (a b : Fin 25) :
    oddCrossFun σ a b = crossFun compensation 32 (oddPsiFun a) (rawInverseOdd b) σ :=
  funext fun _ ↦ rfl

/-- The smooth function of a retained odd eigenfunction commutes with the rotations about the
axis: it is a combination of Bessel fields. The even twin is
`isEquivariantUnderAxisRotation_evenPsiFun`. -/
theorem isEquivariantUnderAxisRotation_oddPsiFun (a : Fin 25) :
    IsEquivariantUnderAxisRotation (oddPsiFun a) := by
  have h := isEquivariantUnderAxisRotation_combination (fun m : Fin 1260 ↦ (oddMode m).kind)
    (fun m ↦ (oddMode m).degree) oddRoot (fun m ↦ oddCoeff m a)
  intro ψ y
  rw [oddPsiFun_eq, oddPsiFun_eq]
  exact h ψ y

/-- The smooth function of a retained odd eigenfunction is continuous: it is a combination of
Bessel fields (level 8's `continuous_combination`). -/
theorem continuous_oddPsiFun (a : Fin 25) : Continuous (oddPsiFun a) := by
  have h := continuous_combination (fun m : Fin 1260 ↦ (oddMode m).kind)
    (fun m ↦ (oddMode m).degree) oddRoot (fun m ↦ oddCoeff m a)
  have he : oddPsiFun a = fun x ↦ ∑ m : Fin 1260, oddCoeff m a •
      besselBasis 32 (oddMode m).kind (oddMode m).degree (oddRoot m) x :=
    funext fun x ↦ oddPsiFun_eq a x
  rw [he]
  exact h

/-- **At a node the angular integral of the integrand is the integral of `nodeOut_cs_cross`**,
for every stored odd field `B` with `150` columns: with the entries of the November `Q`, the
frame of `ψ̄_a` and the exact table of `B`. At node `i` of panel `p` of the rule with `40`
panels, of radius `r = 32 u / v`: `2π` times the integral of the integrand at `(r, θ)` against
`sin θ` over `[0, π]` is `-2 (1 / √(2/π)) √(2π)` times the integral of
`∑_k (∑_j E_kj f_j) t_k sin θ`. It is `two_pi_mul_integral_crossFun_eq` with
`oddPsiFun_point`. -/
theorem two_pi_mul_integral_psiOdd_crossFun_eq {p : ℕ} (hp : p < 40) (i : Fin 32) (σ : ℕ)
    (a : Fin 25) {M' : ℕ} (B : CandidateCoefficients M' 150) :
    2 * π * ∫ θ in (0 : ℝ)..π,
        crossFun compensation 32 (oddPsiFun a) B σ
          (point (radialRule.panelNode 0 32 40 p i) θ 0) * sin θ =
      -(2 * (1 / √(2 / π)) * √(2 * π) * ∫ θ in (0 : ℝ)..π,
        (∑ k, (∑ j, compensation.normalizedEntry (compensationSlot k j)
            (gramNodeU p i * π / (2 * gramNodeV 40 i)) θ *
              oddRows.frame oddCoeff a (32 * gramNodeU p i / gramNodeV 40 i) θ j) *
          B.ballTableExact σ (gramNodeU p i) (gramNodeV 40 i) k θ) * sin θ) := by
  obtain ⟨hu, -, -⟩ := gramNode_bounds hp i
  obtain ⟨hnode, hv, huv⟩ := gramNode_spec (P := 40) hp i
  have hr : radialRule.panelNode 0 32 40 p i = 32 * gramNodeU p i / gramNodeV 40 i := by
    rw [mul_div_assoc, hnode]
    ring
  have hr0 : (32 : ℝ) * gramNodeU p i / gramNodeV 40 i ≠ 0 := by
    have hvR : (0 : ℝ) < gramNodeV 40 i := by exact_mod_cast hv
    have huR : (0 : ℝ) < gramNodeU p i := by exact_mod_cast hu
    positivity
  rw [hr]
  exact two_pi_mul_integral_crossFun_eq compensation B σ hu huv
    (f := oddRows.frame oddCoeff a (32 * gramNodeU p i / gramNodeV 40 i))
    fun θ _ ↦ oddPsiFun_point a hr0 θ

/-- `inner_frame_Q_evenPsiFun` (`Exact/InverseResidual/BallTarget.lean`), the frame components
of `Q ψ̄_a` for a retained even eigenfunction, is the case of the November expansion and the
frame components `evenRows.frame evenCoeff a` of `Expansion.inner_frame_operator_sum_frame`. -/
example : type_of% @inner_frame_Q_evenPsiFun := @fun r hr0 hr32 a k θ hθ ↦ by
  rw [evenPsiFun_point a hr0.ne' θ]
  exact compensation.inner_frame_operator_sum_frame hr0 hr32 (evenRows.frame evenCoeff a r θ) k
    hθ

end NavierStokes.Nonuniqueness.Exact.November
