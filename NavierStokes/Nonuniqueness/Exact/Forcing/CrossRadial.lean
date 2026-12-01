/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.CrossTarget
public import NavierStokes.Nonuniqueness.Exact.Forcing.GramIntegral

/-!
# The radial function of a cross pair `⟨Q ψ, Φ⟩`

## Motivation

The bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 40 and
46) needs the cross matrix `X` of the pairings on the ball of radius `32` of the fields
`Q ψ̄_a` with the odd inverse fields `Φ_b`. The radial rule of the ball takes a function `f` of
the radius, smooth on the whole line, that equals
`r² ∫₀^π ⟨Q ψ̄_a, Φ_b⟩(point r θ 0) sin θ dθ / 2^σ` on `(0, 32)`. Which function, written so that
it is smooth at `r = 0` too and so that its derivatives can be bounded term by term?

## The idea

At a meridian point the pairing is, by Parseval in the spherical frame, the sum over the three
frame components `i` of a component of `Q ψ` times a component of `Φ`. For a combination `ψ` of
Bessel fields, `r` times component `i` of `Q ψ` is a finite sum of products of a smooth function
of `r` and a continuous function of `θ` (`Expansion.sum_smoothMatrix_mul_combinationFrame`).
Component `i` of a field in the stored odd layout is `cos β` times a table at
`β = arctan (r / scale)`, and a table is the sum over the spherical columns `l` of a column sum
in `β` times an angular part in `θ`. So `r` times the component is the sum over the columns of
`r cos β · columnValue i l β`, smooth in `r` on the whole line, times the angular part. The
product of two finite separated sums, integrated against `sin θ`, is the double sum of the
products of the radial factors times the angular integrals. This double sum is the radial
function: no integral is split, so no integrability is used, and every term is smooth.

## Main results

* `Eigenpair.contDiff_radialMode`, `contDiff_evenSineMode`, `contDiff_oddCosineMode`,
  `CandidateCoefficients.contDiff_columnValue` (scope: all modes, all stored odd fields, all
  components and columns): the radial modes and the column sums are smooth in `β`.
* `Eigenpair.continuous_columnAngular` (all `L`, components, columns): the angular parts are
  continuous.
* `Eigenpair.CandidateCoefficients.columnRadialFactor` (definition),
  `contDiff_columnRadialFactor`, `mul_sphericalVelocity_eq_sum` (all stored odd fields, all `r`,
  `θ`, all components): `r` times a frame component is the sum over the columns of a smooth
  radial factor times the angular part.
* `Forcing.crossRadialFun` (definition), `contDiff_crossRadialFun`,
  `sq_mul_integral_crossFun_eq` (all expansions, all finite families of Bessel modes with
  weights, all stored odd fields, all `σ`; the identity for all `0 < r ≤ 32` and all `ψ` with
  the frame components of the combination on the meridian): the radial function, its
  smoothness on the line, and the identity with the angular integral of the integrand.
* `November.sq_mul_integral_psiOdd_crossFun_eq` (the November expansion and its 25 retained
  odd eigenfunctions; all stored odd fields, all `σ`, all `0 < r < 32`): the identity for the
  pair of `ψ̄_a` with a stored field.

## Relations

Uses `Expansion.gramRadialTerm`, `gramAngularTerm`, `contDiff_gramRadialTerm`,
`continuous_gramAngularTerm`, `sum_smoothMatrix_mul_combinationFrame`
(`Exact/Forcing/GramIntegral.lean`), level 8's `integral_sum_mul_sum_mul_sin` and
`combinationFrame` (`Ball/QGram/GramIntegrand.lean`),
`CandidateCoefficients.sum_columnValue_mul_columnAngular`
(`Exact/OddFields/BallRowExact.lean`), `columnValue`, `columnAngular`
(`Exact/OddFields/StageValues.lean`), `continuous_scalarAngularBasis`,
`continuous_polarAngularBasis` (`Exact/Candidates/OddGramSplit.lean`),
`radialMode_of_ne_zero` (`Profile/Eigenpair/RadialReconstruction.lean`), `crossFun`,
`crossFun_point` (`Exact/Forcing/CrossTarget.lean`),
`oddPsi_combinationFrame_eq` (`Exact/Forcing/NovemberAmplitude.lean`) and `oddPsiFun_point`
(`Exact/Forcing/NovemberFieldRows.lean`). The models are
`inverseRadialFun`, `inverseRadialFun_eq_sum` (`Exact/InverseResidual/BallRadialFunction.lean`,
`BallRadialSmooth.lean`) and level 8's `velCrossRadial`, `sq_mul_integral_velCross_eq`
(`Determinant/VelBallRule.lean`). The rule of the ball
(`abs_integral_ball_sub_tabGramValue_le_of_radial`, `Exact/Forcing/BallPairRule.lean`) takes
`contDiff_crossRadialFun` and `sq_mul_integral_psiOdd_crossFun_eq`, in the rule for a block of
stored odd fields (`November.abs_integral_ball_crossBlock_sub_le`,
`Exact/OddFields/BallBlockNode.lean`). The bounds of the derivatives that the rule asks for are
`November.cross_rule_constants_of_rows` (`Exact/Forcing/CrossRadialConstants.lean`), for every
stored odd field with data rows.

## What stays open

Nothing in these statements. The bounds of the derivatives of the radial function are in
`CrossRadialBounds.lean`, `CrossRadialField.lean` and `CrossRadialSums.lean`, and the constants
of the rule are proved in `CrossRadialConstants.lean` from two kernel sums. The
five statements about the stored odd layout (`contDiff_oddCosineMode`,
`contDiff_evenSineMode`, `contDiff_radialMode`, `continuous_columnAngular`,
`CandidateCoefficients.contDiff_columnValue`) belong next to the definitions: the three about
the modes in `Profile/Eigenpair/RadialReconstruction.lean`, the two about the columns, which
use them, in `Exact/OddFields/StageValues.lean`. They are kept here because the modules of
level 8 are not edited in this work.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Real
open PDE.Fluid.Stokes.Ball PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.SpectralProfile.Eigenpair
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes.SpectralProfile.Eigenpair

/-! ### The modes and the column sums are smooth -/

/-- The radial cosines `cos ((2m+1) β)` of the first column are smooth. -/
theorem contDiff_oddCosineMode (m : ℕ) : ContDiff ℝ ∞ (oddCosineMode m) := by
  change ContDiff ℝ ∞ fun β : ℝ ↦ Real.cos ((2 * (m : ℝ) + 1) * β)
  exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

/-- The radial sines `sin ((2m+2) β)` of the later columns and of the swirl are smooth. -/
theorem contDiff_evenSineMode (m : ℕ) : ContDiff ℝ ∞ (evenSineMode m) := by
  change ContDiff ℝ ∞ fun β : ℝ ↦ Real.sin ((2 * (m : ℝ) + 2) * β)
  exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- **Every radial mode of the stored odd layout is smooth**, for every column `l` and every
`m`: it is a cosine for the first column and a sine for the later ones. -/
theorem contDiff_radialMode (l m : ℕ) : ContDiff ℝ ∞ (radialMode l m) := by
  by_cases hl : l = 0
  · have heq : radialMode l m = oddCosineMode m := by
      funext t
      simp only [radialMode, hl, ite_true]
    rw [heq]
    exact contDiff_oddCosineMode m
  · rw [radialMode_of_ne_zero hl m]
    exact contDiff_evenSineMode m

/-- **The angular parts of the columns are continuous**, for every `L`, every component and
every column: the scalar and the polar angular basis, and a sine for the swirl. -/
theorem continuous_columnAngular (L : ℕ) (c : Fin 3) (l : Fin L) :
    Continuous (columnAngular L c l) := by
  have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases h3 c with rfl | rfl | rfl
  · change Continuous (scalarAngularBasis L l)
    exact continuous_scalarAngularBasis L l
  · change Continuous (polarAngularBasis L l)
    exact continuous_polarAngularBasis L l
  · change Continuous (evenSineMode (l : ℕ))
    exact (contDiff_evenSineMode l).continuous

namespace CandidateCoefficients

variable {M L : ℕ} (B : CandidateCoefficients M L)

/-- **The column sums of a stored odd field are smooth in `β`**, for every component and every
column: each is a finite combination of radial modes. -/
theorem contDiff_columnValue (c : Fin 3) (l : Fin L) : ContDiff ℝ ∞ (B.columnValue c l) := by
  have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases h3 c with rfl | rfl | rfl
  · change ContDiff ℝ ∞ fun β : ℝ ↦ ∑ m : Fin M, B.radial m l * radialMode l m β
    exact ContDiff.sum fun m _ ↦ contDiff_const.mul (contDiff_radialMode l m)
  · change ContDiff ℝ ∞ fun β : ℝ ↦
      ∑ m : Fin (M + 1), B.overwrittenPolar m l * radialMode l m β
    exact ContDiff.sum fun m _ ↦ contDiff_const.mul (contDiff_radialMode l m)
  · change ContDiff ℝ ∞ fun β : ℝ ↦ ∑ m : Fin M, B.swirl m l * evenSineMode m β
    exact ContDiff.sum fun m _ ↦ contDiff_const.mul (contDiff_evenSineMode m)

/-- **The radial factor of a column of a frame component, times `r`**:
`r cos β · columnValue c l β` at `β = arctan (r / scale)`. For a positive scale it is
`scale · sin β · columnValue c l β`, so it is smooth in `r` on the whole line. -/
def columnRadialFactor (c : Fin 3) (l : Fin L) (r : ℝ) : ℝ :=
  r * (Real.cos (Real.arctan (r / B.scale)) * B.columnValue c l (Real.arctan (r / B.scale)))

/-- The radial factors of the columns are smooth on the whole line, for every stored odd field
(every scale): a product of `r`, `cos β` and a column sum at `β = arctan (r / scale)`. -/
theorem contDiff_columnRadialFactor (c : Fin 3) (l : Fin L) :
    ContDiff ℝ ∞ (B.columnRadialFactor c l) := by
  have hβ : ContDiff ℝ ∞ fun r : ℝ ↦ Real.arctan (r / B.scale) :=
    Real.contDiff_arctan.comp (contDiff_id.div_const B.scale)
  change ContDiff ℝ ∞ fun r : ℝ ↦ r * (Real.cos (Real.arctan (r / B.scale)) *
    B.columnValue c l (Real.arctan (r / B.scale)))
  exact contDiff_id.mul ((Real.contDiff_cos.comp hβ).mul ((B.contDiff_columnValue c l).comp hβ))

/-- **`r` times a frame component is a sum over the columns of a radial factor times an
angular part**, for every stored odd field, all `r`, `θ` and every component. The component is
`cos β` times the table, and the table is the sum over the columns
(`sum_columnValue_mul_columnAngular`). -/
theorem mul_sphericalVelocity_eq_sum (r θ : ℝ) (c : Fin 3) :
    r * B.sphericalVelocity r θ c =
      ∑ l : Fin L, B.columnRadialFactor c l r * columnAngular L c l θ := by
  have h : B.sphericalVelocity r θ c = Real.cos (Real.arctan (r / B.scale)) *
      ∑ l : Fin L, B.columnValue c l (Real.arctan (r / B.scale)) * columnAngular L c l θ := by
    rw [B.sum_columnValue_mul_columnAngular]
    rfl
  rw [h, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  unfold columnRadialFactor
  ring

end CandidateCoefficients

end NavierStokes.SpectralProfile.Eigenpair

namespace NavierStokes.Nonuniqueness.Exact.Forcing

variable {M L M' L' : ℕ} {ι : Type*} [Fintype ι]

/-- **The radial function of a cross pair**, over `2^σ`, for an expansion `Q`, the combination
`∑_a w_a ψ_a` of the Bessel fields with the kinds `k`, the degrees `l` and the roots `α`, and a
stored odd field `B`: the sum over the frame components `i`, the terms `p` of row `i` of `Q`
applied to the combination and the columns `l'` of the field, of `r` times the radial factor of
the term, times the radial factor of the column, times the angular integral of the two angular
factors against `sin θ`. -/
def crossRadialFun (Q : Expansion M L) (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ)
    (B : CandidateCoefficients M' L') (σ : ℕ) (r : ℝ) : ℝ :=
  (∑ i : Fin 3, ∑ p : Fin M × Fin 3 × ι × Fin L, ∑ l' : Fin L',
    r * Q.gramRadialTerm k l α w i p r * B.columnRadialFactor i l' r *
      ∫ θ in (0 : ℝ)..π, Q.gramAngularTerm k l i p θ * columnAngular L' i l' θ * sin θ) / 2 ^ σ

/-- **The radial function of a cross pair is smooth on the whole line**, for every expansion,
every finite family of Bessel modes with weights and every stored odd field: each term is a
product of smooth functions of `r` and a constant. -/
theorem contDiff_crossRadialFun (Q : Expansion M L) (k : ι → ModeKind) (l : ι → ℕ)
    (α w : ι → ℝ) (B : CandidateCoefficients M' L') (σ : ℕ) :
    ContDiff ℝ ∞ (crossRadialFun Q k l α w B σ) := by
  have h : ContDiff ℝ ∞ fun r : ℝ ↦
      ∑ i : Fin 3, ∑ p : Fin M × Fin 3 × ι × Fin L, ∑ l' : Fin L',
        r * Q.gramRadialTerm k l α w i p r * B.columnRadialFactor i l' r *
          ∫ θ in (0 : ℝ)..π, Q.gramAngularTerm k l i p θ * columnAngular L' i l' θ * sin θ :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun p _ ↦ ContDiff.sum fun l' _ ↦
      ((contDiff_id.mul (Q.contDiff_gramRadialTerm k l α w i p)).mul
        (B.contDiff_columnRadialFactor i l')).mul contDiff_const
  exact h.div_const _

/-- **The radial function on `(0, 32]`.** Let `ψ` have on the meridian of radius `r`,
`0 < r ≤ 32`, the frame components `combinationFrame k l α w r θ` of the combination of Bessel
fields (every such combination has them, by `combination_point_eq_frame`). Then `r²` times the
angular integral of the integrand `⟨Q ψ, Φ⟩ / 2^σ` against `sin θ` on the sphere of radius `r` is
`crossRadialFun Q k l α w B σ r`. At each `θ` both `r` times a row of `Q ψ` and `r` times a
component of `Φ` are finite separated sums, and the integral of the product of two such sums is
level 8's `integral_sum_mul_sum_mul_sin`. -/
theorem sq_mul_integral_crossFun_eq (Q : Expansion M L) (k : ι → ModeKind) (l : ι → ℕ)
    (α w : ι → ℝ) {ψ : ℝ^3 → ℝ^3} (B : CandidateCoefficients M' L') (σ : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 32)
    (hψ : ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      ψ (point r θ 0) = ∑ j, combinationFrame k l α w r θ j • frame θ 0 j) :
    r ^ 2 * ∫ θ in (0 : ℝ)..π, crossFun Q 32 ψ B σ (point r θ 0) * sin θ =
      crossRadialFun Q k l α w B σ r := by
  have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      r ^ 2 * (crossFun Q 32 ψ B σ (point r θ 0) * sin θ) =
        (∑ i : Fin 3, (∑ p : Fin M × Fin 3 × ι × Fin L,
            r * Q.gramRadialTerm k l α w i p r * Q.gramAngularTerm k l i p θ) *
          (∑ l' : Fin L', B.columnRadialFactor i l' r * columnAngular L' i l' θ) * sin θ) /
            2 ^ σ := by
    intro θ hθ
    have hQ : ∀ i : Fin 3,
        ∑ j, Q.normalizedEntry (compensationSlot i j) (π * r / (2 * 32)) θ *
            combinationFrame k l α w r θ j =
          ∑ p : Fin M × Fin 3 × ι × Fin L,
            Q.gramRadialTerm k l α w i p r * Q.gramAngularTerm k l i p θ := fun i ↦ by
      have h := Q.sum_smoothMatrix_mul_combinationFrame k l α w i r θ
      simp only [Expansion.smoothMatrix, symmetricMatrixFromSix_apply] at h
      exact h
    have hi : ∀ i : Fin 3,
        (∑ p : Fin M × Fin 3 × ι × Fin L,
            r * Q.gramRadialTerm k l α w i p r * Q.gramAngularTerm k l i p θ) *
          (∑ l' : Fin L', B.columnRadialFactor i l' r * columnAngular L' i l' θ) * sin θ =
        r ^ 2 * ((∑ j, Q.normalizedEntry (compensationSlot i j) (π * r / (2 * 32)) θ *
            combinationFrame k l α w r θ j) * B.sphericalVelocity r θ i) * sin θ := fun i ↦ by
      have h1 : ∑ p : Fin M × Fin 3 × ι × Fin L,
          r * Q.gramRadialTerm k l α w i p r * Q.gramAngularTerm k l i p θ =
            r * ∑ j, Q.normalizedEntry (compensationSlot i j) (π * r / (2 * 32)) θ *
              combinationFrame k l α w r θ j := by
        rw [hQ i, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ mul_assoc _ _ _
      rw [h1, ← B.mul_sphericalVelocity_eq_sum r θ i]
      ring
    rw [crossFun_point Q hr0 hr B σ hθ (hψ θ hθ), Finset.sum_congr rfl fun i _ ↦ hi i,
      ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hc : ∀ i : Fin 3, Continuous fun θ ↦
      (∑ p : Fin M × Fin 3 × ι × Fin L,
          r * Q.gramRadialTerm k l α w i p r * Q.gramAngularTerm k l i p θ) *
        (∑ l' : Fin L', B.columnRadialFactor i l' r * columnAngular L' i l' θ) * sin θ :=
    fun i ↦ ((continuous_finsetSum _ fun p _ ↦
      (Q.continuous_gramAngularTerm k l i p).const_mul _).mul
        (continuous_finsetSum _ fun l' _ ↦
          (continuous_columnAngular L' i l').const_mul _)).mul continuous_sin
  rw [← intervalIntegral.integral_const_mul, intervalIntegral_congr_Ioo pi_pos.le hpt,
    intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum fun i _ ↦ (hc i).intervalIntegrable _ _]
  unfold crossRadialFun
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_sum_mul_sum_mul_sin _ _ _ _
    (Q.continuous_gramAngularTerm k l i) fun l' ↦ continuous_columnAngular L' i l'

end NavierStokes.Nonuniqueness.Exact.Forcing

namespace NavierStokes.Nonuniqueness.Exact.November

/-- **The radial function on `(0, 32)`**, for every stored odd field `B`: `r²` times the
angular integral of the integrand of the pair of `ψ̄_a` with `B` against `sin θ` on the sphere
of radius `r` is the radial function of the pair, `Forcing.crossRadialFun` for the November
expansion, the odd Bessel modes of level 8's tables `oddMode`, `oddRoot` with the weights
`oddCoeff · a` of the retained odd eigenfunction `ψ̄_a`, and the field `B`. It is
`sq_mul_integral_crossFun_eq` with the frame components of `oddPsiFun a` (`oddPsiFun_point`,
`oddPsi_combinationFrame_eq`). -/
theorem sq_mul_integral_psiOdd_crossFun_eq (σ : ℕ) (a : Fin 25) {M' L' : ℕ}
    (B : CandidateCoefficients M' L') {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 32) :
    r ^ 2 * ∫ θ in (0 : ℝ)..π,
        crossFun compensation 32 (oddPsiFun a) B σ (point r θ 0) * sin θ =
      crossRadialFun compensation (fun m : Fin 1260 ↦ (oddMode m).kind)
        (fun m : Fin 1260 ↦ (oddMode m).degree) oddRoot (fun m ↦ oddCoeff m a) B σ r :=
  sq_mul_integral_crossFun_eq compensation (fun m : Fin 1260 ↦ (oddMode m).kind)
    (fun m : Fin 1260 ↦ (oddMode m).degree) oddRoot (fun m ↦ oddCoeff m a) B σ
    hr.1 hr.2.le fun θ _ ↦ by
      rw [oddPsi_combinationFrame_eq a]
      exact oddPsiFun_point a hr.1.ne' θ

end NavierStokes.Nonuniqueness.Exact.November
