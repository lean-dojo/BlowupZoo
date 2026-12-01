/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.ReductionStatements
public import NavierStokes.Unforced.Cert.StatementLemmas

/-!
# A lower bound for the convection term of the frozen form from a bound on the strain

If the strain of a `C¹` divergence-free field `W` is bounded below, `⟨∇W(y) a, a⟩ ≥ -S |a|²`, then
`∫ ⟨G W, -tr H⟩ ≥ -(S/w₀) (∫ |tr H|² + w₀ ∫ |G|²)` for every profile field `(u, G, H)`.
`Breakdown.CertReduction.strainTerm_of` derives this proposition, `StrainTermHolds`, from the
convection identity `ConvectionIdentityHolds`. Here `W` and `∇W` are bounded, `S ≥ 0` and `w₀ > 0`.
`Breakdown.CertReduction.frozenFormBridgeHolds_of_convection` passes it to
`Breakdown.CertReduction.frozenFormBridge_of`.

## Motivation

The clause `frozen_form` of an extended certificate is a lower bound for a quadratic form at
each fixed time, and one of its terms is `∫ ((W·∇)u)·(-Δu)` with `W` the model profile at that
time. This module bounds the term from below when the symmetric part of `∇W` is bounded below,
for the cell chain in the step from a cell system to an extended certificate (question
`unforced`).

## The idea

Let `W` be continuously differentiable, bounded with bounded gradient and divergence free, and
let `u` be a field with weak gradient `G` and weak second derivative `H` in the class
`IsProfileField`. The convection identity, which is a hypothesis here, says that
`∫ ((W·∇)u)·(-Δu) = ∫ Σᵢ ⟨∇W (Gᵀeᵢ), Gᵀeᵢ⟩`: after an integration by parts the term in which
`W` is not differentiated vanishes, because `W` is divergence free. If `⟨∇W(y) a, a⟩ ≥ -S |a|²`
for all `y` and `a`, each summand is at least `-S |Gᵀeᵢ|²`, and `Σᵢ |Gᵀeᵢ|² = |G|²`. So the
integral is at least `-S ∫ |G|²`, which is at least `-(S/w₀) (∫ |Δu|² + w₀ ∫ |G|²)`.

## Main results

* **all** `Breakdown.CertReduction.strainTerm_of`: `ConvectionIdentityHolds` implies
  `StrainTermHolds`. That is: for `w₀ > 0`, `S ≥ 0`, a continuously differentiable divergence
  free `W` with `|W| ≤ C`, `|∇W| ≤ C` and `⟨∇W(y) a, a⟩ ≥ -S |a|²`, and every `(u, G, H)` with
  `IsProfileField`, `∫ ⟨G W, -tr H⟩ ≥ -(S/w₀) (∫ |tr H|² + w₀ ∫ |G|²)`.
* **general lemma** `Breakdown.CertReduction.Internal.strainAdjointColumnSquareSum`: for a linear
  map `A` of `ℝ³`, `Σᵢ |Aᵀeᵢ|² = Σᵢ |A eᵢ|²`.
* **general lemma** `Breakdown.CertReduction.Internal.strainColumnSum_lower`: if
  `⟨A a, a⟩ ≥ -S |a|²` for all `a`, then `Σᵢ ⟨A Gᵀeᵢ, Gᵀeᵢ⟩ ≥ -S Σᵢ |G eᵢ|²`.

There are three further lemmas: a coordinate is an inner product with a unit vector, and the
sum of squares `Σᵢ |A eᵢ|²` is continuous in `A` and nonnegative.

## Relations

`Breakdown.CertReduction.ConvectionIdentityHolds` and `Breakdown.CertReduction.StrainTermHolds`
are defined in `NavierStokes.Unforced.CellReduction.ReductionStatements`.
`Breakdown.CertReduction.convectionIdentity_holds` of
`NavierStokes.Unforced.CellReduction.ConvectionIdentityClosed` proves the hypothesis.
`Breakdown.CertReduction.frozenFormBridge_of` of
`NavierStokes.Unforced.CellReduction.FrozenFormBridge` uses the conclusion for the clause
`frozen_form`; `NavierStokes.Unforced.CellReduction.ReductionClosed` composes the two.

## What stays open

The convection identity is a hypothesis of this module; another module proves it. The bound
`S` of the strain is a hypothesis as well: in the cell chain it is one of the numbers of a cell
system, and the module does not check it.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertReduction

namespace Internal

/-- For a linear map `A` of `ℝ³`, `Σᵢ |Aᵀeᵢ|² = Σᵢ |A eᵢ|²`. -/
theorem strainAdjointColumnSquareSum (A : Space →L[ℝ] Space) :
    ∑ i : Fin 3, ‖ContinuousLinearMap.adjoint A (unitVector i)‖ ^ 2 = matSq A := by
  have key : ∀ i j : Fin 3,
      (ContinuousLinearMap.adjoint A (unitVector i)) j = (A (unitVector j)) i := by
    intro i j
    rw [coord_inner, ContinuousLinearMap.adjoint_inner_right, real_inner_comm,
      ← coord_inner]
  unfold matSq
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, key]
  exact Finset.sum_comm

/-- If `⟨A a, a⟩ ≥ -S |a|²` for all `a`, then `Σᵢ ⟨A Gᵀeᵢ, Gᵀeᵢ⟩ ≥ -S Σᵢ |G eᵢ|²`, for linear maps
`A` and `G` of `ℝ³`. -/
theorem strainColumnSum_lower (A G : Space →L[ℝ] Space) (S : ℝ)
    (h : ∀ u : Space, -S * ‖u‖ ^ 2 ≤ inner ℝ (A u) u) :
    -S * matSq G ≤ ∑ i : Fin 3, inner ℝ (A (ContinuousLinearMap.adjoint G (unitVector i)))
        (ContinuousLinearMap.adjoint G (unitVector i)) := by
  rw [← strainAdjointColumnSquareSum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => h _)

end Internal

/-- `ConvectionIdentityHolds` implies `StrainTermHolds`. That is: for `w₀ > 0`, `S ≥ 0`, a
continuously differentiable divergence free `W` with `|W| ≤ C`, `|∇W| ≤ C` and
`⟨∇W(y) a, a⟩ ≥ -S |a|²`, and every `(w, G, H)` with `IsProfileField`,
`∫ ⟨G W, -tr H⟩ ≥ -(S/w₀) (∫ |tr H|² + w₀ ∫ |G|²)`. -/
theorem strainTerm_of (hconv : ConvectionIdentityHolds) : StrainTermHolds := by
  intro Γ w₀ S C W w G H hw hS hW hWb hWd hdiv hstrain hprof
  rw [hconv Γ W w G H C hW hWb hWd hdiv hprof]
  have hE1 : 0 ≤ ∫ y, ‖secondDerivTrace (H y)‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have hE2 : 0 ≤ ∫ y, matSq (G y) :=
    integral_nonneg (fun _ => matSq_nonneg _)
  have henergy : stationaryEnergy (fun _ => w₀) G H =
      (∫ y, ‖secondDerivTrace (H y)‖ ^ 2) + w₀ * (∫ y, matSq (G y)) := by
    unfold stationaryEnergy
    rw [integral_const_mul]
  have hcancel : S / w₀ * (w₀ * (∫ y, matSq (G y))) = S * (∫ y, matSq (G y)) := by
    calc S / w₀ * (w₀ * (∫ y, matSq (G y))) = S * (∫ y, matSq (G y)) * (w₀ / w₀) := by ring
      _ = S * (∫ y, matSq (G y)) := by rw [div_self hw.ne', mul_one]
  have hfirst : 0 ≤ S / w₀ * (∫ y, ‖secondDerivTrace (H y)‖ ^ 2) :=
    mul_nonneg (div_nonneg hS hw.le) hE1
  have hkey : -(S / w₀) * stationaryEnergy (fun _ => w₀) G H ≤ -S * (∫ y, matSq (G y)) := by
    rw [henergy, neg_mul, mul_add, hcancel]
    linarith
  by_cases hint : Integrable (fun y => ∑ i : Fin 3,
      inner ℝ (fderiv ℝ W y (ContinuousLinearMap.adjoint (G y) (unitVector i)))
        (ContinuousLinearMap.adjoint (G y) (unitVector i)))
  · have hGmeas : AEStronglyMeasurable G volume :=
      hprof.weak_gradient.2.1.aestronglyMeasurable
    have hfrob : Integrable (fun y => matSq (G y)) := by
      refine ⟨continuous_matNorm.comp_aestronglyMeasurable hGmeas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall (fun y => matSq_nonneg (G y)))]
      exact hprof.gradient_finite
    have hmono := integral_mono (hfrob.const_mul (-S)) hint
      (fun y => Internal.strainColumnSum_lower (fderiv ℝ W y) (G y) S (hstrain y))
    rw [integral_const_mul] at hmono
    linarith
  · rw [integral_undef hint]
    have hnn : 0 ≤ S / w₀ * stationaryEnergy (fun _ => w₀) G H := by
      rw [henergy]
      exact mul_nonneg (div_nonneg hS hw.le) (add_nonneg hE1 (mul_nonneg hw.le hE2))
    linarith

end CertReduction

end Breakdown
