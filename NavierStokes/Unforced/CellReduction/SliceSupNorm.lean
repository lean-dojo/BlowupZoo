/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.ReductionStatements

/-!
# A pointwise bound for a field with weak derivatives: `|w|² ≤ (1/2π) ‖∇w‖ ‖Δw‖`

The inequality `|u(x)|² ≤ (1/2π) ‖∇u‖₂ ‖Δu‖₂` for smooth fields on `ℝ³` extends to fields that have
only a weak gradient `G` and a weak second derivative `H`. `Breakdown.CertReduction.sliceSupNorm_of`
derives it, as `SliceSupNormHolds`, from two propositions stated here: the smooth case
`SmoothSupNormBoundHolds` and the approximation by smooth fields `WeakFieldMollifyHolds`. The
conclusion is `|w(y)|² ≤ (1/2π) √(∫ matSq G) √(∫ |tr H|²)` for almost every `y`, when `∫ |w|⁶` and
the two integrals are finite. `Breakdown.CertReduction.sliceSupNormHolds_proof` applies it.

## Motivation

The bridges of the cell layer bound the supremum of a perturbation, or of a profile field,
by its energy. For smooth fields on `ℝ³` this is the inequality
`|u(x)|² ≤ (1/2π) ‖∇u‖₂ ‖Δu‖₂`. Does it hold for a field with weak derivatives only? This
module derives it from the smooth case and an approximation. It serves the bridges from the
numbers of a cell system to the clauses `gap_transfer`, `form_shift`, `frozen_form` and
`adjoint_quadratic` of the extended certificate (question `unforced`).

## The idea

Two propositions are stated here and proved in other modules. The first is the inequality
for smooth fields in `L⁶` with square integrable gradient and Laplacian. The second says
that a field with weak gradient `G` and weak second derivative `H`, and finite norms, is the
limit almost everywhere of smooth fields `uₙ` of that kind whose two norms are at most
those of `G` and `tr H`. At a point of convergence `|uₙ(y)|²` is at most the right side for
`w`, and the bound passes to the limit.

## Main results

* **definition** `Breakdown.CertReduction.SmoothSupNormBoundHolds`: for every smooth `u` in
  `L⁶` with `matSq ∇u` and `|Δu|²` integrable, and every `x`,
  `|u(x)|² ≤ (1/2π) √(∫ matSq ∇u) √(∫ |Δu|²)`.
* **definition** `Breakdown.CertReduction.WeakFieldMollifyHolds`: the approximation statement
  above.
* **all** `Breakdown.CertReduction.sliceSupNorm_of`: the two propositions give
  `SliceSupNormHolds`: for `w` with weak gradient `G` and weak second derivative `H`, and
  `∫ |w|⁶`, `∫ matSq G`, `∫ |tr H|²` finite, `|w(y)|² ≤ (1/2π) √(∫ matSq G) √(∫ |tr H|²)`
  for almost every `y`.

## Relations

`Breakdown.CertReduction.SliceSupNormHolds` is stated in
`NavierStokes.Unforced.CellReduction.ReductionStatements`. The two propositions are proved
as `Breakdown.CertReduction.smoothSupNormBound`
(`NavierStokes.Unforced.CellReduction.SliceSupNormSmooth`) and
`Breakdown.CertReduction.weakFieldMollify`
(`NavierStokes.Unforced.CellReduction.SliceSupNormMollify`).
`NavierStokes.Unforced.CellReduction.ReductionClosed` joins them and passes the result to
`Breakdown.CertReduction.energyBounds_of`.

## What stays open

Nothing in the deduction. The two propositions are hypotheses of the theorem here; the two
modules named above prove them.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown

namespace CertReduction

/-- The proposition that every smooth `u` in `L⁶` with `matSq ∇u` and `|Δu|²` integrable satisfies
`|u(x)|² ≤ (1/2π) √(∫ matSq ∇u) √(∫ |Δu|²)` at every `x`. -/
def SmoothSupNormBoundHolds : Prop :=
  ∀ u : Space → Space, ContDiff ℝ ∞ u → MemLp u 6 volume →
    Integrable (fun y => matSq (fderiv ℝ u y)) →
    Integrable (fun y => ‖sumSecondPartialsAt u y‖ ^ 2) →
    ∀ x, ‖u x‖ ^ 2 ≤ (1 / (2 * Real.pi)) * Real.sqrt (∫ y, matSq (fderiv ℝ u y)) *
      Real.sqrt (∫ y, ‖sumSecondPartialsAt u y‖ ^ 2)

/-- The proposition that a field `w` with weak gradient `G` and weak second derivative `H` is a
limit almost everywhere of smooth fields `uₙ` in `L⁶`. Here `∫ |w|⁶`, `∫ matSq G` and `∫ |tr H|²`
are finite. The fields `uₙ` have `matSq ∇uₙ` and `|Δuₙ|²` integrable, with `∫ matSq ∇uₙ ≤ ∫ matSq G`
and `∫ |Δuₙ|² ≤ ∫ |tr H|²`. -/
def WeakFieldMollifyHolds : Prop :=
  ∀ (w : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)),
    IsWeakGradient w G →
    (∀ j : Fin 3, IsWeakGradient (fun y => G y (unitVector j)) (fun y => (H y).flip (unitVector j))) →
    (∫⁻ y, ENNReal.ofReal (‖w y‖ ^ 6)) < ⊤ →
    (∫⁻ y, ENNReal.ofReal (matSq (G y))) < ⊤ →
    (∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H y)‖ ^ 2)) < ⊤ →
    ∃ u : ℕ → Space → Space,
      (∀ n, ContDiff ℝ ∞ (u n)) ∧ (∀ n, MemLp (u n) 6 volume) ∧
      (∀ n, Integrable (fun y => matSq (fderiv ℝ (u n) y))) ∧
      (∀ n, Integrable (fun y => ‖sumSecondPartialsAt (u n) y‖ ^ 2)) ∧
      (∀ n, (∫ y, matSq (fderiv ℝ (u n) y)) ≤ ∫ y, matSq (G y)) ∧
      (∀ n, (∫ y, ‖sumSecondPartialsAt (u n) y‖ ^ 2) ≤ ∫ y, ‖secondDerivTrace (H y)‖ ^ 2) ∧
      ∀ᵐ y, Tendsto (fun n => u n y) atTop (𝓝 (w y))

/-- `SmoothSupNormBoundHolds` and `WeakFieldMollifyHolds` imply `SliceSupNormHolds`. That is: for
`w` with weak gradient `G` and weak second derivative `H`, and `∫ |w|⁶`, `∫ matSq G`, `∫ |tr H|²`
finite, `|w(y)|² ≤ (1/2π) √(∫ matSq G) √(∫ |tr H|²)` for almost every `y`. -/
theorem sliceSupNorm_of (hs : SmoothSupNormBoundHolds) (hm : WeakFieldMollifyHolds) :
    SliceSupNormHolds := by
  intro w G H hG hH hw hGs hHs
  obtain ⟨u, hsm, h6, hGi, hLi, hGb, hLb, hlim⟩ := hm w G H hG hH hw hGs hHs
  filter_upwards [hlim] with y hy
  have hc : 0 ≤ 1 / (2 * Real.pi) := by positivity
  have hb : ∀ n, ‖u n y‖ ^ 2 ≤ (1 / (2 * Real.pi)) * Real.sqrt (∫ z, matSq (G z)) *
      Real.sqrt (∫ z, ‖secondDerivTrace (H z)‖ ^ 2) := by
    intro n
    refine (hs (u n) (hsm n) (h6 n) (hGi n) (hLi n) y).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hGb n)) hc)
      (Real.sqrt_le_sqrt (hLb n)) (Real.sqrt_nonneg _) (mul_nonneg hc (Real.sqrt_nonneg _))
  have ht : Tendsto (fun n => ‖u n y‖ ^ 2) atTop (𝓝 (‖w y‖ ^ 2)) := hy.norm.pow 2
  exact le_of_tendsto' ht hb

end CertReduction

end Breakdown
