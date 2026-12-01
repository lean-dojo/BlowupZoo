/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PeriodicEnergyCancellation.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.SmoothSlices
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The cancellations of the energy estimate on the torus

## Motivation

Why do two smooth periodic solutions of the Euler equations with the same initial velocity
agree? The classical proof is an energy estimate for their difference, in which the pressure
term and one of the two advection terms integrate to zero over the torus. The paper takes this
uniqueness from the classical theory (Section 1) and uses it in Proposition 8.1 to identify the
limit of the stages with the maximal solution of the datum. This module proves the two
cancellations, and the fact that a continuous periodic field with zero energy vanishes.

## The idea

Integration by parts over one period has no boundary term for periodic functions. So for a
periodic divergence-free field `w` and a periodic function `q`, `∫ w·∇q = -∫ (div w) q = 0`. For
the advection of `w` by a periodic divergence-free field `v`, the integrand `w·((v·∇)w)` is
`v·∇(|w|²/2)`, and the first identity applies with `q = |w|²`. A continuous function on the
torus whose square has integral zero is zero almost everywhere, hence everywhere.

## Main results

* **lemma** `TorusEuler.integral_inner_gradient_centeredCell_eq_zero`: for periodic `C¹` fields
  `w : ℝ³ → ℝ³` and `q : ℝ³ → ℝ` with `div w = 0`, the integral of `w·∇q` over the centered cell
  is zero.
* **lemma** `TorusEuler.integral_inner_advection_centeredCell_eq_zero`: for periodic `C¹` fields
  `w` and `v` with `div v = 0`, the integral of `w·((v·∇)w)` over the centered cell is zero.
* **lemma** `TorusEuler.eq_zero_of_integral_norm_sq_centeredCell_eq_zero`: a continuous periodic
  field `w` with `∫ |w|² = 0` over the centered cell vanishes at every point.

## Relations

The integration by parts is `TorusEuler.integral_gradient_pair_centeredCell`
(`Euler.Torus.Endpoint.SmoothSlices`); the passage between periodic functions and functions on
the torus is from `Euler.Torus.Fourier.TorusFourier`. The three lemmas are used only in the proof
of `TorusEuler.IsEulerSolution.velocity_eq_on_common_interval`
(`Euler.Torus.Limit.PeriodicEulerUniqueness`). The proof of Theorem 1.1 does not use them.

## What stays open

The lemmas are stated for `C¹` fields on the lift `ℝ³` with integrals over the cube
`[-1/2, 1/2]³`. The energy estimate itself, with the term that does not cancel and the Gronwall
argument, is in `Euler.Torus.Limit.PeriodicEulerUniqueness`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

/-- The pressure gradient has zero energy pairing with a periodic divergence-free field: if
`w : ℝ³ → ℝ³` and `q : ℝ³ → ℝ` are of class `C¹` and periodic and `w` has divergence zero at every
point, then the integral of `w·∇q` over the centered cell is zero. In the energy estimate for
the difference of two Euler solutions it removes the pressure. The proof integrates by parts
over the cell, where periodicity leaves no boundary term. -/
theorem integral_inner_gradient_centeredCell_eq_zero
    {w : Vec3 → Vec3} {q : Vec3 → ℝ}
    (hw : ContDiff ℝ 1 w) (hq : ContDiff ℝ 1 q)
    (hwp : SpatiallyPeriodic w) (hqp : SpatiallyPeriodic q) (hdiv : ∀ x, divergence w x = 0) :
    (∫ x in centeredCell, ⟪w x, gradient q x⟫_ℝ) = 0 := by
  simp_rw [real_inner_comm (gradient q _) (w _)]
  rw [integral_gradient_pair_centeredCell hq hw hqp hwp]
  simp only [hdiv, mul_zero, integral_zero, neg_zero]

/-- Advection by a periodic divergence-free field has zero energy pairing: if `w` and `v` are of
class `C¹` and periodic and `v` has divergence zero at every point, then the integral over the
centered cell of `w·((v·∇)w)`, written `⟪w x, fderiv ℝ w x (v x)⟫`, is zero. In the energy
estimate it removes the transport of the difference by the second solution. The proof: the
integrand is half of `v·∇(|w|²)`, to which `integral_inner_gradient_centeredCell_eq_zero`
applies. -/
theorem integral_inner_advection_centeredCell_eq_zero {w v : Vec3 → Vec3}
    (hw : ContDiff ℝ 1 w) (hv : ContDiff ℝ 1 v)
    (hwp : SpatiallyPeriodic w) (hvp : SpatiallyPeriodic v) (hdiv : ∀ x, divergence v x = 0) :
    (∫ x in centeredCell, ⟪w x, fderiv ℝ w x (v x)⟫_ℝ) = 0 := by
  let q : Vec3 → ℝ := fun x => ⟪w x, w x⟫_ℝ
  have hq := hw.inner ℝ hw
  have hqp : SpatiallyPeriodic q := by
    intro n x
    change ⟪w (x + latticeVector n), w (x + latticeVector n)⟫_ℝ = ⟪w x, w x⟫_ℝ
    rw [hwp n x]
  have hpoint (x : Vec3) :
      ⟪v x, gradient q x⟫_ℝ = 2 * ⟪w x, fderiv ℝ w x (v x)⟫_ℝ := by
    have hd := hw.differentiable (by norm_num) x
    rw [real_inner_comm (gradient q x), inner_gradient_left]
    change fderiv ℝ (fun y => ⟪w y, w y⟫_ℝ) x (v x) = _
    rw [fderiv_inner_apply ℝ hd hd, real_inner_comm (w x), two_mul]
  have hz : (∫ x in centeredCell, ⟪v x, gradient q x⟫_ℝ) = 0 :=
    integral_inner_gradient_centeredCell_eq_zero hv hq hvp hqp hdiv
  simp_rw [hpoint] at hz
  rw [integral_const_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

/-- The cell integral of squared speed detects the zero periodic continuous field: if `w` is
periodic and continuous and the integral of `‖w‖²` over the centered cell is zero, then `w x = 0`
for every `x`. It is the last step of the uniqueness proof. The proof passes to the function on
the torus, where a nonnegative continuous function with integral zero vanishes identically. -/
theorem eq_zero_of_integral_norm_sq_centeredCell_eq_zero {w : Vec3 → Vec3}
    (hwp : SpatiallyPeriodic w) (hw : Continuous w)
    (hzero : (∫ x in centeredCell, ‖w x‖ ^ 2) = 0) : ∀ x, w x = 0 := by
  obtain ⟨g, hg, _⟩ := hwp.existsUnique_torusFunction
  have hgc : Continuous g := isOpenQuotientMap_toUnitTorus.continuous_comp_iff.mp (by
    change Continuous (fun x => g (toUnitTorus x))
    simpa only [hg] using hw)
  have hnc : Continuous (fun a => ‖g a‖ ^ 2) := hgc.norm.pow 2
  have hInt : Integrable (fun a => ‖g a‖ ^ 2) unitTorusMeasure := by
    rw [← integrableOn_univ]
    exact hnc.continuousOn.integrableOn_compact isCompact_univ
  have hsq : (∫ a, ‖g a‖ ^ 2 ∂unitTorusMeasure) = 0 := by
    rw [torusIntegral_eq_centeredCell]
    simpa only [hg] using hzero
  have hae := (integral_eq_zero_iff_of_nonneg (fun a => sq_nonneg ‖g a‖) hInt).mp hsq
  have heq : (fun a => ‖g a‖ ^ 2) = (0 : UnitAddTorus (Fin 3) → ℝ) :=
    (Continuous.ae_eq_iff_eq unitTorusMeasure hnc continuous_const).mp hae
  intro x
  have hx : ‖w x‖ ^ 2 = 0 := by
    simpa only [hg, Pi.zero_apply] using congrFun heq (toUnitTorus x)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

end TorusEuler
