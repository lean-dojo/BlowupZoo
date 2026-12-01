/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperAppendixARecovery.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Paper.AppendixAInverse
public import Euler.Torus.Paper.MeanPressureCompatibility

/-!
# Theorem A.1: a solution of the equation with a pressure gradient is the projected solution

## Motivation

Theorem A.1 of the paper (Appendix A) asserts that the displacement `z`, the field `c` and the
gradient `∇φ` of the endpoint problem `K zₜ - J(Ω zₜ) + L = c + ∇φ`, `div z = 0`,
`z(0) = z(1) = 0` are unique. The theorem `TorusEuler.paperTheoremA1` proves uniqueness among
the solutions of the projected form of the problem, in which the equation is asked only after
the Leray projection and the displacement is the primitive of a velocity. Does this cover
every solution in the sense of the paper? This module proves that it does: a solution of the
equation with a gradient, in the regularity class of Theorem A.1, is a solution of the
projected form with the same velocity and the same `c`. The uniqueness is what makes the mean
corrections of Theorem 4.2 well defined. Neither main theorem uses this module.

## The idea

Two remarks suffice. A displacement of class `C¹` in time with `z(0) = 0` is the integral of
its velocity `v = zₜ`, by the fundamental theorem of calculus; so `z(1) = 0` says that `v` has
integral zero over `[0, 1]`. And the Leray projection of the gradient of a periodic `C¹`
function is zero, while it fixes the divergence-free field `c`; so applying the projection to
`K v - J(Ω v) + L = c + ∇φ` gives the projected equation with the constant `c`.

## Main results

* **lemma** `TorusEuler.paperA1_displacement_eq_primitive`: a curve `z` of divergence-free
  half-Hölder fields with `z(0) = 0` whose derivative within `[0, 1]` is a continuous curve `v`
  satisfies `z(t) = ∫₀ᵗ v` on `[0, 1]`.
* **lemma** `TorusEuler.paperA1_solution_of_unprojected_equation`: if `z`, `v = zₜ`, a
  divergence-free `c`, a periodic potential `φ` with half-Hölder gradient `G` satisfy
  `z(0) = z(1) = 0` and `K v - J(Ω v) + L = c + G` on `[0, 1]`, then `v` and `c` form a solution
  of the projected problem, and `z` is the primitive of its velocity.

## Relations

The projected problem is the record `TorusEuler.PaperMeanIntegratedSolution` and its left side
is `TorusEuler.paperMeanIntegratedMomentum` (`Euler.Torus.Paper.MeanStatements`). That the
projection annihilates gradients is `TorusEuler.paperMean_projection_C1_gradient_zero`
(`Euler.Torus.Paper.MeanPressureCompatibility`). Together with the uniqueness clause of
`TorusEuler.paperTheoremA1` (`Euler.Torus.Paper.AppendixAInverse`), the second lemma gives the
uniqueness of Theorem A.1 as the paper states it. The authors' ledger of the paper's results
lists both lemmas under Theorem A.1. No other module of the library imports this one.

## What stays open

Nothing is proved here about existence or bounds; they are in
`Euler.Torus.Paper.AppendixAInverse`. No hypothesis is made on `K` and `Ω` here. The interval
is `[0, 1]`, and the gradient is asked to be the pointwise gradient of a periodic function at
each time of the interval.
-/

@[expose] public section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "I" => Icc (0 : ℝ) 1
local notation "S" => endpointHalfHolderSolenoidal
local notation "K½" => HalfHolder A (Vec3 →L[ℝ] Vec3)
local notation "V½" => HalfHolder A Vec3

/-- A solenoidal displacement in the regularity class of Theorem A.1 is
the time primitive of its velocity, with the specified initial trace: if `z` is a curve of
divergence-free half-Hölder fields with `z(0) = 0` and with derivative `v(t)` within `[0, 1]` at
every time of `[0, 1]`, where `v` is continuous on `[0, 1]`, then `z(t) = ∫₀ᵗ v` on `[0, 1]`.
`paperA1_solution_of_unprojected_equation` uses it to turn `z(1) = 0` into the condition
`∫₀¹ v = 0` on the velocity. The proof is the fundamental theorem of calculus in the Banach
space of these fields. -/
theorem paperA1_displacement_eq_primitive (z v : ℝ → S)
    (hz₀ : z 0 = 0) (hv : ContinuousOn v I)
    (hz : ∀ t ∈ I, HasDerivWithinAt z (v t) I t) :
    EqOn z (endpointPrimitive v) I := by
  let : CompleteSpace S := isClosed_endpointHalfHolderSolenoidal.completeSpace_coe
  have hc : ContinuousOn z I := fun t ht => (hz t ht).continuousWithinAt
  intro t ht
  have hi : IntervalIntegrable v volume 0 t :=
    (hv.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hh (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt z (v r) r :=
    (hz r ⟨hr.1.le, hr.2.le.trans ht.2⟩).hasDerivAt (Icc_mem_nhds hr.1 (hr.2.trans_le ht.2))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hc.mono (Icc_subset_Icc_right ht.2)) hh hi
  rw [hz₀, sub_zero] at he
  exact he.symm

/-- The equation with a periodic scalar pressure has exactly the
projected form used in Theorem A.1 for uniqueness. Let `z` and `v` be curves of divergence-free
half-Hölder fields with `z(0) = z(1) = 0`, `v` continuous on `[0, 1]` and `zₜ = v` within
`[0, 1]`. Let `c` be a divergence-free half-Hölder field, and let `φ(t)` be periodic with
gradient `G(t)` at every point, where `G(t)` is a half-Hölder field. If
`K v - J(Ω v) + L = c + G` at every time of `[0, 1]`, then there is a solution of the projected
problem (`PaperMeanIntegratedSolution`) with velocity `v` and constant `c`, and `z` is the
primitive of its velocity on `[0, 1]`. By the uniqueness clause of `paperTheoremA1`, every
solution of the equation as the paper writes it is therefore the one of that theorem. The
proof applies the Leray projection to the equation: it fixes `c` and annihilates `G`, by
`paperMean_projection_C1_gradient_zero`. -/
theorem paperA1_solution_of_unprojected_equation
    (K Ω : ℝ → K½) (src G : ℝ → V½) (z v : ℝ → S)
    (c : S) (φ : Pressure) (hz₀ : z 0 = 0) (hz₁ : z 1 = 0)
    (hv : ContinuousOn v I) (hz : ∀ t ∈ I, HasDerivWithinAt z (v t) I t)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (φ t))
    (hgrad : ∀ t ∈ I, ∀ x, HasGradientAt (φ t) (HalfHolder.eval (toUnitTorus x) (G t)) x)
    (heq : ∀ t ∈ I, paperMeanIntegratedMomentum K Ω src v t = (c : V½) + G t) :
    ∃ s : PaperMeanIntegratedSolution 1 K Ω src, s.velocity = v ∧ s.constant = c ∧
      EqOn z (endpointPrimitive s.velocity) I := by
  have hprim := paperA1_displacement_eq_primitive z v hz₀ hv hz
  have hc : endpointStrongSpatialProjection c.val = c :=
    Subtype.ext ((endpointStrongSpatialLeray_fixed_iff c.val).2 c.property)
  have hEnd : endpointPrimitive v 1 = 0 :=
    (hprim ⟨zero_le_one, le_rfl⟩).symm.trans hz₁
  refine ⟨⟨v, c, hv, hEnd, ?_⟩, rfl, rfl, hprim⟩
  intro t ht
  have hgd := hgrad t ht
  let Gt := fun x => HalfHolder.eval (toUnitTorus x) (G t)
  have hGtc : Continuous Gt :=
    ((spatialHolderHalf_zero_iff Gt).mp (spatialHolderHalf_zero_of_halfHolder (G t)).1).1
  have hf : fderiv ℝ (φ t) = (InnerProductSpace.toDual ℝ Vec3) ∘ Gt :=
    funext fun x => (hgd x).hasFDerivAt.fderiv
  have hC1 : ContDiff ℝ 1 (φ t) := contDiff_one_iff_fderiv.mpr
    ⟨fun x => (hgd x).hasFDerivAt.differentiableAt,
      hf.symm ▸ (InnerProductSpace.toDual ℝ Vec3).continuous.comp hGtc⟩
  have hG := paperMean_projection_C1_gradient_zero (G t) (φ t) hC1 (hper t ht)
    (fun x => (hgd x).gradient.symm)
  rw [heq t ht, map_add, hc, hG, add_zero]

end

end TorusEuler
