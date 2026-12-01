/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointStrongWeakAgreement.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.MixedOperators
public import Euler.Torus.Endpoint.MixedProjection
public import Euler.Torus.Endpoint.WeakInstantaneous

/-!
# The projected equation on Hölder fields of paths and in `L²` of time and label

The projected equation is solved for Hölder fields of paths and read in `L²` of time and label, and
its terms mean the same in both settings. For the primitive this is
`TorusEuler.endpointMixedProjectedPrimitive_compat`: if `P` on Hölder fields agrees with the Leray
projection of `L²`, then at almost every `t` the projected slice of the primitive of the class of
`w` is the class of `P (∫₀ᵗ w)`. `Euler.Torus.Endpoint.MixedTimeRecovery` uses it, and
`TorusEuler.endpointMixedProductOperator`, the operator `v ↦ K v - J(Ω v)` defined here, is used in
later modules.

## Motivation

The proof of Theorem A.1 of the paper (Appendix A.2) solves the projected equation
`ℙ𝒬(B v + L) = 0` by Lemma A.2 in the space of Hölder fields of the label with values in paths
that are square integrable in time. It then reads the equation in `L²` of time and label: the
time mean gives the constant field `c`, and for almost every time one gets (A.9),
`ℙ(K v) = c + ℙ J(Ω v) - ℙ L`. Are the terms of the equation the same in the two settings? The
agreement is proved here for the three terms that occur: the product with a coefficient, the
projected time mean of the residual, and the projected primitive at almost every time. The
operator `K - JΩ` on Hölder fields of paths is also defined here.

## The idea

A Hölder field `w` of paths has a class in `L²` of time and label whose slice at almost every
label `a` is the path `w(a)`. Two classes with the same slices at almost every label are
equal. If a coefficient acts on paths, at almost every label, as multiplication by a matrix
field `C(t, a)`, then the class of the product is the product of `C` with the class of `w`.
The integral of `w(a)` over `(0, T)` is a Hölder field of the label whose class in `L²` of the
torus is the time integral of the class of `w`; the same holds for the integral over `(0, t)`
and the slice at time `t` of the primitive, for almost every `t`. A projection of Hölder
fields that agrees with the Leray projection of `L²` can then be applied on both sides.

## Main results

* **definition** `TorusEuler.endpointMixedProductOperator`: for `T ≥ 0` and coefficients `Kmix`,
  `Ωmix` that are Hölder fields of operators on paths, the bounded operator `v ↦ K v - J(Ω v)`
  on Hölder fields of paths, with `J` the primitive in time.
* **lemma** `TorusEuler.endpointMixedToJoint_mul_of_action`: if `Cmix` acts on paths at almost
  every label as multiplication by a measurable, essentially bounded matrix field `C` on the
  product of `(0, T]` and the torus, then the class in `L²` of time and label of `Cmix v` is
  `C` times the class of `v`.
* **lemma** `TorusEuler.endpointMixedResidual_projectedMean_compat`: for a projection `P` of
  Hölder fields onto divergence-free Hölder fields that agrees with the Leray projection of
  `L²`, the Leray projection of `T⁻¹` times the time integral of the class of `r` is the class
  of `P` applied to `T⁻¹ ∫₀ᵀ r`.
* **lemma** `TorusEuler.endpointMixedProjectedPrimitive_compat`: for such a `P` and almost every
  time `t` of `(0, T]`, the Leray projection of the slice at `t` of the primitive of the class
  of `w` is the class of `P` applied to `∫₀ᵗ w`.

## Relations

The class of a Hölder field of paths is `TorusEuler.endpointMixedToJoint`
(`Euler.Torus.Endpoint.MixedEmbedding`); the primitive on these fields and its value at `T`
are `TorusEuler.endpointMixedIntegration` and `TorusEuler.endpointMixedToJoint_terminal`
(`Euler.Torus.Endpoint.MixedOperators`). The comparisons of products and primitives are
`TorusEuler.endpointMixedCoefficientMul_represents` and
`TorusEuler.endpointMixedPrimitive_eq_spatialSlice`
(`Euler.Torus.Endpoint.CoefficientCompatibility`). The weak objects are
`TorusEuler.endpointWeakSpatialProjection` (`Euler.Torus.Endpoint.WeakInstantaneous`),
`TorusEuler.endpointProductPrimitive` (`Euler.Torus.Endpoint.SpaceOperator`) and
`TorusEuler.endpointTorusTimeIntegral` (`Euler.Torus.Endpoint.MeanFubini`). The three lemmas
are used in `Euler.Torus.Endpoint.MixedTimeRecovery`, where
`TorusEuler.exists_endpointMixedTimeRecovery` derives (A.9) and the continuous representative
of the solution. `endpointMixedProductOperator` is the operator of the
projected problem in `Euler.Torus.Endpoint.MixedConcreteOperator`,
`Euler.Torus.Endpoint.JointHaarRegularity`, `Euler.Torus.Endpoint.PhysicalJetEstimates` and
`Euler.Torus.Endpoint.PhysicalMeanSolve`.

## What stays open

No equation is solved here. That a projection of Hölder fields agrees with the Leray
projection of `L²` is a hypothesis; it holds for
`TorusEuler.endpointStrongSpatialProjection`
(`TorusEuler.endpointStrongSpatialProjection_agrees_weak`,
`Euler.Torus.Endpoint.ConcreteProjection`). That a coefficient on paths acts as a matrix field
is a hypothesis as well; for the coefficients of a parent it is part of
`TorusEuler.EndpointPhysicalJets` (`Euler.Torus.Endpoint.PhysicalJetData`).
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TorusEuler

local notation "A" => UnitAddTorus (Fin 3)
local notation "ν" => unitTorusMeasure
local notation "μt" T => volume.restrict (Ioc (0 : ℝ) T)
local notation "H" => Lp Vec3 2 ν
local notation "Vt(" T ")" => Lp Vec3 2 (μt T)
local notation "W(" T ")" => HalfHolder A (Vt(T))
local notation "Op(" T ")" => HalfHolder A (Vt(T) →L[ℝ] Vt(T))
local notation "C½" => HalfHolder A Vec3

/-- The mixed coefficient and its joint product multiplier agree when their
actions on time paths agree at almost every label.

Let `C` be a measurable matrix field on the product of `(0, T]` and the torus, bounded by `M`
almost everywhere, and let `Cmix` be a Hölder field of operators on paths such that, at almost
every label `a`, `Cmix(a)` sends a path `f` to `t ↦ C(t, a) f(t)`. Then for every Hölder field
`v` of paths, the class in `L²` of time and label of `Cmix v` is the product of `C` with that
of `v`. This identifies the term `K v` of the equation in its two forms;
`Euler.Torus.Endpoint.MixedTimeRecovery` uses it for the slice of `K v` at almost every time.
The proof compares the slices at almost every label, which determine a class. -/
theorem endpointMixedToJoint_mul_of_action {T : ℝ}
    (C : ℝ × A → Vec3 →L[ℝ] Vec3) (hC : AEStronglyMeasurable C (endpointTorusMeasure T))
    {M : ℝ} (bC : ∀ᵐ q ∂endpointTorusMeasure T, ‖C q‖ ≤ M) (Cmix : Op(T))
    (hCm : ∀ᵐ a ∂ν, ∀ f : Vt(T), (fun t => HalfHolder.eval a Cmix f t)
      =ᵐ[μt T] fun t => C (t, a) (f t)) (v : W(T)) :
    endpointMixedToJoint T (Cmix.coefficientMul v) =
      endpointL2Multiplier C hC bC (endpointMixedToJoint T v) := by
  have h := endpointMixedCoefficientMul_represents Cmix C hC bC hCm v
    (endpointMixedToJoint T v) (endpointMixedToJoint_apply_ae v)
  apply endpointJoint_eq_of_slices
  filter_upwards [endpointMixedToJoint_apply_ae (Cmix.coefficientMul v), h] with a ha hb
  exact ha.symm.trans hb

/-- In mixed coordinates the ambient coefficient of (A.9) is (K-JOmega).

For `T ≥ 0` and two Hölder fields `Kmix`, `Ωmix` of operators on paths, it is the bounded
operator `v ↦ Kmix v - J(Ωmix v)` on Hölder fields of the label with values in paths, where `J`
is the primitive in time. This is the operator `B = K - JΩ` of the proof of Theorem A.1 of the
paper; the projected problem is `ℙ𝒬(B v + L) = 0`. It equals multiplication by the coefficient
`endpointMixedPathCoefficient`. -/
noncomputable def endpointMixedProductOperator {T : ℝ} (hT : 0 ≤ T)
    (Kmix Ωmix : Op(T)) : W(T) →L[ℝ] W(T) :=
  Kmix.coefficientMul - (endpointMixedIntegration hT).comp Ωmix.coefficientMul

/-- The time-averaged projected residual agrees with the embedding of its
spatial half-Hölder representative.

Let `T ≥ 0`, and let `P` be a bounded map from the Hölder fields on the torus to the
divergence-free ones whose class in `L²` is the Leray projection of the class of its argument.
For a Hölder field `r` of paths with class `ρ` in `L²` of time and label, the Leray projection
of `T⁻¹ ∫₀ᵀ ρ dt` is the class of `P (T⁻¹ ∫₀ᵀ r)`. With `r = B v + L` this identifies the
constant field `c = ℙ ∫ (B v + L) dt` of the proof of Theorem A.1 of the paper, computed in
`L²`, with a divergence-free Hölder field; `exists_endpointMixedTimeRecovery` uses it. The
proof is the agreement of the two time integrals, `endpointMixedToJoint_terminal`. -/
theorem endpointMixedResidual_projectedMean_compat {T : ℝ} (hT : 0 ≤ T)
    (P : C½ →L[ℝ] endpointHalfHolderSolenoidal)
    (hP : ∀ f, endpointWeakSpatialProjection (endpointHalfHolderToL2 f) =
      endpointSolenoidalEmbedding (P f))
    (r : W(T)) :
    endpointWeakSpatialProjection (T⁻¹ • endpointTorusTimeIntegral hT (endpointMixedToJoint T r)) =
      endpointSolenoidalEmbedding
        (P (T⁻¹ • HalfHolder.map (endpointPrimitiveEvaluation ⟨T, hT, le_rfl⟩) r)) := by
  rw [← endpointMixedToJoint_terminal hT r, ← map_smul, hP]

/-- The projected mixed primitive agrees with the weak primitive in (A.9)
at almost every time in the slab.

Let `T ≥ 0` and let `P` be as in `endpointMixedResidual_projectedMean_compat`. For a Hölder
field `w` of paths and almost every time `t` of `(0, T]`, the Leray projection of the slice at
`t` of the primitive in time of the class of `w` is the class of `P (∫₀ᵗ w)`. With `w = Ω v`
this identifies the term `ℙ J(Ω v)` of (A.9) of the paper with a curve of divergence-free
Hölder fields, which is continuous in time; `exists_endpointMixedTimeRecovery` uses it. The
proof is `endpointMixedPrimitive_eq_spatialSlice` followed by the agreement of the two
projections. -/
theorem endpointMixedProjectedPrimitive_compat {T : ℝ} (hT : 0 ≤ T)
    (P : C½ →L[ℝ] endpointHalfHolderSolenoidal)
    (hP : ∀ f, endpointWeakSpatialProjection (endpointHalfHolderToL2 f) =
      endpointSolenoidalEmbedding (P f))
    (w : W(T)) :
    ∀ᵐ t ∂μt T, ∃ ht : t ∈ Icc (0 : ℝ) T,
      endpointWeakSpatialProjection
        (endpointSpatialSlice (endpointProductPrimitive ν hT (endpointMixedToJoint T w)) t) =
          endpointSolenoidalEmbedding (P (HalfHolder.map (endpointPrimitiveEvaluation ⟨t, ht⟩) w)) := by
  filter_upwards [endpointMixedPrimitive_eq_spatialSlice hT w (endpointMixedToJoint T w)
    (endpointMixedToJoint_apply_ae w)] with t ht
  obtain ⟨ht, heq⟩ := ht
  refine ⟨ht, ?_⟩
  rw [← heq, hP]

end TorusEuler
