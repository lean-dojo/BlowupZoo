/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointCoefficientCompatibility.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.RecoverTime
public import Euler.Torus.Endpoint.SpaceCompatibility
public import Euler.Torus.Endpoint.SpaceOperator

/-!
# Multiplication by a coefficient and the time primitive, in Hölder form and in `L²` form

Multiplication by a Hölder coefficient `K` and the primitive in time act on Hölder fields and on
`L²`, and the two forms agree. By `TorusEuler.endpointCompressedCoefficient_compat`, if a projection
of Hölder fields and one of `L²` onto divergence-free fields agree under the embedding into `L²`,
then so do the projected products `P (K v)` for divergence-free Hölder fields `v`.
`Euler.Torus.Endpoint.RecoveryAssembly` uses it to pass the inverse at a fixed time from the Hölder
space to `L²`.

## Motivation

The proof of Theorem A.1 of the paper (Appendix A, the subsection on recovering the velocity at
each time) treats the projected equation `P Q (B v + L) = 0`, with `B v = K v - ∫₀ᵗ Ω v`, in two
settings. In `L²` of time and label, coercivity gives a weak solution and the equation (A.9) at
almost every time. In spaces of Hölder fields the estimate (A.3) is proved. Are the operators of
the equation the same in both settings? This module proves it for the two operations that make up
`B`: multiplication by a Hölder coefficient and the primitive in time. Theorem A.1 gives
Theorem 4.2, the inverse that selects the mean corrections.

## The idea

A Hölder field `K` of linear maps multiplies a Hölder field `v` at each point,
`(K v)(x) = K(x) v(x)`, and the product is again a Hölder field, with norm at most `2 ‖K‖ ‖v‖`
(`HalfHolder.coefficientMul`). The same field `K` multiplies classes of `L²` functions on the
torus, and the class of the product of two Hölder fields is the product of the classes. If `⟨K(a) z, z⟩ ≥ κ |z|²` at every label, the
same inequality holds in `L²` after integration, so by the theorem of Lax and Milgram
`v ↦ P (K v)` is invertible on the divergence-free fields of `L²`.

A field of the mixed space gives at each label a path in `L²` of time. Suppose these paths are
the slices at fixed label of an `L²` function of time and label. Then the integral of the paths
from `0` to `t` is, as a function of the label, the slice at time `t` of the primitive in time of
that function, and at `t = T` it is its time integral. Multiplication by an operator that acts on
paths as a matrix at each time passes to the `L²` function in the same way.

## Main results

* **definition** `TorusEuler.endpointWeakCoefficient`: multiplication by a half-Hölder field of
  matrices on `L²` of the torus with values in `ℝ³`.
* **definition** `TorusEuler.endpointWeakCoefficientEquiv`: if `κ ‖z‖² ≤ ⟨K(a) z, z⟩` for all
  labels `a` and vectors `z`, with `κ > 0`, then multiplication by `K` followed by the orthogonal
  projection is a continuous linear equivalence of the weakly divergence-free fields of `L²`.
* **lemma** `TorusEuler.endpointCompressedCoefficient_compat`: if a projection of Hölder fields
  onto divergence-free Hölder fields and a projection of `L²` onto divergence-free `L²` fields
  agree under the embedding of Hölder fields into `L²`, then the two projected products
  `P (K v)` agree for every divergence-free Hölder field `v`.
* **lemma** `TorusEuler.endpointMixedPrimitive_terminal_eq_timeIntegral` and
  `TorusEuler.endpointMixedPrimitive_eq_spatialSlice`: for a mixed field `w` whose paths are the
  slices of an `L²` function `v` of time and label, and `T ≥ 0`: the primitive of `w` at time `T`
  is the time integral of `v`, and at almost every time `t` in `(0, T]` the primitive of `w` at
  `t` is the slice at `t` of the primitive of `v`.
* **lemma** `TorusEuler.endpointMixedCoefficientMul_represents`: if a half-Hölder field `Ω` of
  operators on paths acts, at almost every label `a`, as `t ↦ ω(t, a)` for a bounded measurable
  field of matrices `ω`, and `w` represents `v` as above, then `Ω w` represents the product of
  `ω` and `v` in `L²`.

## Relations

The half-Hölder space, its evaluation and `TorusEuler.HalfHolder.ofBound` are in
`Euler.Torus.Endpoint.HalfHolderSpace`. The `L²` multiplication is
`TorusEuler.endpointL2Multiplier` (`Euler.Torus.Endpoint.L2Multiplier`), the inversion on a
closed subspace is `TorusEuler.projectedHilbertEquiv`
(`Euler.Torus.Endpoint.ProjectedHilbertInverse`), the
embedding `TorusEuler.endpointHalfHolderToL2` and the two divergence-free subspaces are in
`Euler.Torus.Endpoint.SpaceCompatibility`, and the primitives are
`TorusEuler.endpointPrimitiveEvaluation` (`Euler.Torus.Endpoint.RecoverTime`) and
`TorusEuler.endpointProductPrimitive` (`Euler.Torus.Endpoint.SpaceOperator`).

The product `TorusEuler.HalfHolder.coefficientMul` and its bound
`TorusEuler.HalfHolder.norm_coefficientMul_le` are defined with the space, in
`Euler.Torus.Endpoint.HalfHolderSpace`. It is the multiplication of the whole Hölder theory of
this folder: the freezing argument (`Euler.Torus.Endpoint.FreezingSolvability`), the path operator `K - ∫ Ω`
(`Euler.Torus.Endpoint.MixedConcreteOperator`), the statements of Lemma A.2 and Theorem A.1 in
`Euler.Torus.Paper.AppendixAFreezingHolder` and `Euler.Torus.Paper.AppendixAInverse`, and the
mean estimates of the folder `Terminal/` use it. `Euler.Torus.Endpoint.RecoveryAssembly` uses
`endpointWeakCoefficientEquiv` and `endpointCompressedCoefficient_compat` to identify the weak
velocity with its representative that is continuous in time.
`Euler.Torus.Endpoint.MixedOperators` and `Euler.Torus.Endpoint.StrongWeakAgreement` use the
lemmas on the primitive and `endpointMixedCoefficientMul_represents`.

## What stays open

The lemmas on representation take as a hypothesis that the mixed field and the `L²` function
have the same slices; `TorusEuler.endpointMixedToJoint_apply_ae` in
`Euler.Torus.Endpoint.MixedEmbedding` supplies it. The agreement of the two projections in
`endpointCompressedCoefficient_compat` is a hypothesis here and is proved for the Leray
projections in `Euler.Torus.Endpoint.ConcreteProjection`. The coefficient `K` is an arbitrary
half-Hölder field: nothing in this module is about the kinetic and vorticity coefficients of a
flow.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TorusEuler

local notation "A" => UnitAddTorus (Fin 3)
local notation "H" => Lp Vec3 2 unitTorusMeasure
local notation "C½" => HalfHolder A Vec3
local notation "K½" => HalfHolder A (Vec3 →L[ℝ] Vec3)
local notation "timeVolume" T => volume.restrict (Ioc (0 : ℝ) T)
local notation "Vtime(" T ")" => Lp Vec3 2 (timeVolume T)

/-- A half-Hölder field of matrices on the torus is measurable for the Haar measure, since it is
continuous. -/
theorem endpointHalfHolderCoefficient_aestronglyMeasurable (K : K½) :
    AEStronglyMeasurable (fun a => HalfHolder.eval a K) unitTorusMeasure :=
  K.val.1.continuous.aestronglyMeasurable

/-- The values of a half-Hölder field of matrices on the torus are bounded by its norm. -/
theorem endpointHalfHolderCoefficient_ae_bound (K : K½) :
    ∀ᵐ a ∂unitTorusMeasure, ‖HalfHolder.eval a K‖ ≤ ‖K‖ :=
  ae_of_all _ (halfHolder_eval_bounds (K := K)).1

/-- The ambient weak coefficient operator associated to a spatial half-Hölder
operator field: multiplication by the field of matrices `K` on `L²` of the torus with values in
`ℝ³`, for the Haar measure. It is the `L²` form of `HalfHolder.coefficientMul`, and
`Euler.Torus.Endpoint.RecoveryAssembly` uses it for the equation `P (K(t) v) = g(t)` at a fixed
time. -/
noncomputable def endpointWeakCoefficient (K : K½) : H →L[ℝ] H :=
  endpointL2Multiplier (fun a => HalfHolder.eval a K)
    (endpointHalfHolderCoefficient_aestronglyMeasurable K)
    (endpointHalfHolderCoefficient_ae_bound K)

/-- The weak coefficient operator multiplies an `L²` class by `K(a)` at almost every label `a`. -/
theorem endpointWeakCoefficient_apply_ae (K : K½) (v : H) :
    (fun a => endpointWeakCoefficient K v a) =ᵐ[unitTorusMeasure]
      fun a => HalfHolder.eval a K (v a) :=
  endpointL2Multiplier_apply_ae _ (endpointHalfHolderCoefficient_aestronglyMeasurable K)
    (endpointHalfHolderCoefficient_ae_bound K) v

/-- Pointwise ellipticity of the kinetic coefficient implies ellipticity
of its weak multiplication operator with the same constant. -/
theorem endpointWeakCoefficient_coercive (K : K½) {κ : ℝ}
    (hK : ∀ a (z : Vec3), κ * ‖z‖ ^ 2 ≤ ⟪HalfHolder.eval a K z, z⟫_ℝ) (v : H) :
    κ * ‖v‖ ^ 2 ≤ ⟪endpointWeakCoefficient K v, v⟫_ℝ := by
  have hh := L2.integrable_inner (𝕜 := ℝ) v v
  have hw := L2.integrable_inner (𝕜 := ℝ) (endpointWeakCoefficient K v) v
  rw [← real_inner_self_eq_norm_sq v, L2.inner_def, L2.inner_def, ← integral_const_mul]
  apply integral_mono_ae (hh.const_mul κ) hw
  filter_upwards [endpointWeakCoefficient_apply_ae K v] with a ha
  rw [ha, real_inner_self_eq_norm_sq]
  exact hK a (v a)

/-- The projected weak fixed-time equation is invertible under the pointwise
ellipticity hypothesis on the kinetic coefficient: if `κ ‖z‖² ≤ ⟨K(a) z, z⟩` for every label `a`
and every vector `z`, with `κ > 0`, then the map `v ↦ P (K v)`, multiplication by `K` followed by
the orthogonal projection `P` onto the weakly divergence-free fields of `L²`, is a continuous
linear equivalence of that subspace. `Euler.Torus.Endpoint.RecoveryAssembly` uses its injectivity
to identify the weak velocity at almost every time with the continuous representative, the step
after (A.9) in the paper. The equivalence is `projectedHilbertEquiv`, the theorem of Lax and
Milgram on a closed subspace, applied to `endpointWeakCoefficient_coercive`. -/
noncomputable def endpointWeakCoefficientEquiv (K : K½) {κ : ℝ} (hκ : 0 < κ)
    (hK : ∀ a (z : Vec3), κ * ‖z‖ ^ 2 ≤ ⟪HalfHolder.eval a K z, z⟫_ℝ) :
    endpointSpatialSolenoidal ≃L[ℝ] endpointSpatialSolenoidal :=
  projectedHilbertEquiv endpointSpatialSolenoidal isClosed_endpointSpatialSolenoidal
    (endpointWeakCoefficient K) hκ
    fun v => endpointWeakCoefficient_coercive K hK (v : H)

/-- The equivalence acts as the compressed operator: include the divergence-free field in `L²`,
multiply by `K`, and project orthogonally back. -/
theorem endpointWeakCoefficientEquiv_apply (K : K½) {κ : ℝ} (hκ : 0 < κ)
    (hK : ∀ a (z : Vec3), κ * ‖z‖ ^ 2 ≤ ⟪HalfHolder.eval a K z, z⟫_ℝ)
    (v : endpointSpatialSolenoidal) :
    endpointWeakCoefficientEquiv K hκ hK v =
      projectedHilbertOperator endpointSpatialSolenoidal isClosed_endpointSpatialSolenoidal
        (endpointWeakCoefficient K) v :=
  projectedHilbertEquiv_apply _ _ _ _ _ _

/-- Pointwise multiplication commutes with the embedding into spatial Haar L². -/
theorem endpointHalfHolderToL2_coefficientMul (K : K½) (v : C½) :
    endpointHalfHolderToL2 (K.coefficientMul v) =
      endpointWeakCoefficient K (endpointHalfHolderToL2 v) := by
  apply Lp.ext
  filter_upwards [endpointHalfHolderToL2_apply_ae (K.coefficientMul v),
    endpointHalfHolderToL2_apply_ae v, endpointWeakCoefficient_apply_ae K (endpointHalfHolderToL2 v)]
    with a hmul hv hweak
  rw [hmul, hweak, hv, HalfHolder.eval_coefficientMul]

/-- If the spatial projection agrees on strong fields, so do the resulting
projected fixed-time coefficient equations. Precisely: let `P` map half-Hölder fields to weakly
divergence-free half-Hölder fields and `Pweak` map `L²` to its weakly divergence-free subspace,
and suppose that `Pweak` of the class of `v` is the class of `P v` for every half-Hölder `v`.
Then for every divergence-free half-Hölder `v` the class of `P (K v)` is `Pweak` of the product
of `K` and the class of `v`. `Euler.Torus.Endpoint.RecoveryAssembly` uses it to pass the
fixed-time inverse from the Hölder space to `L²`. The proof is
`endpointHalfHolderToL2_coefficientMul` followed by the hypothesis. -/
theorem endpointCompressedCoefficient_compat
    (K : K½) (P : C½ →L[ℝ] endpointHalfHolderSolenoidal)
    (Pweak : H →L[ℝ] endpointSpatialSolenoidal)
    (hP : ∀ v, Pweak (endpointHalfHolderToL2 v) = endpointSolenoidalEmbedding (P v))
    (v : endpointHalfHolderSolenoidal) :
    Pweak (endpointWeakCoefficient K ((endpointSolenoidalEmbedding v : endpointSpatialSolenoidal) : H)) =
      endpointSolenoidalEmbedding (P (K.coefficientMul (v : C½))) := by
  change Pweak (endpointWeakCoefficient K (endpointHalfHolderToL2 (v : C½))) = _
  rw [← endpointHalfHolderToL2_coefficientMul]
  exact hP _

/-- When a mixed field represents the time paths of a joint field, their
primitives agree as spatial representatives at each time on the closed slab. -/
theorem endpointMixedPrimitive_apply_ae {T : ℝ}
    (w : HalfHolder A (Vtime(T))) (v : EndpointTorusL2 T)
    (hw : ∀ᵐ a ∂unitTorusMeasure,
      (fun s => HalfHolder.eval a w s) =ᵐ[timeVolume T] fun s => v (s, a))
    (t : Icc (0 : ℝ) T) :
    (endpointHalfHolderToL2 (HalfHolder.map (endpointPrimitiveEvaluation t) w) : A → Vec3)
      =ᵐ[unitTorusMeasure] fun a => endpointPrimitive (fun s => v (s, a)) t := by
  filter_upwards [endpointHalfHolderToL2_apply_ae
    (HalfHolder.map (endpointPrimitiveEvaluation t) w), hw] with a ha hwa
  rw [ha, HalfHolder.eval_map, endpointPrimitiveEvaluation_apply]
  exact endpointPrimitive_congr_ae hwa t.property

/-- The terminal value of the strong primitive is the time integral of the
joint field in the weak spatial space. Here `T ≥ 0`, `w` is a half-Hölder field on the torus with
values in the paths `L²((0, T]; ℝ³)`, `v` is an `L²` function of time and label, and at almost
every label the path of `w` is the slice of `v`. Then the field `a ↦ ∫₀ᵀ w(a)`, as a class of
`L²` of the torus, is the time integral of `v`. `Euler.Torus.Endpoint.MixedOperators` applies it
to the embedding of a mixed field into `L²` of time and label, where the left side is the
displacement at the final time. It is `endpointMixedPrimitive_apply_ae` at `t = T`. -/
theorem endpointMixedPrimitive_terminal_eq_timeIntegral {T : ℝ} (hT : 0 ≤ T)
    (w : HalfHolder A (Vtime(T))) (v : EndpointTorusL2 T)
    (hw : ∀ᵐ a ∂unitTorusMeasure,
      (fun s => HalfHolder.eval a w s) =ᵐ[timeVolume T] fun s => v (s, a)) :
    endpointHalfHolderToL2
      (HalfHolder.map (endpointPrimitiveEvaluation ⟨T, hT, le_rfl⟩) w) =
        endpointTorusTimeIntegral hT v := by
  apply Lp.ext
  exact (endpointMixedPrimitive_apply_ae w v hw ⟨T, hT, le_rfl⟩).trans
    (endpointTorusTimeIntegral_apply_ae hT v).symm

/-- On almost every time slice the joint L² primitive agrees with the primitive
of the corresponding mixed half-Hölder field: for `T ≥ 0`, a half-Hölder field `w` with values in
the paths `L²((0, T]; ℝ³)` and an `L²` function `v` of time and label with the same slices at
almost every label, the field `a ↦ ∫₀ᵗ w(a)` is, for almost every `t` in `(0, T]`, the slice at
time `t` of the primitive in time of `v`. `Euler.Torus.Endpoint.StrongWeakAgreement` uses it for
the term `∫₀ᵗ Ω v` of the equation (A.9). The proof combines `endpointMixedPrimitive_apply_ae`
with Fubini's theorem for the primitive of `v`. -/
theorem endpointMixedPrimitive_eq_spatialSlice {T : ℝ} (hT : 0 ≤ T)
    (w : HalfHolder A (Vtime(T))) (v : EndpointTorusL2 T)
    (hw : ∀ᵐ a ∂unitTorusMeasure,
      (fun s => HalfHolder.eval a w s) =ᵐ[timeVolume T] fun s => v (s, a)) :
    ∀ᵐ t ∂timeVolume T, ∃ ht : t ∈ Icc (0 : ℝ) T,
      endpointHalfHolderToL2 (HalfHolder.map (endpointPrimitiveEvaluation ⟨t, ht⟩) w) =
      endpointSpatialSlice (endpointProductPrimitive unitTorusMeasure hT v) t := by
  let Jv : EndpointTorusL2 T := endpointProductPrimitive unitTorusMeasure hT v
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc,
    endpointSpatialSlice_apply_ae Jv, Measure.ae_ae_of_ae_prod
      (endpointProductPrimitive_apply_ae unitTorusMeasure hT v)] with t ht hs hj
  have hja : (fun a => Jv (t, a)) =ᵐ[unitTorusMeasure]
      fun a => endpointPrimitive (fun s => v (s, a)) t := hj
  refine ⟨Ioc_subset_Icc_self ht, Lp.ext ?_⟩
  exact (endpointMixedPrimitive_apply_ae w v hw ⟨t, Ioc_subset_Icc_self ht⟩).trans
    (hja.symm.trans hs.symm)

/-! The pointwise identification for mixed multiplication is independent of
the construction and regularity of the label-to-operator map. -/

/-- A mixed coefficient calculus agrees with joint multiplication whenever
its action on each time path agrees almost everywhere with the joint coefficient. Precisely: let
`Ω` be a half-Hölder field on the torus of bounded operators on the paths `L²((0, T]; ℝ³)` and
`ω` an essentially bounded measurable field of matrices on time and label such that, at almost
every label `a`, `Ω(a)` sends every path `f` to `t ↦ ω(t, a) f(t)`. If a mixed field `w` and an
`L²` function `v` of time and label have the same slices at almost every label, then so have
`Ω w` and the product of `ω` and `v`. `Euler.Torus.Endpoint.StrongWeakAgreement` uses it to carry
the products `K v` and `Ω v` from the mixed space to `L²`. The proof evaluates both products at
almost every label and time. -/
theorem endpointMixedCoefficientMul_represents {T : ℝ}
    (Ω : HalfHolder A (Vtime(T) →L[ℝ] Vtime(T)))
    (ω : ℝ × A → Vec3 →L[ℝ] Vec3)
    (hω : AEStronglyMeasurable ω (endpointTorusMeasure T)) {Cω : ℝ}
    (bω : ∀ᵐ q ∂endpointTorusMeasure T, ‖ω q‖ ≤ Cω)
    (hΩ : ∀ᵐ a ∂unitTorusMeasure, ∀ f : Vtime(T),
      (fun t => HalfHolder.eval a Ω f t) =ᵐ[timeVolume T] fun t => ω (t, a) (f t))
    (w : HalfHolder A (Vtime(T))) (v : EndpointTorusL2 T)
    (hw : ∀ᵐ a ∂unitTorusMeasure,
      (fun s => HalfHolder.eval a w s) =ᵐ[timeVolume T] fun s => v (s, a)) :
    ∀ᵐ a ∂unitTorusMeasure,
      (fun t => HalfHolder.eval a (Ω.coefficientMul w) t) =ᵐ[timeVolume T]
        fun t => endpointL2Multiplier ω hω bω v (t, a) := by
  have hjoint := ae_endpointTimeSlice_congr (endpointL2Multiplier_apply_ae ω hω bω v)
  filter_upwards [hΩ, hw, hjoint] with a ha hwa hja
  filter_upwards [ha (HalfHolder.eval a w), hwa, hja] with t ht hwt hjt
  rw [HalfHolder.eval_coefficientMul, ht, hwt, hjt]

end TorusEuler
