/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointConcreteInverses.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.ConcreteProjection
public import Euler.Torus.Endpoint.FreezingConcreteSolvability
public import Euler.Torus.Endpoint.StrongWeakAgreement
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The two inverses of Lemma A.2 for the Leray projections

For a field `K` of matrices on the torus with Lipschitz constant `L` and `μ ‖v‖² ≤ ⟨K(a) v, v⟩`,
`μ > 0`, the map `v ↦ P (K v)` is invertible on the Hölder fields of exponent `1/2` fixed by the
Leray projection `P`. This is `TorusEuler.exists_endpointSpatialLerayInverse`, and the inverse has
norm at most `C (4 + μ⁻¹ + sup ‖K‖ + L)^145` with an absolute `C`.
`TorusEuler.exists_endpointMixedLerayInverse_uniform` is the version for path-valued fields, with
one `C` for all `T > 0`. `Euler.Torus.Endpoint.InstantaneousInverse` and
`Euler.Torus.Endpoint.PhysicalInverseCaps` use them.

## Motivation

Lemma A.2 of the paper (Appendix A) states that `v ↦ R (B v)` is an isomorphism of the projected
Hölder space `R C^{0,1/2}(𝕋³; H)`, with a bound (A.5) that is a power of
`2 + μ⁻¹ + ‖B‖_{C¹}`, in two cases: `H = ℝ³` with `R = P`, the Leray projection, and
`H = L²(I; ℝ³)` with `R = P Q`, where `Q` subtracts the time mean. Here `B` is a field of
operators on `H` that is coercive with constant `μ` at every label. This module proves both
cases for the Leray projections of the library and derives the solution of the projected
equation `R (B v + f) = 0`. The first case inverts `v ↦ P (K(t) v)` at a fixed time, as in the
last assertion of Theorem 4.2. The second gives the estimate (A.8) in the proof of Theorem A.1.
These are the concrete spatial and path-valued versions of the freezing inverse of Appendix A.

## The idea

The analysis is in earlier modules. The freezing argument (localization near a label, absorption
of the lower-order term, continuation from the identity) is proved for an abstract projection
and coefficient, given frozen multipliers with uniform bounds. The frozen multipliers are built
for every projection whose symbol is an orthogonal projection, homogeneous of degree zero, with
five bounded derivatives on an annulus. Here the two Leray projections are inserted. Their
symbols are the angular Leray symbol and its version on paths; they are idempotent, act on
Fourier coefficients by their symbols, and are symmetric for the `L²` pairing with projected
fields. In the path case coercivity is asked only on paths with time integral zero. This is
enough, because the symbol maps into such paths and every projected field takes values in them.
The constant is the same for every length `T > 0` of the time interval. Once the compression
`v ↦ R (B v)` has the inverse `e⁻¹` on projected fields, `v = e⁻¹ (-R f)` solves
`R (B v + f) = 0` with `‖v‖ ≤ ‖e⁻¹‖ ‖R f‖`.

## Main results

* **lemma** `TorusEuler.exists_endpointSpatialLerayInverse`: there is an absolute `C ≥ 0` such
  that for every half-Hölder field `K` of matrices on the torus that is Lipschitz with constant
  `L ≥ 0` and satisfies `μ ‖v‖² ≤ ⟨K(a) v, v⟩` for all `a`, `v`, with `μ > 0`, the map
  `v ↦ P (K v)` is a continuous linear equivalence of the fields fixed by `P`, and its inverse
  has norm at most `C (4 + μ⁻¹ + sup ‖K‖ + L)^145`.
* **lemma** `TorusEuler.exists_endpointMixedLerayInverse_uniform`: the same with one constant
  `C` for all `T > 0`, for half-Hölder fields `B` of bounded operators on the paths
  `L²((0, T]; ℝ³)` and the projection `R = P Q`, where coercivity is asked on paths with time
  integral zero.
* **lemma** `TorusEuler.exists_endpointMixedLerayInverse`: the same statement for one `T > 0`.
* **lemma** `TorusEuler.exists_endpointStrongMixedSolve_uniform`: under the same hypotheses, for
  every path-valued half-Hölder field `f` there is `v` with `R v = v`, `R (B v + f) = 0` and
  `‖v‖ ≤ C (4 + μ⁻¹ + sup ‖B‖ + L)^145 ‖R f‖`, with one `C` for all `T > 0`.
* **lemma** `TorusEuler.exists_endpointStrongMixedSolve`: the same statement for one `T > 0`.
* **lemma** `TorusEuler.endpointStrongSpatialLeray_fixedSpace`: the fields fixed by `P` are the
  weakly divergence-free half-Hölder fields.

## Relations

`exists_endpointSpatialLerayInverse` is `TorusEuler.exists_concrete_freezingCompressionEquiv`
and `exists_endpointMixedLerayInverse_uniform` is
`TorusEuler.exists_uniform_concrete_freezingCompressionEquiv`
(`Euler.Torus.Endpoint.FreezingConcreteSolvability`), applied to the symbols
`TorusEuler.angularLeray` and `TorusEuler.angularTimeLeray`
(`Euler.Torus.Endpoint.AngularLeraySymbol`) with the jet bounds
`TorusEuler.exists_angularProjection_annular_fiveJets`
(`Euler.Torus.Endpoint.FreezingConcreteMultipliers`) and to the projections
`TorusEuler.endpointStrongSpatialLeray` and `TorusEuler.endpointStrongMixedLeray`
(`Euler.Torus.Endpoint.ConcreteProjection`). The two statements for one `T` are corollaries of
the uniform ones, and the two solves are corollaries of the two inverses.
`Euler.Torus.Endpoint.InstantaneousInverse` uses the spatial inverse at each time of a slab.
`Euler.Torus.Endpoint.PhysicalMeanSolve` and `Euler.Torus.Endpoint.PhysicalInverseCaps` use the
path-valued inverse and solve for the mean correction. `Euler.Torus.Paper.AppendixAFreezing`
turns both inverses into the statements of Lemma A.2, and
`Euler.Torus.Terminal.MeanSpatialInverse` uses `endpointStrongSpatialLeray_fixedSpace` for the
auxiliary theorem.

## What stays open

The coefficient is measured by its supremum and a Lipschitz constant in the label; the form of
the paper, with the `C¹` norm, is derived in `Euler.Torus.Paper.AppendixAFreezingHolder`. The
power `145` is explicit and the constant `C` is not computed. The statements are for the space
`C^{0,1/2}`: the assertion of Lemma A.2 for `C^{k,1/2}`, `k ≥ 1`, is prepared in
`Euler.Torus.Endpoint.ConcreteSpatialBootstrap`. The coercivity and the Lipschitz bound of the
coefficient `K - ∫ Ω` of a flow are hypotheses here; `Euler.Torus.Endpoint.MixedConcreteOperator`
proves them.
-/

@[expose] public section

open ContinuousLinearMap MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "TimePaths(" T ")" => Lp Vec3 2 (volume.restrict (Ioc (0 : ℝ) T))
local notation "SpatialFixed" => freezingFixedSpace endpointStrongSpatialLeray
local notation "MixedFixed(" T ")" => freezingFixedSpace (endpointStrongMixedLeray T)

/-- The half-Hölder fields fixed by the Leray projection `endpointStrongSpatialLeray` are the
weakly divergence-free half-Hölder fields. So the inverses of this module act on the space
`endpointHalfHolderSolenoidal` of the fixed-time theory, which is how
`Euler.Torus.Endpoint.InstantaneousInverse` restates them. It is
`endpointStrongSpatialLeray_fixed_iff` read as an equality of subspaces. -/
theorem endpointStrongSpatialLeray_fixedSpace :
    SpatialFixed = endpointHalfHolderSolenoidal := by
  apply Submodule.ext
  intro u
  rw [mem_freezingFixedSpace, endpointStrongSpatialLeray_fixed_iff]

/-- At a fixed time the actual real Leray compression of a positive Lipschitz
coefficient has a bounded inverse on the solenoidal half-Hölder fields. This is the first case of
Lemma A.2. There is an absolute constant `C ≥ 0` such that, for every half-Hölder field `K` of
matrices on the torus with `‖K(a) - K(b)‖ ≤ L dist(a, b)` and `μ ‖v‖² ≤ ⟨K(a) v, v⟩`, where
`μ > 0` and `L ≥ 0`, the compression `v ↦ P (K v)` is a continuous linear equivalence `e` of the
fields fixed by the Leray projection `P`, and `‖e⁻¹‖ ≤ C (4 + μ⁻¹ + sup ‖K‖ + L)^145`.
`Euler.Torus.Endpoint.InstantaneousInverse` applies it to the kinetic coefficient at each time,
and `Euler.Torus.Paper.AppendixAFreezing` derives the statement of the paper. The proof inserts
the symbol `angularLeray` and the projection `endpointStrongSpatialLeray` into
`exists_concrete_freezingCompressionEquiv`. -/
theorem exists_endpointSpatialLerayInverse :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (K : HalfHolder A (Vec3 →L[ℝ] Vec3)) {μ L : ℝ}, 0 < μ → 0 ≤ L →
      (∀ a b, ‖HalfHolder.eval a K - HalfHolder.eval b K‖ ≤ L * dist a b) →
      (∀ a v, μ * ‖v‖ ^ 2 ≤ ⟪HalfHolder.eval a K v, v⟫_ℝ) →
      ∃ e : SpatialFixed ≃L[ℝ] SpatialFixed,
        (e : SpatialFixed →L[ℝ] SpatialFixed) =
          freezingCompression endpointStrongSpatialLeray K.coefficientMul
            endpointStrongSpatialLeray_idempotent ∧
        ‖(e.symm : SpatialFixed →L[ℝ] SpatialFixed)‖ ≤
          C * (4 + μ⁻¹ + ‖K.val.1‖ + L) ^ 145 := by
  obtain ⟨J, hJ, hspace, _⟩ := exists_angularProjection_annular_fiveJets
  obtain ⟨C, hC, hsolve⟩ := exists_concrete_freezingCompressionEquiv
    endpointSpatialComplexification angularLeray contDiffOn_angularLeray
    (fun _ hc ξ _ => angularLeray_pos_smul hc ξ) angularLeray_isSymmetricProjection
    (norm_angularLeray_le 0) hJ (fun n hn ξ hl _ => hspace n hn ξ hl) endpointStrongSpatialLeray
    endpointStrongSpatialLeray_idempotent endpointStrongSpatialLeray_complexCoefficient
    endpointStrongSpatialLeray_pairing
  exact ⟨C, hC, fun K _ _ hμ hL hLip hK =>
    hsolve K hμ hL hLip (fun a _ v _ => hK a v) (fun _ a => hK a _)⟩

set_option maxHeartbeats 3200000 in
/-- The mixed freezing inverse has one polynomial prefactor for every positive slab duration.
This is the second case of Lemma A.2. There is an absolute constant `C ≥ 0` such that, for every
`T > 0` and every half-Hölder field `B` on the torus of bounded operators on the paths
`L²((0, T]; ℝ³)` with `‖B(a) - B(b)‖ ≤ L dist(a, b)` and `μ ‖v‖² ≤ ⟨B(a) v, v⟩` for all paths
`v` with time integral zero, where `μ > 0` and `L ≥ 0`, the compression `v ↦ R (B v)` is a
continuous linear equivalence `e` of the fields fixed by `R = endpointStrongMixedLeray T`, and
`‖e⁻¹‖ ≤ C (4 + μ⁻¹ + sup ‖B‖ + L)^145`. `Euler.Torus.Endpoint.PhysicalInverseCaps` uses it for
the bound of the mean correction that does not depend on the length of the time interval. The
proof inserts the symbol `angularTimeLeray T` into
`exists_uniform_concrete_freezingCompressionEquiv`; coercivity on the range of the symbol and on
the values of projected fields holds because these paths have time integral zero. -/
theorem exists_endpointMixedLerayInverse_uniform :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {T : ℝ} (hT : 0 < T) (B : HalfHolder A (TimePaths(T) →L[ℝ] TimePaths(T))) {μ L : ℝ}, 0 < μ → 0 ≤ L →
      (∀ a b, ‖HalfHolder.eval a B - HalfHolder.eval b B‖ ≤ L * dist a b) →
      (∀ a v, endpointIntegral T v = 0 → μ * ‖v‖ ^ 2 ≤ ⟪HalfHolder.eval a B v, v⟫_ℝ) →
      ∃ e : MixedFixed(T) ≃L[ℝ] MixedFixed(T),
        (e : MixedFixed(T) →L[ℝ] MixedFixed(T)) =
          freezingCompression (endpointStrongMixedLeray T) B.coefficientMul
            (endpointStrongMixedLeray_idempotent hT) ∧
        ‖(e.symm : MixedFixed(T) →L[ℝ] MixedFixed(T))‖ ≤
          C * (4 + μ⁻¹ + ‖B.val.1‖ + L) ^ 145 := by
  obtain ⟨J, hJ, _, htime⟩ := exists_angularProjection_annular_fiveJets
  obtain ⟨C, hC, hSolve⟩ := exists_uniform_concrete_freezingCompressionEquiv hJ
  refine ⟨C, hC, ?_⟩
  intro T hT
  let X : EndpointComplexification TimePaths(T)
      (Lp ComplexEuclideanVec3 2 (volume.restrict (Ioc (0 : ℝ) T))) :=
    endpointL2Complexification (volume.restrict (Ioc 0 T))
  have hJets : ∀ n : ℕ, n ≤ 5 → ∀ ξ : Vec3, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 →
      ‖iteratedFDeriv ℝ n (angularTimeLeray T) ξ‖ ≤ J ^ n :=
    fun n hn ξ hξ _ => htime T hT n hn ξ hξ
  have hsolve := hSolve
    (H := TimePaths(T))
    (Hc := Lp ComplexEuclideanVec3 2 (volume.restrict (Ioc (0 : ℝ) T)))
    X (angularTimeLeray T) (contDiffOn_angularTimeLeray T)
    (fun _ hc ξ _ => angularTimeLeray_pos_smul T hc ξ)
    (angularTimeLeray_isSymmetricProjection hT)
    ((isStarProjection_iff_isSymmetricProjection.mpr
      (angularTimeLeray_isSymmetricProjection hT 0)).norm_le)
    hJets (endpointStrongMixedLeray T) (endpointStrongMixedLeray_idempotent hT)
    (endpointStrongMixedLeray_complexCoefficient T) (endpointStrongMixedLeray_pairing hT)
  intro B μ L hμ hL hLip hB
  refine hsolve B hμ hL hLip (fun a ξ v hv => hB a v ?_) (fun v a => hB a _ ?_)
  · rw [← hv]
    exact endpointIntegral_angularTimeLeray hT ξ v
  · have hv := (mem_freezingFixedSpace _ _).mp v.property
    rw [← hv]
    exact endpointStrongMixedLeray_timeIntegral_eq_zero hT v.val a

set_option maxHeartbeats 1500000 in
/-- The mixed freezing inverse for a fixed positive slab duration: for `T > 0` there is `C ≥ 0`
such that every Lipschitz half-Hölder field `B` of operators on `L²((0, T]; ℝ³)` that is coercive
with constant `μ > 0` on the paths with time integral zero has a compression `v ↦ R (B v)` that
is a continuous linear equivalence of the fields fixed by `R = endpointStrongMixedLeray T`, with
inverse of norm at most `C (4 + μ⁻¹ + sup ‖B‖ + L)^145`. `Euler.Torus.Endpoint.PhysicalMeanSolve`
and `Euler.Torus.Paper.AppendixAFreezing` use it. It is `exists_endpointMixedLerayInverse_uniform`
at one `T`. -/
theorem exists_endpointMixedLerayInverse {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (B : HalfHolder A (TimePaths(T) →L[ℝ] TimePaths(T))) {μ L : ℝ}, 0 < μ → 0 ≤ L →
      (∀ a b, ‖HalfHolder.eval a B - HalfHolder.eval b B‖ ≤ L * dist a b) →
      (∀ a v, endpointIntegral T v = 0 → μ * ‖v‖ ^ 2 ≤ ⟪HalfHolder.eval a B v, v⟫_ℝ) →
      ∃ e : MixedFixed(T) ≃L[ℝ] MixedFixed(T),
        (e : MixedFixed(T) →L[ℝ] MixedFixed(T)) =
          freezingCompression (endpointStrongMixedLeray T) B.coefficientMul
            (endpointStrongMixedLeray_idempotent hT) ∧
        ‖(e.symm : MixedFixed(T) →L[ℝ] MixedFixed(T))‖ ≤
          C * (4 + μ⁻¹ + ‖B.val.1‖ + L) ^ 145 := by
  obtain ⟨C, hC, hSolve⟩ := exists_endpointMixedLerayInverse_uniform
  refine ⟨C, hC, ?_⟩
  intro B μ L hμ hL hLip hPos
  exact hSolve (T := T) hT B (μ := μ) (L := L) hμ hL hLip hPos

private theorem exists_projected_solve_of_equiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P B : E →L[ℝ] E) (hP : ∀ f, P (P f) = P f)
    (e : freezingFixedSpace P ≃L[ℝ] freezingFixedSpace P)
    (he : (e : freezingFixedSpace P →L[ℝ] freezingFixedSpace P) = freezingCompression P B hP)
    {M : ℝ} (hM : ‖(e.symm : freezingFixedSpace P →L[ℝ] freezingFixedSpace P)‖ ≤ M)
    (f : E) : ∃ v : E, P v = v ∧ P (B v + f) = 0 ∧ ‖v‖ ≤ M * ‖P f‖ := by
  let pf : freezingFixedSpace P := ⟨P f, (mem_freezingFixedSpace P _).mpr (hP f)⟩
  let v := e.symm (-pf)
  have hEq : freezingCompression P B hP v = -pf :=
    (DFunLike.congr_fun he v).symm.trans (e.apply_symm_apply _)
  refine ⟨v.val, (mem_freezingFixedSpace P _).mp v.property, ?_, ?_⟩
  · have hEq' : P (B v.val) = -(P f) :=
      congrArg (fun x : freezingFixedSpace P => x.val) hEq
    rw [map_add, hEq', neg_add_cancel]
  · have h := (e.symm : freezingFixedSpace P →L[ℝ] freezingFixedSpace P).le_of_opNorm_le hM (-pf)
    rw [norm_neg] at h
    exact h

set_option maxHeartbeats 1500000 in
/-- The projected mixed solve with a norm bound uniform over positive time slabs. There is an
absolute constant `C ≥ 0` such that, for every `T > 0`, every coefficient `B` as in
`exists_endpointMixedLerayInverse_uniform` and every half-Hölder field `f` with values in the
paths `L²((0, T]; ℝ³)`, there is a field `v` with `R v = v`, `R (B v + f) = 0` and
`‖v‖ ≤ C (4 + μ⁻¹ + sup ‖B‖ + L)^145 ‖R f‖`, where `R = endpointStrongMixedLeray T`. With
`B = K - ∫ Ω` and `f` the source this is the projected equation of the proof of Theorem A.1 with
the estimate (A.8). The proof takes `v = e⁻¹ (-R f)` for the equivalence `e` of
`exists_endpointMixedLerayInverse_uniform`. -/
theorem exists_endpointStrongMixedSolve_uniform :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {T : ℝ} (_hT : 0 < T) (B : HalfHolder A (TimePaths(T) →L[ℝ] TimePaths(T))) {μ L : ℝ}, 0 < μ → 0 ≤ L →
      (∀ a b, ‖HalfHolder.eval a B - HalfHolder.eval b B‖ ≤ L * dist a b) →
      (∀ a v, endpointIntegral T v = 0 → μ * ‖v‖ ^ 2 ≤ ⟪HalfHolder.eval a B v, v⟫_ℝ) →
      ∀ f : HalfHolder A TimePaths(T),
        ∃ v : HalfHolder A TimePaths(T),
          endpointStrongMixedLeray T v = v ∧
          endpointStrongMixedLeray T (B.coefficientMul v + f) = 0 ∧
          ‖v‖ ≤ C * (4 + μ⁻¹ + ‖B.val.1‖ + L) ^ 145 * ‖endpointStrongMixedLeray T f‖ := by
  obtain ⟨C, hC, hSolve⟩ := exists_endpointMixedLerayInverse_uniform
  refine ⟨C, hC, ?_⟩
  intro T hT B μ L hμ hL hLip hB f
  obtain ⟨e, he, hnorm⟩ := hSolve hT B hμ hL hLip hB
  exact exists_projected_solve_of_equiv (endpointStrongMixedLeray T) B.coefficientMul
    (endpointStrongMixedLeray_idempotent hT) e he hnorm f

set_option maxHeartbeats 1500000 in
/-- The projected mixed solve for a fixed positive time slab: for `T > 0` there is `C ≥ 0` such
that for every coefficient `B` as in `exists_endpointMixedLerayInverse` and every path-valued
half-Hölder field `f` there is `v` with `R v = v`, `R (B v + f) = 0` and
`‖v‖ ≤ C (4 + μ⁻¹ + sup ‖B‖ + L)^145 ‖R f‖`, where `R = endpointStrongMixedLeray T`.
`Euler.Torus.Endpoint.PhysicalMeanSolve` uses it to solve for the label velocity of the mean
correction. It is `exists_endpointStrongMixedSolve_uniform` at one `T`. -/
theorem exists_endpointStrongMixedSolve {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (B : HalfHolder A (TimePaths(T) →L[ℝ] TimePaths(T))) {μ L : ℝ}, 0 < μ → 0 ≤ L →
      (∀ a b, ‖HalfHolder.eval a B - HalfHolder.eval b B‖ ≤ L * dist a b) →
      (∀ a v, endpointIntegral T v = 0 → μ * ‖v‖ ^ 2 ≤ ⟪HalfHolder.eval a B v, v⟫_ℝ) →
      ∀ f : HalfHolder A TimePaths(T),
        ∃ v : HalfHolder A TimePaths(T),
          endpointStrongMixedLeray T v = v ∧
          endpointStrongMixedLeray T (B.coefficientMul v + f) = 0 ∧
          ‖v‖ ≤ C * (4 + μ⁻¹ + ‖B.val.1‖ + L) ^ 145 * ‖endpointStrongMixedLeray T f‖ := by
  obtain ⟨C, hC, hSolve⟩ := exists_endpointStrongMixedSolve_uniform
  refine ⟨C, hC, ?_⟩
  intro B μ L hμ hL hLip hPos f
  exact hSolve (T := T) hT B (μ := μ) (L := L) hμ hL hLip hPos f

end

end TorusEuler
