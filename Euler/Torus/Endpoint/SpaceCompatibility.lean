/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointSpaceCompatibility.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.HalfHolderSpace
public import Euler.Torus.Endpoint.Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Hölder fields and `L²` fields at a fixed time, and their divergence-free subspaces

At a fixed time the endpoint problem is set in Hölder fields on the torus and in `L²(𝕋³; ℝ³)`, and
we define the embedding between them, the divergence-free subspaces and the slice at a time `t`. The
main result is `TorusEuler.ae_endpointSpatialSlice_solenoidal`: the slice at `t` of a `v` in
`TorusEuler.endpointTorusSpace` is weakly divergence-free for almost every `t` in `(0, T]`.
`TorusEuler.exists_endpointTorusContinuousRepresentative` in `Euler.Torus.Endpoint.RecoveryAssembly`
uses it, and the definitions are used in many later modules.

## Motivation

The proof of Theorem A.1 of the paper (Appendix A.2) works at a fixed time in two settings: in
the Hölder space `C^(0,1/2)` of the torus, where the estimate (A.3) is proved, and in `L²` of
the torus, where the weak solution lives and coercivity is used. It says that, for almost every
time, the weak solution is solenoidal in `L²` of the label. How are the two settings related,
and why is the slice of the weak solution divergence-free at almost every time? This module
defines the embedding of Hölder fields into `L²`, the divergence-free subspaces on both sides
and the slice at a fixed time, and proves that statement about the slices.

## The idea

A Hölder field is bounded and continuous, so it has a class in `L²` of the torus. The map is
linear, bounded and injective: two continuous functions on the torus that agree almost
everywhere are equal. A field of `L²` is divergence-free when it is orthogonal to the gradient
of every smooth periodic potential, and a Hölder field is divergence-free when its class is.
Both conditions define closed subspaces. A square integrable function `v` of time and label
has, for almost every time, a slice `v(t, ·)` in `L²` of the torus. If `v` lies in the space
of the endpoint problem, each potential `p` gives a set of times of full measure on which the
slice is orthogonal to `∇p`. There are uncountably many potentials, but `L²` of the torus is
second countable, so the union over all `p` of the open sets `{w : ⟨∇p, w⟩ ≠ 0}` is already
the union of countably many of them. So one set of times of full measure serves all
potentials.

## Main results

* **definition** `TorusEuler.endpointHalfHolderToL2`: the bounded linear map that sends a
  half-Hölder field on `𝕋³` with values in `ℝ³` to its class in `L²(𝕋³; ℝ³)`. It is injective
  (`TorusEuler.endpointHalfHolderToL2_injective`).
* **definition** `TorusEuler.endpointSpatialSolenoidal`: the closed subspace of `L²(𝕋³; ℝ³)` of
  the fields that are orthogonal to `∇p` for every smooth periodic `p`
  (`TorusEuler.mem_endpointSpatialSolenoidal`, `TorusEuler.isClosed_endpointSpatialSolenoidal`).
* **definition** `TorusEuler.endpointHalfHolderSolenoidal`: the closed subspace of the
  half-Hölder fields whose class in `L²` is divergence-free
  (`TorusEuler.mem_endpointHalfHolderSolenoidal`).
* **definition** `TorusEuler.endpointSolenoidalEmbedding`: the embedding between the two
  divergence-free subspaces; it is injective.
* **definition** `TorusEuler.endpointSpatialSlice`: the slice at the time `t` of a function in
  `L²` of time and label, as an element of `L²(𝕋³; ℝ³)`.
* **lemma** `TorusEuler.ae_endpointSpatialSlice_solenoidal`: for `v` in `endpointTorusSpace T`,
  the slice of `v` at `t` lies in `endpointSpatialSolenoidal` for almost every `t` in `(0, T]`.

## Relations

The half-Hölder space is `TorusEuler.HalfHolder` (`Euler.Torus.Endpoint.HalfHolderSpace`); the
potentials, their gradients and `TorusEuler.endpointTorusSpace` with its criterion
`TorusEuler.mem_endpointTorusSpace_iff_slices` are in `Euler.Torus.Endpoint.Space`. Almost
every later module of the folder uses these definitions. The Leray projection of `L²`,
`TorusEuler.endpointWeakSpatialProjection` (`Euler.Torus.Endpoint.WeakInstantaneous`), is the
orthogonal projection onto `endpointSpatialSolenoidal`; the projection on Hölder fields
`TorusEuler.endpointStrongSpatialProjection` (`Euler.Torus.Endpoint.ConcreteProjection`) takes
values in `endpointHalfHolderSolenoidal`; the label velocity of the mean solve is a curve in
`endpointHalfHolderSolenoidal` (`Euler.Torus.Endpoint.PhysicalMeanSolve`).
`ae_endpointSpatialSlice_solenoidal` is used by
`TorusEuler.exists_endpointTorusContinuousRepresentative`
(`Euler.Torus.Endpoint.RecoveryAssembly`) and in `Euler.Torus.Paper.MeanStatements`.

## What stays open

Nothing is proved here about the projections or about the equation. That the projections of
the two settings agree under the embedding, and that multiplication by a coefficient does, is
in `Euler.Torus.Endpoint.ConcreteProjection` and
`Euler.Torus.Endpoint.CoefficientCompatibility`. For a Hölder field with a smooth lift the
weak divergence condition is the pointwise one (`Euler.Torus.Endpoint.SmoothSlices`); for a
general Hölder field only the weak condition is available.
-/

@[expose] public section

open BoundedContinuousFunction MeasureTheory Set
open scoped InnerProductSpace

namespace TorusEuler

local notation "A" => UnitAddTorus (Fin 3)
local notation "H" => Lp Vec3 2 unitTorusMeasure
local notation "C½" => HalfHolder A Vec3

/-- The Hölder representative of a fixed-time field determines an element of Haar (L^2).

It is the bounded linear map from the half-Hölder fields on the torus `𝕋³` with values in `ℝ³`
to `L²(𝕋³; ℝ³)` that sends a field to its class. The weak and the strong forms of the
endpoint problem are compared through it. -/
noncomputable def endpointHalfHolderToL2 : C½ →L[ℝ] H :=
  (BoundedContinuousFunction.toLp 2 unitTorusMeasure ℝ).comp
    ((ContinuousLinearMap.fst ℝ (A →ᵇ Vec3) (DistinctPairs A →ᵇ Vec3)).comp
      (halfHolderSubspace A Vec3).toSubmodule.subtypeL)

/-- The class in `L²` of a half-Hölder field agrees with the field at almost every point of
the torus. -/
theorem endpointHalfHolderToL2_apply_ae (v : C½) :
    endpointHalfHolderToL2 v =ᵐ[unitTorusMeasure] fun x => HalfHolder.eval x v :=
  BoundedContinuousFunction.coeFn_toLp 2 unitTorusMeasure ℝ v.val.1

/-- Two half-Hölder fields with the same class in `L²` are equal: the embedding is injective.
Identities between half-Hölder fields are proved in `L²` through it. The reason is that two
continuous functions on the torus that agree almost everywhere for the Haar measure are
equal. -/
theorem endpointHalfHolderToL2_injective : Function.Injective endpointHalfHolderToL2 := by
  intro v w h
  change (BoundedContinuousFunction.toLp 2 unitTorusMeasure ℝ) v.val.1 =
    (BoundedContinuousFunction.toLp 2 unitTorusMeasure ℝ) w.val.1 at h
  have h' : v.val.1 = w.val.1 :=
    BoundedContinuousFunction.toLp_injective unitTorusMeasure h
  exact HalfHolder.ext fun x => congrArg (fun f : A →ᵇ Vec3 => f x) h'

/-- The weak divergence test at a fixed time: the bounded linear functional on `L²(𝕋³; ℝ³)`
that pairs a field with the gradient of the smooth periodic potential `p`. -/
noncomputable def endpointSpatialDivergenceTest (p : EndpointSmoothPotential) :
    H →L[ℝ] ℝ :=
  innerSL ℝ ((endpointPotentialGradient p).toLp 2 unitTorusMeasure ℝ)

/-- The divergence test of `v` with `p` is the integral over the torus of `⟨∇p(a), v(a)⟩`. -/
theorem endpointSpatialDivergenceTest_apply (p : EndpointSmoothPotential) (v : H) :
    endpointSpatialDivergenceTest p v =
      ∫ a, ⟪endpointPotentialGradient p a, v a⟫_ℝ ∂unitTorusMeasure := by
  change ⟪(endpointPotentialGradient p).toLp 2 unitTorusMeasure ℝ, v⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) unitTorusMeasure
    (endpointPotentialGradient p)] with a ha
  rw [ha]

/-- The fixed-time weak divergence constraint on the spatial Hilbert space.

It is the subspace of `L²(𝕋³; ℝ³)` of the fields that are orthogonal to the gradient of every
smooth periodic potential: the fields with divergence zero in the weak sense. The Leray
projection `ℙ` of the paper is the orthogonal projection onto it
(`endpointWeakSpatialProjection`). -/
noncomputable def endpointSpatialSolenoidal : Submodule ℝ H :=
  ⨅ p : EndpointSmoothPotential, (endpointSpatialDivergenceTest p).ker

/-- The weakly divergence-free fields form a closed subspace of `L²(𝕋³; ℝ³)`. So the orthogonal
projection onto them, the Leray projection, exists. The subspace is an intersection of kernels
of bounded linear functionals. -/
theorem isClosed_endpointSpatialSolenoidal :
    IsClosed (endpointSpatialSolenoidal : Set H) := by
  simp only [endpointSpatialSolenoidal, Submodule.coe_iInf]
  exact isClosed_iInter fun p => (endpointSpatialDivergenceTest p).isClosed_ker

/-- A field `v` of `L²(𝕋³; ℝ³)` is weakly divergence-free if and only if the integral of
`⟨∇p, v⟩` over the torus vanishes for every smooth periodic potential `p`. The later modules
test membership in this form. It unfolds the definition of the subspace. -/
theorem mem_endpointSpatialSolenoidal (v : H) :
    v ∈ endpointSpatialSolenoidal ↔ ∀ p : EndpointSmoothPotential,
      (∫ a, ⟪endpointPotentialGradient p a, v a⟫_ℝ ∂unitTorusMeasure) = 0 := by
  simp only [endpointSpatialSolenoidal, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, endpointSpatialDivergenceTest_apply]

/-- The closed subspace of spatial Hölder fields whose divergence vanishes weakly.

It consists of the half-Hölder fields on the torus whose class in `L²` is weakly
divergence-free. In the paper this is the space `ℙ C^(0,1/2)` on which the map
`v ↦ ℙ(K(t) v)` is inverted; the label velocity of the endpoint problem is, at each time, an
element of it. -/
noncomputable def endpointHalfHolderSolenoidal : Submodule ℝ C½ :=
  endpointSpatialSolenoidal.comap endpointHalfHolderToL2.toLinearMap

/-- The divergence-free half-Hölder fields form a closed subspace, so they are a Banach space
with the half-Hölder norm. -/
theorem isClosed_endpointHalfHolderSolenoidal :
    IsClosed (endpointHalfHolderSolenoidal : Set C½) :=
  isClosed_endpointSpatialSolenoidal.preimage endpointHalfHolderToL2.continuous

/-- A half-Hölder field `v` is divergence-free if and only if the integral over the torus of
`⟨∇p(a), v(a)⟩` vanishes for every smooth periodic potential `p`, with `v(a)` the value of the
field at the label `a`. The mean solve derives `div v = 0` at every point from this form. It
is the criterion in `L²`, with the class of `v` replaced by `v` itself. -/
theorem mem_endpointHalfHolderSolenoidal (v : C½) :
    v ∈ endpointHalfHolderSolenoidal ↔ ∀ p : EndpointSmoothPotential,
      (∫ a, ⟪endpointPotentialGradient p a, HalfHolder.eval a v⟫_ℝ ∂unitTorusMeasure) = 0 := by
  change endpointHalfHolderToL2 v ∈ endpointSpatialSolenoidal ↔ _
  rw [mem_endpointSpatialSolenoidal]
  exact forall_congr' fun p => by
    have heq : (fun a => ⟪endpointPotentialGradient p a, endpointHalfHolderToL2 v a⟫_ℝ)
        =ᵐ[unitTorusMeasure] fun a => ⟪endpointPotentialGradient p a, HalfHolder.eval a v⟫_ℝ := by
      filter_upwards [endpointHalfHolderToL2_apply_ae v] with a ha
      exact congrArg (fun w : Vec3 => ⟪endpointPotentialGradient p a, w⟫_ℝ) ha
    rw [integral_congr_ae heq]

/-- Compatibility of the solenoidal Hölder and Hilbert spaces in the fixed-time solve.

It is the embedding of the half-Hölder fields into `L²`, restricted to the divergence-free
subspaces on both sides. The statements that an operator on Hölder fields agrees with an
operator on `L²` are written with it. -/
noncomputable def endpointSolenoidalEmbedding :
    endpointHalfHolderSolenoidal →L[ℝ] endpointSpatialSolenoidal :=
  endpointHalfHolderToL2.restrict fun _ hv => hv

/-- The embedding of the divergence-free half-Hölder fields into the divergence-free fields of
`L²` is injective. -/
theorem endpointSolenoidalEmbedding_injective : Function.Injective endpointSolenoidalEmbedding := by
  intro v w h
  apply Subtype.ext
  exact endpointHalfHolderToL2_injective (congrArg Subtype.val h)

open Classical in
/-- The spatial (L^2) slice of a joint path, extended by zero on times
where the slice is not square integrable.

For `v` in `L²` of time and label and a time `t`, it is the class of `a ↦ v(t, a)` in
`L²(𝕋³; ℝ³)`. By Fubini's theorem this function is square integrable for almost every `t`. The
equation (A.9) of the paper at almost every time is an equation for these slices. -/
noncomputable def endpointSpatialSlice {T : ℝ} (v : EndpointTorusL2 T) (t : ℝ) : H :=
  if h : MemLp (fun a => v (t, a)) 2 unitTorusMeasure then h.toLp _ else 0

/-- For almost every time `t` of `(0, T]`, the slice of `v` at `t` agrees with `a ↦ v(t, a)` at
almost every label. -/
theorem endpointSpatialSlice_apply_ae {T : ℝ} (v : EndpointTorusL2 T) :
    ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)),
      (endpointSpatialSlice v t : A → Vec3) =ᵐ[unitTorusMeasure] fun a => v (t, a) := by
  classical
  have hv := Lp.memLp v
  have hsq := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  filter_upwards [hv.aestronglyMeasurable.prodMk_left, hsq.prod_right_ae] with t hmeas hint
  have ht : MemLp (fun a => v (t, a)) 2 unitTorusMeasure :=
    (memLp_two_iff_integrable_sq_norm hmeas).mpr hint
  rw [endpointSpatialSlice, dite_eq_left ht]
  exact ht.coeFn_toLp

/-- A weakly solenoidal joint path is solenoidal for almost every time on
one common full-measure set for all spatial tests.

Let `v` be in `endpointTorusSpace T`. Then for almost every time `t` of `(0, T]` the slice of
`v` at `t` lies in `endpointSpatialSolenoidal`: it is orthogonal to the gradients of all smooth
periodic potentials at once. Only the divergence constraint of the space is used. The recovery
of the velocity at each time needs it to read the weak equation as an equation between
divergence-free fields (`exists_endpointTorusContinuousRepresentative`). The proof has, for
each potential, a set of times of full measure from `mem_endpointTorusSpace_iff_slices`, and
reduces to countably many potentials because `L²` of the torus is second countable. -/
theorem ae_endpointSpatialSlice_solenoidal {T : ℝ} {v : EndpointTorusL2 T}
    (hv : v ∈ endpointTorusSpace T) :
    ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), endpointSpatialSlice v t ∈ endpointSpatialSolenoidal := by
  -- for one potential: the test of the slice vanishes at almost every time
  have htest (p : EndpointSmoothPotential) :
      ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)),
        endpointSpatialDivergenceTest p (endpointSpatialSlice v t) = 0 := by
    have hp := ((mem_endpointTorusSpace_iff_slices T v).mp hv).2 p
    filter_upwards [endpointSpatialSlice_apply_ae v, hp] with t hs ht
    rw [endpointSpatialDivergenceTest_apply]
    have heq : (fun a => ⟪endpointPotentialGradient p a, endpointSpatialSlice v t a⟫_ℝ)
        =ᵐ[unitTorusMeasure] fun a => ⟪endpointPotentialGradient p a, v (t, a)⟫_ℝ := by
      filter_upwards [hs] with a ha
      exact congrArg (fun w : Vec3 => ⟪endpointPotentialGradient p a, w⟫_ℝ) ha
    exact (integral_congr_ae heq).trans ht
  -- the fields that fail the test of `p` form an open set; countably many of these cover all
  let bad (p : EndpointSmoothPotential) : Set H :=
    {w | endpointSpatialDivergenceTest p w ≠ 0}
  have hopen (p : EndpointSmoothPotential) : IsOpen (bad p) :=
    (isClosed_eq (endpointSpatialDivergenceTest p).continuous continuous_const).isOpen_compl
  have : MeasurableSpace.CountablyGenerated A := inferInstance
  let : SecondCountableTopology H :=
    @Lp.SecondCountableTopology A Vec3 _ _ unitTorusMeasure 2 _ ⟨ENNReal.ofNat_ne_top⟩ _ _
  obtain ⟨tests, hcount, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable bad hopen
  -- one set of times of full measure for the countably many tests, hence for all tests
  have hp : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), ∀ p ∈ tests,
      endpointSpatialDivergenceTest p (endpointSpatialSlice v t) = 0 :=
    (ae_ball_iff hcount).mpr fun p _ => htest p
  filter_upwards [hp] with t ht
  change endpointSpatialSlice v t ∈ ⨅ p : EndpointSmoothPotential, (endpointSpatialDivergenceTest p).ker
  apply (Submodule.mem_iInf _).mpr
  intro p
  rw [LinearMap.mem_ker]
  by_contra h
  have hu : endpointSpatialSlice v t ∈ ⋃ q, bad q := mem_iUnion.mpr ⟨p, h⟩
  rw [← hcover] at hu
  obtain ⟨q, hq, hz⟩ := mem_iUnion₂.mp hu
  exact hz (ht q hq)

end TorusEuler
