/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HalfHolderSpace.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The Banach space of bounded Hölder fields of exponent one half

A bounded continuous function `f` is Hölder of exponent `1/2` when `(f(x) - f(y)) / √dist(x, y)` is
bounded, and the norm is the larger of the two suprema. The space is `TorusEuler.HalfHolder`, a
Banach space when the values are, and by `TorusEuler.HalfHolder.norm_coefficientMul_le`
multiplication by a Hölder field `K` of linear maps has norm at most `2 ‖K‖`. The Fourier
multipliers of `Euler.Torus.Endpoint.HalfHolderFourierMultiplier` and the freezing argument of
`Euler.Torus.Endpoint.FreezingSolvability` are stated on it.

## Motivation

The statements of Section 4 and of Appendix A of the paper live in the Hölder space
`C^{0,1/2}`: the source, the velocity and the pressure gradient of Theorem 4.2 are continuous in
time with values in it, and Lemma A.2 inverts operators on it. Which space is this in Lean, and
with which norm? This module defines the space for functions on any metric space with values in
any real normed space, in such a way that it is a Banach space when the values are, and gives
the operations that every later module uses: evaluation at a point, construction from two
bounds, composition with a bounded linear map, and multiplication by a Hölder field of linear
maps.

## The idea

A bounded continuous function `f` is Hölder of exponent `1/2` exactly when the quotient
`q(x, y) = (f(x) - f(y)) / √dist(x, y)` is bounded on the pairs of distinct points. The space is
the set of pairs `(f, q)` of bounded continuous functions, `f` on the space and `q` on the pairs
of distinct points, that satisfy this relation at every pair. Each relation is a continuous
linear condition, so the set is a closed subspace of the product of two spaces of bounded
continuous functions. It inherits the norm of the product, `max(sup ‖f‖, sup ‖q‖)`, and
completeness, the linear structure and the continuity of evaluation need no further proof.

A Hölder field `K` of linear maps multiplies a Hölder field `v` at each point,
`(K v)(x) = K(x) v(x)`. The product is Hölder of exponent `1/2` with norm at most `2 ‖K‖ ‖v‖`: its
supremum is at most `‖K‖ ‖v‖`, and its increment is `K(x) (v(x) - v(y)) + (K(x) - K(y)) v(y)`.

## Main results

* **definition** `TorusEuler.HalfHolder`: the space of bounded continuous functions on a metric
  space `X` with values in a real normed space `E` whose Hölder seminorm of exponent `1/2` is
  finite, with the norm that is the larger of the supremum and the seminorm. It is a Banach
  space when `E` is.
* **lemma** `TorusEuler.HalfHolder.norm_le_iff`: for `M ≥ 0`, `‖f‖ ≤ M` holds exactly when
  `‖f(x)‖ ≤ M` for all `x` and `‖f(x) - f(y)‖ ≤ M √dist(x, y)` for all `x`, `y`.
* **definition** `TorusEuler.HalfHolder.ofBound`: the element of the space given by a continuous
  function that satisfies these two bounds for some `M`.
* **definition** `TorusEuler.HalfHolder.eval`: evaluation at a point, a bounded linear map.
* **lemma** `TorusEuler.HalfHolder.ext`: two elements with the same value at every point are
  equal.
* **definition** `TorusEuler.HalfHolder.map`: composition with a bounded linear map `L`, a
  bounded operator of norm at most `‖L‖` (`TorusEuler.HalfHolder.norm_map_le`).
* **definition** `TorusEuler.HalfHolder.coefficientMul`: for a half-Hölder field `K` of bounded
  linear maps `E → F`, the bounded linear operator `v ↦ (x ↦ K(x) v(x))` from half-Hölder fields
  with values in `E` to half-Hölder fields with values in `F`.
* **lemma** `TorusEuler.HalfHolder.norm_coefficientMul_le`: this operator has norm at most
  `2 ‖K‖`.

## Relations

The module uses only Mathlib. The space is used in the whole folder `Endpoint/`, for the
torus as base space and with values in `ℝ³`, in matrices, in paths in time `L²((0, T]; ℝ³)` and
in operators on paths. The `L²` form of the multiplication `HalfHolder.coefficientMul` is in
`Euler.Torus.Endpoint.CoefficientCompatibility`, and `HalfHolder.exists_applyField`
(`Euler.Torus.Endpoint.FreezingLocalization`) is its case of operators of one space. Fourier
multipliers on the space are in `Euler.Torus.Endpoint.HalfHolderFourierMultiplier`, and the
Leray projections on it are in `Euler.Torus.Endpoint.ConcreteProjection`. The folders `Paper/`,
`Terminal/`, `Limit/` and `Induction/` state their Hölder bounds with it.

## What stays open

Only the exponent `1/2` and order zero are treated: the spaces `C^{k,1/2}` of the paper are
handled later through derivatives that are themselves elements of this space. The norm is the
maximum of the supremum and the seminorm; a norm defined as their sum would be equivalent, with
the factor two. The constant `2` of the product bound is not sharp. The distance on the torus
used later is the maximum of the three distances on the circle.
-/

@[expose] public section

open Set
open BoundedContinuousFunction ContinuousLinearMap

namespace TorusEuler

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pairs of distinct points of a space. The Hölder quotient of a function is a function on
this set. -/
abbrev DistinctPairs (X : Type*) := {q : X × X // q.1 ≠ q.2}

/-- The ambient space of the half-Hölder space: pairs of a bounded continuous function on `X`
and a bounded continuous function on the pairs of distinct points of `X`, with the product
norm. -/
abbrev HalfHolderData (X E : Type*) [TopologicalSpace X] [PseudoMetricSpace E] :=
  (X →ᵇ E) × (DistinctPairs X →ᵇ E)

/-- The continuous linear condition at a pair `q = (x, y)` of distinct points: the second
component at `q` minus `(f(x) - f(y)) / √dist(x, y)` for the first component `f`. It vanishes
exactly when the second component is the Hölder quotient of the first at `q`. -/
noncomputable def holderConstraint (q : DistinctPairs X) : HalfHolderData X E →L[ℝ] E :=
  (evalCLM ℝ q).comp (snd ℝ (X →ᵇ E) (DistinctPairs X →ᵇ E)) -
    (Real.sqrt (dist q.val.1 q.val.2))⁻¹ •
      (ContinuousLinearMap.comp (evalCLM ℝ q.val.1 - evalCLM ℝ q.val.2)
        (fst ℝ (X →ᵇ E) (DistinctPairs X →ᵇ E)))

/-- The graph of the half-Hölder difference quotient in bounded continuous functions. -/
noncomputable def halfHolderSubspace (X E : Type*) [MetricSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ClosedSubmodule ℝ (HalfHolderData X E) := by
  let s : Submodule ℝ (HalfHolderData X E) := ⨅ q : DistinctPairs X, (holderConstraint (E := E) q).ker
  refine { toSubmodule := s, isClosed' := ?_ }
  have h : (s : Set (HalfHolderData X E)) =
      ⋂ q : DistinctPairs X, (holderConstraint (E := E) q) ⁻¹' {0} := by
    ext f
    simp [s]
  change IsClosed (s : Set (HalfHolderData X E))
  rw [h]
  exact isClosed_iInter fun q => isClosed_singleton.preimage (holderConstraint q).continuous

/-- Bounded half-Hölder fields with the maximum of the supremum norm and seminorm.
It is a Banach space whenever the codomain is Banach. An element is a bounded continuous
function `f` from a metric space `X` to a real normed space `E` together with its quotient
`(f(x) - f(y)) / √dist(x, y)`, which is bounded on the pairs of distinct points; the norm is
`max(sup ‖f‖, sup of the quotient)`. This is the space `C^{0,1/2}` of Section 4 and Appendix A
of the paper, in which the endpoint inverse is estimated. The definition as a closed subspace
of a product of spaces of bounded continuous functions gives the norm and its properties. -/
abbrev HalfHolder (X E : Type*) [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ↥(halfHolderSubspace X E).toSubmodule

/-- The half-Hölder space with values in a Banach space is a Banach space. -/
instance [CompleteSpace E] : CompleteSpace (HalfHolder X E) :=
  (halfHolderSubspace X E).isClosed'.isComplete.completeSpace_coe

/-- The second component of a half-Hölder field is the Hölder quotient of the first: at a pair
`(x, y)` of distinct points it is `(f(x) - f(y)) / √dist(x, y)`. -/
theorem halfHolder_quotient (f : HalfHolder X E) (q : DistinctPairs X) :
    f.val.2 q = (Real.sqrt (dist q.val.1 q.val.2))⁻¹ • (f.val.1 q.val.1 - f.val.1 q.val.2) := by
  have hf := f.property
  change f.val ∈ ⨅ p : DistinctPairs X, (holderConstraint (E := E) p).ker at hf
  have h : holderConstraint q f.val = 0 :=
    (Submodule.mem_iInf _).mp hf q
  exact sub_eq_zero.mp h

/-- Point evaluation of the half-Hölder field: the bounded linear map that sends a field to its
value at the point `x`. Statements about the values of a field in this library are written with
it. -/
noncomputable def HalfHolder.eval (x : X) : HalfHolder X E →L[ℝ] E :=
  ((evalCLM ℝ x).comp (fst ℝ (X →ᵇ E) (DistinctPairs X →ᵇ E))).comp
    (halfHolderSubspace X E).toSubmodule.subtypeL

/-- Evaluation at `x` is the value at `x` of the underlying bounded continuous function. -/
@[simp] theorem HalfHolder.eval_apply (x : X) (f : HalfHolder X E) : HalfHolder.eval x f = f.val.1 x :=
  rfl

/-- The norm of a half-Hölder field in terms of pointwise bounds: for `M ≥ 0`, `‖f‖ ≤ M` holds
exactly when `‖f x‖ ≤ M` for every `x` and `‖f x - f y‖ ≤ M √(dist x y)` for all `x`, `y`. Almost
every estimate in the Hölder norm in this folder is proved through this equivalence. The proof
unfolds the norm as the maximum of two supremum norms and uses `halfHolder_quotient`. -/
theorem HalfHolder.norm_le_iff {f : HalfHolder X E} {M : ℝ} (hM : 0 ≤ M) :
    ‖f‖ ≤ M ↔ (∀ x, ‖f.val.1 x‖ ≤ M) ∧
      ∀ x y, ‖f.val.1 x - f.val.1 y‖ ≤ M * Real.sqrt (dist x y) := by
  change max ‖f.val.1‖ ‖f.val.2‖ ≤ M ↔ _
  rw [max_le_iff, BoundedContinuousFunction.norm_le hM, BoundedContinuousFunction.norm_le hM]
  constructor
  · rintro ⟨hvalue, hquot⟩
    refine ⟨hvalue, fun x y => ?_⟩
    by_cases hxy : x = y
    · simp [hxy]
    · have hd : 0 < Real.sqrt (dist x y) := Real.sqrt_pos.2 (dist_pos.mpr hxy)
      let q : DistinctPairs X := ⟨(x, y), hxy⟩
      have h := hquot q
      rw [halfHolder_quotient, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd),
        ← div_eq_inv_mul, div_le_iff₀ hd] at h
      exact h
  · rintro ⟨hvalue, hquot⟩
    refine ⟨hvalue, fun q => ?_⟩
    have hd : 0 < Real.sqrt (dist q.val.1 q.val.2) := Real.sqrt_pos.2 (dist_pos.mpr q.property)
    rw [halfHolder_quotient, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd),
      ← div_eq_inv_mul, div_le_iff₀ hd]
    exact hquot _ _

/-- A continuous field with both bounds is a member of the half-Hölder Banach space: for a
continuous function `f` and a number `M` with `‖f x‖ ≤ M` and `‖f x - f y‖ ≤ M √(dist x y)`, the
half-Hölder field with the values of `f`. Products with coefficients, constant fields and sums
of dyadic blocks are constructed with it. The second component is the quotient of `f`, which is
continuous and bounded by `M` on the pairs of distinct points. -/
noncomputable def HalfHolder.ofBound (f : C(X, E)) {M : ℝ}
    (hvalue : ∀ x, ‖f x‖ ≤ M)
    (hquot : ∀ x y, ‖f x - f y‖ ≤ M * Real.sqrt (dist x y)) : HalfHolder X E := by
  let g : DistinctPairs X → E := fun q =>
    (Real.sqrt (dist q.val.1 q.val.2))⁻¹ • (f q.val.1 - f q.val.2)
  have hgcont : Continuous g := by
    have hd : Continuous (fun q : DistinctPairs X => Real.sqrt (dist q.val.1 q.val.2)) :=
      Real.continuous_sqrt.comp (continuous_subtype_val.fst.dist continuous_subtype_val.snd)
    have hne (q : DistinctPairs X) : Real.sqrt (dist q.val.1 q.val.2) ≠ 0 :=
      (Real.sqrt_pos.2 (dist_pos.mpr q.property)).ne'
    exact (hd.inv₀ hne).smul ((f.continuous.comp continuous_subtype_val.fst).sub
      (f.continuous.comp continuous_subtype_val.snd))
  have hgbound (q : DistinctPairs X) : ‖g q‖ ≤ M := by
    have hd : 0 < Real.sqrt (dist q.val.1 q.val.2) := Real.sqrt_pos.2 (dist_pos.mpr q.property)
    dsimp only [g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd), ← div_eq_inv_mul, div_le_iff₀ hd]
    exact hquot _ _
  let fBounded : X →ᵇ E := ofNormedAddCommGroup f f.continuous M hvalue
  let gBounded : DistinctPairs X →ᵇ E :=
    ofNormedAddCommGroup g hgcont M hgbound
  refine ⟨(fBounded, gBounded), ?_⟩
  change (fBounded, gBounded) ∈ ⨅ q : DistinctPairs X, (holderConstraint (E := E) q).ker
  refine (Submodule.mem_iInf _).mpr fun q => ?_
  change holderConstraint q (fBounded, gBounded) = 0
  change g q - g q = 0
  exact sub_self _

/-- The field built from a continuous function with both bounds has the values of that
function. -/
@[simp] theorem HalfHolder.eval_ofBound (f : C(X, E)) {M : ℝ}
    (hvalue : ∀ x, ‖f x‖ ≤ M)
    (hquot : ∀ x y, ‖f x - f y‖ ≤ M * Real.sqrt (dist x y)) (x : X) :
    HalfHolder.eval x (HalfHolder.ofBound f hvalue hquot) = f x := rfl

/-- Two half-Hölder fields with the same value at every point are equal. Identities between
fields are proved pointwise with it. The second components agree because each is the quotient
of the first. -/
@[ext] theorem HalfHolder.ext {f g : HalfHolder X E}
    (h : ∀ x, HalfHolder.eval x f = HalfHolder.eval x g) : f = g := by
  apply Subtype.ext
  have h₁ : f.val.1 = g.val.1 := BoundedContinuousFunction.ext h
  refine Prod.ext h₁ (BoundedContinuousFunction.ext fun q => ?_)
  rw [halfHolder_quotient, halfHolder_quotient, h₁]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bounded linear map acts on half-Hölder fields by applying it at each point: for a bounded
linear map `L` between real normed spaces, the bounded operator `f ↦ L ∘ f` from half-Hölder
fields with values in `E` to those with values in `F`. Complexification, real parts, constant
operators and the evaluation of the primitive of a path-valued field at a time are instances.
Its norm is at most `‖L‖` (`HalfHolder.norm_map_le`). -/
noncomputable def HalfHolder.map (L : E →L[ℝ] F) : HalfHolder X E →L[ℝ] HalfHolder X F :=
  ((L.compLeftContinuousBounded X).prodMap (L.compLeftContinuousBounded (DistinctPairs X))).restrict
    (fun f hf => by
      change f ∈ ⨅ q : DistinctPairs X, (holderConstraint (E := E) q).ker at hf
      change _ ∈ ⨅ q : DistinctPairs X, (holderConstraint (E := F) q).ker
      refine (Submodule.mem_iInf _).mpr fun q => ?_
      rw [LinearMap.mem_ker]
      apply sub_eq_zero.mpr
      change L (f.2 q) = (Real.sqrt (dist q.val.1 q.val.2))⁻¹ •
        (L (f.1 q.val.1) - L (f.1 q.val.2))
      have hq := halfHolder_quotient (⟨f, hf⟩ : HalfHolder X E) q
      change f.2 q = _ at hq
      rw [hq, map_smul, map_sub])

/-- The value at a point of the composed field is `L` applied to the value of the field. -/
@[simp] theorem HalfHolder.eval_map (L : E →L[ℝ] F) (f : HalfHolder X E) (x : X) :
    HalfHolder.eval x (HalfHolder.map L f) = L (HalfHolder.eval x f) := rfl

/-- Composition with a bounded linear map `L` has operator norm at most `‖L‖` on half-Hölder
fields. The bounds for complexification, for real parts and for the evaluation of a primitive
use it. The values and the increments of `L ∘ f` are the images under `L` of those of `f`. -/
theorem HalfHolder.norm_map_le (L : E →L[ℝ] F) : ‖HalfHolder.map (X := X) L‖ ≤ ‖L‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro f
  have hf := (HalfHolder.norm_le_iff (norm_nonneg f)).mp (le_refl ‖f‖)
  apply (HalfHolder.norm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  change (∀ x, ‖HalfHolder.eval x (HalfHolder.map L f)‖ ≤ ‖L‖ * ‖f‖) ∧
    ∀ x y, ‖HalfHolder.eval x (HalfHolder.map L f) - HalfHolder.eval y (HalfHolder.map L f)‖ ≤
      ‖L‖ * ‖f‖ * Real.sqrt (dist x y)
  simp only [HalfHolder.eval_map, ← map_sub]
  exact ⟨fun x => L.le_opNorm_of_le (hf.1 x), fun x y =>
    (L.le_opNorm_of_le (hf.2 x y)).trans_eq (mul_assoc _ _ _).symm⟩

/-- Postcomposition depends linearly on the map and has operator norm at most one. -/
noncomputable def HalfHolder.postcomp : (E →L[ℝ] F) →L[ℝ] (HalfHolder X E →L[ℝ] HalfHolder X F) := by
  let post : (E →L[ℝ] F) →ₗ[ℝ] (HalfHolder X E →L[ℝ] HalfHolder X F) :=
    { toFun := HalfHolder.map
      map_add' := fun L M => ContinuousLinearMap.ext fun f =>
        HalfHolder.ext fun x => by
          simp only [_root_.add_apply, map_add, HalfHolder.eval_map]
      map_smul' := fun c L => ContinuousLinearMap.ext fun f =>
        HalfHolder.ext fun x => by
          simp only [_root_.smul_apply, map_smul, RingHom.id_apply, HalfHolder.eval_map] }
  have hpost (L : E →L[ℝ] F) : ‖post L‖ ≤ 1 * ‖L‖ := by
    change ‖HalfHolder.map (X := X) L‖ ≤ 1 * ‖L‖
    simpa only [one_mul] using HalfHolder.norm_map_le (X := X) L
  exact LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E →L[ℝ] F)
    (F := HalfHolder X E →L[ℝ] HalfHolder X F) (σ := RingHom.id ℝ) post 1 hpost

/-- The bounded linear map `HalfHolder.postcomp` sends `L` to the composition with `L`. -/
@[simp] theorem HalfHolder.postcomp_apply (L : E →L[ℝ] F) :
    HalfHolder.postcomp (X := X) L = HalfHolder.map L := rfl

section Pointwise

/-- The values of a half-Hölder field are bounded by its norm, and its increments by its norm
times the square root of the distance. This is `HalfHolder.norm_le_iff` at `M = ‖K‖`. -/
theorem halfHolder_eval_bounds {K : HalfHolder X E} :
    (∀ x, ‖HalfHolder.eval x K‖ ≤ ‖K‖) ∧
      ∀ x y, ‖HalfHolder.eval x K - HalfHolder.eval y K‖ ≤ ‖K‖ * Real.sqrt (dist x y) :=
  (HalfHolder.norm_le_iff (norm_nonneg K)).mp le_rfl

/-- The value at a point of the product of a half-Hölder field of linear maps and a half-Hölder
field is at most `2 ‖K‖ ‖v‖` in norm. -/
theorem halfHolder_coefficient_value_bound
    (K : HalfHolder X (E →L[ℝ] F)) (v : HalfHolder X E) (x : X) :
    ‖HalfHolder.eval x K (HalfHolder.eval x v)‖ ≤ 2 * ‖K‖ * ‖v‖ := by
  calc
    ‖HalfHolder.eval x K (HalfHolder.eval x v)‖ ≤ ‖HalfHolder.eval x K‖ * ‖HalfHolder.eval x v‖ :=
      (HalfHolder.eval x K).le_opNorm _
    _ ≤ ‖K‖ * ‖v‖ := mul_le_mul ((halfHolder_eval_bounds (K := K)).1 x)
      ((halfHolder_eval_bounds (K := v)).1 x) (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg K) (norm_nonneg v)]

/-- The increment between two points `x`, `y` of the product of a half-Hölder field of linear maps
and a half-Hölder field is at most `2 ‖K‖ ‖v‖ √(dist x y)`. The increment is split into the
increment of `v` under `K(x)` and the increment of `K` applied to `v(y)`. -/
theorem halfHolder_coefficient_increment_bound
    (K : HalfHolder X (E →L[ℝ] F)) (v : HalfHolder X E) (x y : X) :
    ‖HalfHolder.eval x K (HalfHolder.eval x v) -
      HalfHolder.eval y K (HalfHolder.eval y v)‖ ≤
      (2 * ‖K‖ * ‖v‖) * Real.sqrt (dist x y) := by
  let A := HalfHolder.eval x K
  let B := HalfHolder.eval y K
  let u := HalfHolder.eval x v
  let w := HalfHolder.eval y v
  let d := Real.sqrt (dist x y)
  have hA : ‖A‖ ≤ ‖K‖ := halfHolder_eval_bounds.1 x
  have hab : ‖A - B‖ ≤ ‖K‖ * d := halfHolder_eval_bounds.2 x y
  have hw : ‖w‖ ≤ ‖v‖ := halfHolder_eval_bounds.1 y
  have huv : ‖u - w‖ ≤ ‖v‖ * d := halfHolder_eval_bounds.2 x y
  change ‖A u - B w‖ ≤ (2 * ‖K‖ * ‖v‖) * d
  calc
    ‖A u - B w‖ = ‖A (u - w) + (A - B) w‖ := by
      rw [map_sub, _root_.sub_apply]
      abel_nf
    _ ≤ ‖A (u - w)‖ + ‖(A - B) w‖ := norm_add_le _ _
    _ ≤ ‖K‖ * (‖v‖ * d) + (‖K‖ * d) * ‖v‖ := by
      exact add_le_add ((A.le_opNorm _).trans (mul_le_mul hA huv (norm_nonneg _) (norm_nonneg _)))
        (((A - B).le_opNorm _).trans (mul_le_mul hab hw (norm_nonneg _) (by positivity)))
    _ = _ := by ring

/-- The pointwise product `x ↦ K(x) v(x)` of a half-Hölder field of linear maps and a half-Hölder
field, as a half-Hölder field. -/
noncomputable def halfHolder_coefficientApply
    (K : HalfHolder X (E →L[ℝ] F)) (v : HalfHolder X E) : HalfHolder X F :=
  HalfHolder.ofBound
    ⟨fun x => HalfHolder.eval x K (HalfHolder.eval x v), K.val.1.continuous.clm_apply v.val.1.continuous⟩
    (halfHolder_coefficient_value_bound K v) (halfHolder_coefficient_increment_bound K v)

@[simp] private theorem halfHolder_eval_coefficientApply
    (K : HalfHolder X (E →L[ℝ] F)) (v : HalfHolder X E) (x : X) :
    HalfHolder.eval x (halfHolder_coefficientApply K v) =
      HalfHolder.eval x K (HalfHolder.eval x v) := rfl

/-- A half-Hölder field of bounded linear maps acts boundedly on half-Hölder fields: for a field
`K` of maps `E → F` on a metric space `X`, this is the bounded linear operator that sends a
half-Hölder field `v` with values in `E` to the field `x ↦ K(x) v(x)` with values in `F`. It is
the multiplication by a coefficient of the Hölder theory of Appendix A: the kinetic coefficient
`K` and the path operator `K - ∫ Ω` act through it. Boundedness, with the constant `2 ‖K‖`, comes
from the two bounds for the values and the increments of the product. -/
noncomputable def HalfHolder.coefficientMul (K : HalfHolder X (E →L[ℝ] F)) :
    HalfHolder X E →L[ℝ] HalfHolder X F := by
  let L : HalfHolder X E →ₗ[ℝ] HalfHolder X F :=
    { toFun := halfHolder_coefficientApply K
      map_add' := fun u v => HalfHolder.ext fun x => by simp only [map_add, halfHolder_eval_coefficientApply]
      map_smul' := fun c v => HalfHolder.ext fun x => by
        simp only [map_smul, RingHom.id_apply, halfHolder_eval_coefficientApply] }
  have hb (v : HalfHolder X E) : ‖L v‖ ≤ 2 * ‖K‖ * ‖v‖ := by
    apply (HalfHolder.norm_le_iff (by positivity)).mpr
    change (∀ x, ‖HalfHolder.eval x (L v)‖ ≤ _) ∧
      ∀ x y, ‖HalfHolder.eval x (L v) - HalfHolder.eval y (L v)‖ ≤ _
    exact ⟨halfHolder_coefficient_value_bound K v, halfHolder_coefficient_increment_bound K v⟩
  exact L.mkContinuous (2 * ‖K‖) hb

/-- The value of the product at a point is the value of the coefficient applied to the value of
the field. -/
@[simp] theorem HalfHolder.eval_coefficientMul (K : HalfHolder X (E →L[ℝ] F)) (v : HalfHolder X E)
    (x : X) : HalfHolder.eval x (K.coefficientMul v) = HalfHolder.eval x K (HalfHolder.eval x v) :=
  rfl

/-- Multiplication by a half-Hölder field `K` of linear maps has operator norm at most `2 ‖K‖` on
half-Hölder fields, on every metric space. The bounds for the differentiated equations
(`Euler.Torus.Endpoint.SpatialRegularity`, `Euler.Torus.Endpoint.TimeRegularity`) use it. The
proof combines `halfHolder_coefficient_value_bound` and
`halfHolder_coefficient_increment_bound`. -/
theorem HalfHolder.norm_coefficientMul_le (K : HalfHolder X (E →L[ℝ] F)) :
    ‖K.coefficientMul‖ ≤ 2 * ‖K‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (HalfHolder.norm_le_iff (by positivity)).mpr
  change (∀ x, ‖HalfHolder.eval x (K.coefficientMul v)‖ ≤ _) ∧
    ∀ x y, ‖HalfHolder.eval x (K.coefficientMul v) - HalfHolder.eval y (K.coefficientMul v)‖ ≤ _
  simpa only [HalfHolder.eval_coefficientMul] using
    And.intro (halfHolder_coefficient_value_bound K v) (halfHolder_coefficient_increment_bound K v)

/-- Multiplication by a difference of two coefficients is the difference of the multiplications. -/
theorem HalfHolder.coefficientMul_sub (K L : HalfHolder X (E →L[ℝ] F)) :
    (K - L).coefficientMul = K.coefficientMul - L.coefficientMul := by
  apply ContinuousLinearMap.ext
  intro v
  apply HalfHolder.ext
  intro x
  simp only [_root_.sub_apply, map_sub, HalfHolder.eval_coefficientMul]

end Pointwise

end TorusEuler
