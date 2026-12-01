/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointMixedConcreteOperator.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.Kinetic
public import Euler.Torus.Endpoint.L2Coercivity
public import Euler.Torus.Endpoint.PrimitiveAdjoint
public import Euler.Torus.Endpoint.SpaceOperator
public import Euler.Torus.Endpoint.StrongWeakAgreement
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-!
# The path operator `K − JΩ` at each label, its bounds and its coercivity

The operator `B(a) = K(a) - J Ω(a)` acts on paths in time at each label `a`, where `J` is the
primitive. By `TorusEuler.endpointMixedPathCoefficient_coercive`, if `K(a)`, `Ω(a)` act as `Fᵀ F`,
`Fᵀ (Mᵀ - M) F` with `∂ₜF = M F`, `‖M‖ ≤ L`, a left inverse of `F` bounded by `D ≥ 1`, `T ≤ 1` and a
Hessian bound, then `‖v‖² / (2 D² (1 + L)²) ≤ ⟨B(a) v, v⟩` for paths `v` of mean zero.
`Euler.Torus.Endpoint.PhysicalMeanSolve` uses it to invert the operator.

## Motivation

The proof of Theorem A.1 of the paper (Appendix A, Subsection A.2) writes the endpoint problem
(4.9) with one operator `B = K − JΩ`, where `J` is the primitive in time. At each label `a` it
acts on the paths in `L²(0, T; ℝ³)`, and Lemma A.2 inverts it under two hypotheses: `B` is
Lipschitz in the label as a field of operators, and `B(a)` is coercive on the paths of mean
zero. Is this operator a Hölder field of operators with explicit bounds, and is it coercive
for the coefficients of a parent? This module gives both. They are the inputs of the inverse
in the mixed space, on which Theorem 4.2 rests.

## The idea

At a label `a` the coefficients `K(a)` and `Ω(a)` act on a path by multiplication at each time,
and `B(a) v = K(a) v − J (Ω(a) v)`. The primitive has norm at most `T` on `L²(0, T)`, so the
supremum and the Lipschitz constant of `B` are those of `K` plus `T` times those of `Ω`. For a
path `v` of mean zero, `J v` vanishes at both ends, and an integration by parts in time gives
`⟨J u, v⟩ = −⟨u, J v⟩`. Hence
`⟨B(a) v, v⟩ = ⟨K v, v⟩ + ⟨Ω v, J v⟩ = ∫ (K v · v + Ω v · z) dt` with `z = J v`. This is the
label energy of Section 4, and Lemma 4.1 with the bound `D` for the inverse deformation and
the bound `L` for the velocity gradient gives `⟨B(a) v, v⟩ ≥ ‖v‖² / (2 D² (1 + L)²)`.

## Main results

* **definition** `TorusEuler.endpointMixedPathCoefficient`: the Hölder field of operators
  `a ↦ K(a) − J Ω(a)` on paths, for two Hölder fields `K`, `Ω` of operators on paths.
* **lemma** `TorusEuler.endpointMixedPathCoefficient_coefficientMul`: multiplying a mixed field
  by this coefficient is the mixed operator `K − JΩ` of
  `TorusEuler.endpointMixedProductOperator`.
* **lemma** `TorusEuler.norm_endpointMixedPathCoefficient_sup_le`: if `‖K(a)‖ ≤ CK` and
  `‖Ω(a)‖ ≤ CΩ` at every label, the supremum of the coefficient is at most `CK + T CΩ`.
* **lemma** `TorusEuler.norm_endpointMixedPathCoefficient_sub_le`: if `K` and `Ω` are Lipschitz
  in the label with constants `LK` and `LΩ`, the coefficient is Lipschitz with `LK + T LΩ`.
* **lemma** `TorusEuler.endpointMixedPathCoefficient_inner_eq_energy`: for a path `v` of mean
  zero on which `K(a)` and `Ω(a)` act as `Fᵀ F` and `Fᵀ (Mᵀ − M) F` at almost every time,
  `⟨B(a) v, v⟩` is the label energy `TorusEuler.endpointL2Energy` of `v`.
* **lemma** `TorusEuler.endpointMixedPathCoefficient_coercive`: if moreover `0 < T ≤ 1`, `F` and
  `M` satisfy `∂ₜF = M F` and `∂ₜM = Mₜ` on `[0, T]`, `F` has a left inverse of norm at most
  `D ≥ 1`, `‖M‖ ≤ L`, and `⟨H x, x⟩ ≤ |x|²` for `H = −(Mₜ + M²)`, then
  `‖v‖² / (2 D² (1 + L)²) ≤ ⟨B(a) v, v⟩`.

## Relations

The coercivity is `TorusEuler.endpointL2Energy_coercive` (`Euler.Torus.Endpoint.L2Coercivity`),
read through the energy identity. The skewness of the primitive is
`TorusEuler.endpointPrimitiveLp_inner_eq_neg_inner`, its norm bound is
`TorusEuler.norm_endpointPrimitiveLp_le`, and the coefficients are `TorusEuler.kineticForm` and
`TorusEuler.vorticityForm`. The two bounds and the coercivity are the hypotheses under which
`Euler.Torus.Endpoint.ConcreteInverses` inverts the mixed operator. They are supplied for a
parent in `Euler.Torus.Endpoint.PhysicalMeanSolve`, `Euler.Torus.Endpoint.PhysicalInverseCaps`
and `Euler.Torus.Paper.PhysicalMeanStatements`. The definition and its multiplication lemma
are used by `Euler.Torus.Endpoint.JointHaarRegularity` for the differentiated equations.

## What stays open

The module does not construct the mixed coefficients `K` and `Ω` of a parent. They and the
almost-everywhere identities that say how they act on a path are hypotheses, supplied by
`TorusEuler.exists_endpointPhysicalJetData`. The flow equation, the left inverse and the
Hessian bound are hypotheses on the parent. The coercivity is stated at one label and for one
path; it is uniform because its constant does not depend on either.
-/

@[expose] public section

open ContinuousLinearMap MeasureTheory Set
open scoped InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "TimeMeasure(" T ")" => volume.restrict (Ioc (0 : ℝ) T)
local notation "Path(" T ")" => Lp Vec3 2 (TimeMeasure(T))
local notation "PathOperator(" T ")" => (Path(T) →L[ℝ] Path(T))
local notation "MixedCoefficient(" T ")" => HalfHolder A (PathOperator(T))
local notation "Coefficient" => (Vec3 →L[ℝ] Vec3)
local notation "Slab(" T ")" => (Set.prod (Icc (0 : ℝ) T) (univ : Set A))

/-- The labelwise coefficient (K-JOmega) acting on time paths: for two Hölder fields `Kmix`,
`Ωmix` of bounded operators on the paths `L²(0, T; ℝ³)`, the Hölder field
`a ↦ Kmix(a) − J ∘ Ωmix(a)`, where `J` is the primitive in time. This is the operator `B` in the
proof of Theorem A.1 of the paper, as a coefficient to which the freezing argument of Lemma A.2
applies. -/
def endpointMixedPathCoefficient {T : ℝ} (hT : 0 ≤ T)
    (Kmix Ωmix : MixedCoefficient(T)) : MixedCoefficient(T) :=
  Kmix - HalfHolder.map ((ContinuousLinearMap.mul ℝ (PathOperator(T))) (endpointPrimitiveLp hT)) Ωmix

set_option maxHeartbeats 1000000 in
/-- At a label `a` the path coefficient is the operator `Kmix(a) − J ∘ Ωmix(a)` on paths. -/
@[simp]
theorem endpointMixedPathCoefficient_eval {T : ℝ} (hT : 0 ≤ T)
    (Kmix Ωmix : MixedCoefficient(T)) (a : A) :
    HalfHolder.eval a (endpointMixedPathCoefficient hT Kmix Ωmix) =
      HalfHolder.eval a Kmix - (endpointPrimitiveLp hT).comp (HalfHolder.eval a Ωmix) := by
  rw [endpointMixedPathCoefficient, ContinuousLinearMap.map_sub, HalfHolder.eval_map]
  rfl

/-- Multiplication by the labelwise path coefficient gives the actual mixed operator: for a
mixed field `v`, applying `endpointMixedPathCoefficient hT Kmix Ωmix` at each label gives
`Kmix v − J (Ωmix v)`, which is `endpointMixedProductOperator hT Kmix Ωmix v`. So the operator
of the endpoint problem is a multiplication by a Hölder coefficient, the form that the freezing
argument and the differentiated equations of `Euler.Torus.Endpoint.JointHaarRegularity` need.
The proof compares the two sides at each label. -/
theorem endpointMixedPathCoefficient_coefficientMul {T : ℝ} (hT : 0 ≤ T)
    (Kmix Ωmix : MixedCoefficient(T)) :
    (endpointMixedPathCoefficient hT Kmix Ωmix).coefficientMul =
      endpointMixedProductOperator hT Kmix Ωmix := by
  ext1 v
  apply HalfHolder.ext
  intro a
  simp only [endpointMixedProductOperator, _root_.sub_apply, ContinuousLinearMap.comp_apply, map_sub,
    HalfHolder.eval_coefficientMul, endpointMixedPathCoefficient_eval, endpointMixedIntegration,
    HalfHolder.eval_map]

/-- The uniform norm of the primitive controls the contribution of the vorticity coefficient:
if `‖Kmix(a)‖ ≤ CK` and `‖Ωmix(a)‖ ≤ CΩ` at every label, with `T, CK, CΩ ≥ 0`, then the supremum
over the labels of the norm of the path coefficient is at most `CK + T * CΩ`. This supremum
enters the bound of the mixed inverse; `Euler.Torus.Endpoint.PhysicalInverseCaps` uses the
estimate. The proof uses that the primitive has norm at most `T` on `L²(0, T)`. -/
theorem norm_endpointMixedPathCoefficient_sup_le {T CK CΩ : ℝ} (hT : 0 ≤ T)
    (Kmix Ωmix : MixedCoefficient(T)) (hCK : 0 ≤ CK) (hCΩ : 0 ≤ CΩ)
    (bK : ∀ a, ‖HalfHolder.eval a Kmix‖ ≤ CK) (bΩ : ∀ a, ‖HalfHolder.eval a Ωmix‖ ≤ CΩ) :
    ‖(endpointMixedPathCoefficient hT Kmix Ωmix).val.1‖ ≤ CK + T * CΩ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr (fun a => ?_)
  change ‖HalfHolder.eval a (endpointMixedPathCoefficient hT Kmix Ωmix)‖ ≤ _
  rw [endpointMixedPathCoefficient_eval]
  have hJΩ :
      ‖(endpointPrimitiveLp hT).comp (HalfHolder.eval a Ωmix)‖ ≤ T * CΩ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (norm_endpointPrimitiveLp_le (E := Vec3) hT) (bΩ a) (norm_nonneg _) hT)
  exact (norm_sub_le _ _).trans (add_le_add (bK a) hJΩ)

/-- The Lipschitz constant of the path coefficient is bounded by the sum of
the kinetic constant and the vorticity constant times the interval length: if `Kmix` and `Ωmix`
are Lipschitz in the label with constants `LK` and `LΩ`, for the operator norm on paths, then
the path coefficient is Lipschitz with the constant `LK + T * LΩ`, for `T ≥ 0`. This is the
bound for `B` in `C¹` of the label that Lemma A.2 of the paper asks for, in Lipschitz form;
`Euler.Torus.Endpoint.PhysicalMeanSolve` and `Euler.Torus.Endpoint.PhysicalInverseCaps` use it.
The proof again uses that the primitive has norm at most `T`. -/
theorem norm_endpointMixedPathCoefficient_sub_le {T LK LΩ : ℝ} (hT : 0 ≤ T)
    (Kmix Ωmix : MixedCoefficient(T))
    (dK : ∀ a b, ‖HalfHolder.eval a Kmix - HalfHolder.eval b Kmix‖ ≤ LK * dist a b)
    (dΩ : ∀ a b, ‖HalfHolder.eval a Ωmix - HalfHolder.eval b Ωmix‖ ≤ LΩ * dist a b)
    (a b : A) :
    ‖HalfHolder.eval a (endpointMixedPathCoefficient hT Kmix Ωmix) -
      HalfHolder.eval b (endpointMixedPathCoefficient hT Kmix Ωmix)‖ ≤ (LK + T * LΩ) * dist a b := by
  simp only [endpointMixedPathCoefficient_eval]
  let J : PathOperator(T) := endpointPrimitiveLp hT
  let Kₐ := HalfHolder.eval a Kmix
  let Kᵦ := HalfHolder.eval b Kmix
  let Ωₐ := HalfHolder.eval a Ωmix
  let Ωᵦ := HalfHolder.eval b Ωmix
  change ‖(Kₐ - J * Ωₐ) - (Kᵦ - J * Ωᵦ)‖ ≤ _
  rw [show (Kₐ - J * Ωₐ) - (Kᵦ - J * Ωᵦ) =
      (Kₐ - Kᵦ) - J * (Ωₐ - Ωᵦ) by rw [mul_sub]; abel]
  have hJΩ : ‖J * (HalfHolder.eval a Ωmix - HalfHolder.eval b Ωmix)‖ ≤ T * (LΩ * dist a b) :=
    (norm_mul_le _ _).trans
      (mul_le_mul (norm_endpointPrimitiveLp_le (E := Vec3) hT) (dΩ a b) (norm_nonneg _) hT)
  exact ((norm_sub_le _ _).trans (add_le_add (dK a b) hJΩ)).trans_eq (by ring)

set_option maxHeartbeats 800000 in
/-- For a zero-time-mean path, the pairing with the physical path coefficient
is the label energy. The sign follows from time integration by parts.

Let `T ≥ 0`, let `F` and `M` be curves of `3 × 3` matrices that are continuous on `[0, T]`, and
let `v` be a path in `L²(0, T; ℝ³)` with time integral zero. Assume that at the label `a` the
mixed coefficients act on `v` as the coefficients of (4.1): `Kmix(a) v = Fᵀ F v` and
`Ωmix(a) v = Fᵀ (Mᵀ − M) F v` at almost every time. Then the inner product of
`(Kmix(a) − J Ωmix(a)) v` with `v` in `L²(0, T)` equals `endpointL2Energy hT F M cF cM v`, the
form `∫ (K v · v + Ω v · z) dt` with `z` the primitive of `v`. The coercivity
`endpointMixedPathCoefficient_coercive` follows from this identity. The proof uses that the
primitive is skew against paths of mean zero, `endpointPrimitiveLp_inner_eq_neg_inner`. -/
theorem endpointMixedPathCoefficient_inner_eq_energy {T : ℝ} (hT : 0 ≤ T)
    (Kmix Ωmix : MixedCoefficient(T)) (a : A) (F M : ℝ → Coefficient)
    (cF : ContinuousOn F (Icc 0 T)) (cM : ContinuousOn M (Icc 0 T))
    (v : Path(T)) (hv : endpointIntegral T v = 0)
    (hK : (fun t => HalfHolder.eval a Kmix v t) =ᵐ[TimeMeasure(T)]
      fun t => kineticForm (F t) (v t))
    (hΩ : (fun t => HalfHolder.eval a Ωmix v t) =ᵐ[TimeMeasure(T)]
      fun t => vorticityForm (F t) (M t) (v t)) :
    ⟪HalfHolder.eval a (endpointMixedPathCoefficient hT Kmix Ωmix) v, v⟫_ℝ =
      endpointL2Energy hT F M cF cM v := by
  have hkin : ⟪HalfHolder.eval a Kmix v, v⟫_ℝ = ‖endpointTimeMultiplier F cF v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hK, endpointTimeMultiplier_apply_ae F cF v] with t ht hf
    change ⟪HalfHolder.eval a Kmix v t, v t⟫_ℝ = ⟪endpointTimeMultiplier F cF v t,
      endpointTimeMultiplier F cF v t⟫_ℝ
    rw [ht, show endpointTimeMultiplier F cF v t = F t (v t) from hf,
      inner_kineticForm_self, real_inner_self_eq_norm_sq]
  have hskew : HalfHolder.eval a Ωmix v =
      endpointTimeMultiplier (fun t => vorticityForm (F t) (M t)) (continuousOn_vorticityForm cF cM) v :=
    Lp.ext (hΩ.trans (endpointTimeMultiplier_apply_ae _ _ _).symm)
  rw [endpointMixedPathCoefficient_eval, _root_.sub_apply, ContinuousLinearMap.comp_apply, inner_sub_left,
    endpointPrimitiveLp_inner_eq_neg_inner hT _ _ hv, sub_neg_eq_add, hkin, hskew]
  rfl

/-- The physical coefficient has the checked label energy lower bound on every
zero-time-mean path, including the spatial zero mode.

Let `0 < T ≤ 1`, `D ≥ 1` and `L ≥ 0`. Let `F`, `G`, `M`, `Mt` be curves of `3 × 3` matrices such
that on `[0, T]`: `F` and `M` are continuous, `F` has the derivative `M F` and `M` the derivative
`Mt`, `Mt` is continuous, `G F = 1`, `‖G‖ ≤ D`, `‖M‖ ≤ L`, and `⟨H x, x⟩ ≤ ‖x‖²` for
`H = −(Mt + M²)`. Let `v` be a path in `L²(0, T; ℝ³)` with time integral zero on which
`Kmix(a)` and `Ωmix(a)` act as `Fᵀ F` and `Fᵀ (Mᵀ − M) F` at almost every time. Then
`‖v‖² / (2 D² (1 + L)²) ≤ ⟨(Kmix(a) − J Ωmix(a)) v, v⟩`. With `F = DₐX` and `M = (∇u) ∘ X` at the
label `a` this is the coercivity (A.4) that Lemma A.2 of the paper asks of the path operator,
with the constant of the proof of Theorem 4.2. `Euler.Torus.Endpoint.PhysicalMeanSolve` and
`Euler.Torus.Paper.PhysicalMeanStatements` use it to invert the operator. The proof is
`endpointMixedPathCoefficient_inner_eq_energy` followed by `endpointL2Energy_coercive`. -/
theorem endpointMixedPathCoefficient_coercive {T D L : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hD : 1 ≤ D) (hL : 0 ≤ L)
    (Kmix Ωmix : MixedCoefficient(T)) (a : A) (F G M Mt : ℝ → Coefficient)
    (cF : ContinuousOn F (Icc 0 T)) (cM : ContinuousOn M (Icc 0 T))
    (hF : ∀ t ∈ Icc 0 T, HasDerivWithinAt F ((M t).comp (F t)) (Icc 0 T) t)
    (hM : ∀ t ∈ Icc 0 T, HasDerivWithinAt M (Mt t) (Icc 0 T) t)
    (hMt : ContinuousOn Mt (Icc 0 T))
    (hGF : ∀ t ∈ Icc 0 T, (G t).comp (F t) = ContinuousLinearMap.id ℝ Vec3)
    (hGbound : ∀ t ∈ Icc 0 T, ‖G t‖ ≤ D) (hMbound : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ L)
    (hupper : ∀ t ∈ Icc 0 T, ∀ x : Vec3, ⟪endpointHessian (M t) (Mt t) x, x⟫_ℝ ≤ ‖x‖ ^ 2)
    (v : Path(T)) (hv : endpointIntegral T v = 0)
    (hK : (fun t => HalfHolder.eval a Kmix v t) =ᵐ[TimeMeasure(T)]
      fun t => kineticForm (F t) (v t))
    (hΩ : (fun t => HalfHolder.eval a Ωmix v t) =ᵐ[TimeMeasure(T)]
      fun t => vorticityForm (F t) (M t) (v t)) :
    (1 / (2 * D ^ 2 * (1 + L) ^ 2)) * ‖v‖ ^ 2 ≤
      ⟪HalfHolder.eval a (endpointMixedPathCoefficient hT.le Kmix Ωmix) v, v⟫_ℝ := by
  rw [endpointMixedPathCoefficient_inner_eq_energy hT.le Kmix Ωmix a F M cF cM v hv hK hΩ]
  exact endpointL2Energy_coercive hT hT₁ hD hL cF cM hF hM hMt hGF hGbound hMbound hupper v hv

section SpatialBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

end SpatialBounds


end

end TorusEuler
