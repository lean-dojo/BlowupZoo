/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PeriodicEulerMomentumJets.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Fourier.PeriodicLerayHigherJets
public import Euler.Torus.Fourier.SmoothPeriodicHolder
public import Euler.Torus.Limit.EulerJointRegularity
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The projected nonlinear term on spatial jets, and smoothness in time

The nonlinear term `-ℙ div(u ⊗ v)` of the projected Euler equation is bounded in the sup norms of
the spatial derivatives, at the cost of two derivatives.
`TorusEuler.contDiffOn_periodicEulerVelocity_of_integrated_projected_momentum` uses this for a
bootstrap in time: a periodic `u` with spatial derivatives continuous on `[0, S] × ℝ³` and
`u t = u 0 - ∫₀ᵗ ℙ div(u ⊗ u)` is smooth there. The bound is
`TorusEuler.norm_periodicProjectedMomentumJets_le`, and `Euler.Torus.Limit.PeriodicEulerLimit`
applies the theorem to the limit of the stages.

## Motivation

The limit velocity satisfies `u(t) = u(0) - ∫₀ᵗ ℙ div(u ⊗ u)`, and its spatial derivatives are
continuous in time. The proof of Proposition 8.1 of the paper (Section 8.1) concludes: the right
side is continuous in time in every spatial Hölder norm, so differentiating the equation gives
smoothness in time and space. This module makes that sentence precise. It shows that the
nonlinear term is a bounded bilinear map between spaces of spatial derivatives, at the cost of
two derivatives, and it derives the joint smoothness of the velocity on `[0, S] × ℝ³` from the
integrated equation.

## The idea

Measure a smooth periodic velocity by the sup norms of its derivatives up to an order `m`. The
map `(u, v) ↦ -ℙ div(u ⊗ v)` loses two derivatives in these norms. One is taken by the
divergence. The other is the price of the Leray projection `ℙ`, which is bounded on the Hölder
spaces `C^(m,1/2)` and not on `C^m`: the `C^(m+1,1/2)` norm of the product is bounded by the sup
norms of the derivatives up to the order `m + 2`. The result is
`‖jets_m(ℙ div(u ⊗ v))‖ ≤ C_m ‖jets_{m+2} u‖ ‖jets_{m+2} v‖`.

Smooth velocities with these norms do not form a Banach space. So the jets up to the order `m`
are placed in the closure `X_m` of their range inside the space of tuples of bounded continuous
functions, and the bilinear map is extended by continuity to `X_{m+2} × X_{m+2} → X_m`. The
integrated equation then holds in every `X_m`. If all the curves `t ↦ jets_m(u(t))` are of class
`C^n` in time, the right side is of class `C^n` in `X_m`, and its primitive is of class
`C^(n+1)`. By induction on `n` the curves are smooth in time in every `X_m`. The loss of two
derivatives at each step does no harm, because every order `m` is available. Joint smoothness
then follows from `Euler.Torus.Limit.EulerJointRegularity`.

## Main results

* **definition** `TorusEuler.smoothPeriodicVelocity`: the vector space of smooth periodic maps
  `ℝ³ → ℝ³`; `TorusEuler.PeriodicVelocityJetSpace`: the closure `X_m` of the tuples of derivatives
  up to the order `m` of such maps, a Banach space; `TorusEuler.periodicVelocityJets`: the tuple
  of a velocity as a point of `X_m`.
* **definition** `TorusEuler.periodicProjectedMomentum`: the field `-ℙ div(u ⊗ v)`, the right side
  of the projected Euler equation `∂ₜu = -ℙ div(u ⊗ u)`.
* **lemma** `TorusEuler.norm_periodicProjectedMomentumJets_le`: for all smooth periodic `u`, `v`
  and every `m`: `‖jets_m(-ℙ div(u ⊗ v))‖ ≤ C_m ‖jets_{m+2} u‖ ‖jets_{m+2} v‖` with the constant
  `C_m = periodicMomentumJetBound m`.
* **definition** `TorusEuler.periodicProjectedMomentumJets`: the bounded bilinear map
  `X_{m+2} × X_{m+2} → X_m` that extends the nonlinear term;
  `TorusEuler.periodicProjectedMomentumJets_apply` says that on smooth velocities it returns the
  derivatives of `-ℙ div(u ⊗ v)`.
* **lemma** `TorusEuler.continuousOn_periodicVelocityJets_of_joint_spatialJets`: if the spatial
  derivatives of a curve of smooth periodic velocities are continuous in `(t, x)` on
  `[0, S] × ℝ³`, then its jets are continuous in `t` on `[0, S]` in the norm of `X_m`.
* **all** `TorusEuler.contDiffOn_periodicEulerVelocity_of_integrated_projected_momentum`: let
  `S > 0`, let `u t` be smooth and periodic for `t ∈ [0, S]`, with every spatial derivative
  continuous in `(t, x)` on `[0, S] × ℝ³`. If `u t x = u 0 x - ∫₀ᵗ ℙ div(u ⊗ u)(x)` for all
  `t ∈ [0, S]` and all `x`, then `u` is smooth in `(t, x)` on `[0, S] × ℝ³`.
* **lemma** `TorusEuler.extendJetBilinear`: the extension of a bounded bilinear map along an
  isometry with dense range, with values in a Banach space.

## Relations

The Hölder estimates for products, for the divergence and for the Leray projection are from
`Euler.Torus.Fourier.TruncatedParentResidual`, `Euler.Torus.Fourier.SmoothPeriodicHolder` and
`Euler.Torus.Fourier.PeriodicLerayHigherJets`; the primitive in time is from
`Euler.Torus.Endpoint.TimeRegularity`. The passage from smooth curves of jets to joint smoothness
is `TorusEuler.contDiffOn_joint_of_spatialJets_time` with
`TorusEuler.integrated_spatialJets_of_zeroth` (`Euler.Torus.Limit.EulerJointRegularity`).

`Euler.Torus.Limit.PeriodicEulerLimit` uses the bilinear map of order zero to pass to the limit
in the equation of the stages, in
`TorusEuler.tendstoUniformlyOn_periodicProjectedMomentum_of_jetTuples`, and the last theorem for
the smoothness of the limit, in `TorusEuler.periodicProjectedEuler_of_stage_limits`. The jets of
a velocity are also used in `Euler.Torus.Terminal.ScheduledNormContinuity`.

## What stays open

The integrated equation and the continuity in time of the spatial derivatives are hypotheses;
`Euler.Torus.Limit.PeriodicEulerLimit` proves them for the limit of the stages. The result is on
closed intervals `[0, S]`. The constant `C_m` is explicit but not sharp, and the loss of two
derivatives is a feature of the sup norms used here, not of the equation.
-/

@[expose] public section

open BoundedContinuousFunction ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff Topology

namespace TorusEuler

noncomputable section

/-- Extension of bounded linear maps along a linear isometry `e : E → H` with dense range: the
bounded linear map of norm at most one that sends `f : E → F`, with `F` a Banach space, to the
unique bounded linear map `H → F` whose composition with `e` is `f`. -/
def extendAlongLinearIsometry
    {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (e : E →ₗᵢ[ℝ] H) (he : DenseRange e) :
    (E →L[ℝ] F) →L[ℝ] (H →L[ℝ] F) := by
  have he' : DenseRange e.toContinuousLinearMap := he
  have hU : IsUniformInducing e.toContinuousLinearMap := e.isometry.isUniformInducing
  exact LinearMap.mkContinuous
    { toFun := fun f => f.extend e.toContinuousLinearMap
      map_add' := fun f g => by
        apply ContinuousLinearMap.ext
        intro z
        refine he'.induction_on z ?_ ?_
        · exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
        · intro x
          simp only [_root_.add_apply,
            ContinuousLinearMap.extend_eq _ he' hU]
      map_smul' := fun c f => by
        apply ContinuousLinearMap.ext
        intro z
        refine he'.induction_on z ?_ ?_
        · exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
        · intro x
          simp only [_root_.smul_apply, RingHom.id_apply,
            ContinuousLinearMap.extend_eq _ he' hU] } 1
    (fun f => by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, NNReal.coe_one, one_mul] using
        f.opNorm_extend_le (N := 1) (e := e.toContinuousLinearMap) he
          (fun x => by simp))

/-- A bounded bilinear map has a bounded extension to the closure of its domain: for a linear
isometry `e : E → H` with dense range and a bounded bilinear map `B` on `E × E` with values in a
Banach space, the bounded bilinear map on `H × H` that agrees with `B` on the image of `e`. It
is used to extend the projected nonlinear term from the jets of smooth velocities to their
closure (`periodicProjectedMomentumJets`). -/
def extendJetBilinear
    {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (e : E →ₗᵢ[ℝ] H) (he : DenseRange e) (B : E →L[ℝ] E →L[ℝ] F) :
    H →L[ℝ] H →L[ℝ] F :=
  (extendAlongLinearIsometry e he).comp (B.extend e.toContinuousLinearMap)

private theorem extendJetBilinear_apply
    {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (e : E →ₗᵢ[ℝ] H) (he : DenseRange e) (B : E →L[ℝ] E →L[ℝ] F)
    (x y : E) : extendJetBilinear e he B (e x) (e y) = B x y := by
  unfold extendJetBilinear
  let i := e.toContinuousLinearMap
  have hi : DenseRange i := he
  have hU : IsUniformInducing i := e.isometry.isUniformInducing
  change ((B.extend i (i x)).extend i) (i y) = B x y
  calc
    _ = B.extend i (i x) y := ContinuousLinearMap.extend_eq _ hi hU y
    _ = B x y := congrArg (fun L : E →L[ℝ] F => L y)
      (ContinuousLinearMap.extend_eq B hi hU x)

/-- Time bootstrapping can take place in the completions of the spaces of compatible
periodic spatial jets, with a finite derivative loss in each projected momentum bound. -/
private theorem contDiffOn_jetTower_of_integrated
    {X : ℕ → Type*} [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
    [∀ m, CompleteSpace (X m)] {S : ℝ} (hS : 0 < S)
    (J : ∀ m, ℝ → X m) (r : ℕ → ℕ)
    (B : ∀ m, X (r m) →L[ℝ] X (r m) →L[ℝ] X m)
    (hcont : ∀ m, ContinuousOn (J m) (Icc 0 S))
    (hEq : ∀ m t, t ∈ Icc 0 S →
      J m t = J m 0 + endpointPrimitive (fun s => B m (J (r m) s) (J (r m) s)) t) :
    ∀ m, ContDiffOn ℝ ∞ (J m) (Icc 0 S) := by
  have h (n : ℕ) : ∀ m, ContDiffOn ℝ n (J m) (Icc 0 S) := by
    induction n with
    | zero => exact fun m => contDiffOn_zero.mpr (hcont m)
    | succ n hn =>
      intro m
      have hb := ((B m).contDiff.comp_contDiffOn (hn (r m))).clm_apply (hn (r m))
      rw [Nat.cast_succ]
      exact (contDiffOn_const.add (contDiffOn_endpointPrimitive_succ hS hb)).congr (hEq m)
  exact fun m => contDiffOn_infty.mpr fun n => h n m


/-- A continuous periodic function on `ℝ³` with values in a normed group is bounded. -/
theorem exists_uniformBound_of_periodic {F : Type*} [NormedAddCommGroup F]
    {f : Vec3 → F} (hper : SpatiallyPeriodic f) (hf : Continuous f) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨g, hg, _⟩ := hper.existsUnique_torusFunction
  have hg' : Continuous g := isOpenQuotientMap_toUnitTorus.isQuotientMap.continuous_iff.mpr <| by
    simpa only [show g ∘ toUnitTorus = f from funext hg] using hf
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg'.continuousOn
  exact ⟨C, fun x => by rw [← hg x]; exact hC _ (mem_univ _)⟩

/-- Smooth periodic Euclidean velocity lifts form a real vector space: the subspace of the maps
`ℝ³ → ℝ³` that are smooth and invariant under the translations by `ℤ³`. Its elements are the
smooth velocity fields on the torus, written on `ℝ³`. The limit argument regards a velocity at
one time as a point of this space. -/
def smoothPeriodicVelocity : Submodule ℝ (Vec3 → Vec3) where
  carrier := {v | ContDiff ℝ ∞ v ∧ SpatiallyPeriodic v}
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl⟩
  add_mem' := by
    rintro v w ⟨hv, hvp⟩ ⟨hw, hwp⟩
    exact ⟨hv.add hw, fun n x => by simp only [Pi.add_apply, hvp n x, hwp n x]⟩
  smul_mem' := by
    rintro c v ⟨hv, hvp⟩
    exact ⟨contDiff_const.smul hv, fun n x => by simp only [Pi.smul_apply, hvp n x]⟩

/-- An element of `smoothPeriodicVelocity` is a smooth function on `ℝ³`. -/
theorem smoothPeriodicVelocity_smooth (v : smoothPeriodicVelocity) :
    ContDiff ℝ ∞ (v : Vec3 → Vec3) :=
  v.property.1

/-- An element of `smoothPeriodicVelocity` is periodic. -/
theorem smoothPeriodicVelocity_periodic (v : smoothPeriodicVelocity) :
    SpatiallyPeriodic (v : Vec3 → Vec3) :=
  v.property.2

/-- The bounded jets of order `m` of velocity fields are a normed group for the sup norm. -/
local instance (m : ℕ) : NormedAddCommGroup (BoundedSpatialJet Vec3 Vec3 m) :=
  inferInstanceAs (NormedAddCommGroup
    (Vec3 →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin m => Vec3) Vec3))
/-- The bounded jets of order `m` of velocity fields are a real normed space. -/
local instance (m : ℕ) : NormedSpace ℝ (BoundedSpatialJet Vec3 Vec3 m) :=
  inferInstanceAs (NormedSpace ℝ
    (Vec3 →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin m => Vec3) Vec3))
/-- The tuples of bounded jets through the order `m` of velocity fields are a normed group. -/
local instance (m : ℕ) : NormedAddCommGroup (SpatialJetTuple Vec3 Vec3 m) :=
  inferInstanceAs (NormedAddCommGroup (∀ i : Fin (m + 1), BoundedSpatialJet Vec3 Vec3 i))
/-- The tuples of bounded jets through the order `m` of velocity fields are a real normed
space. -/
local instance (m : ℕ) : NormedSpace ℝ (SpatialJetTuple Vec3 Vec3 m) :=
  inferInstanceAs (NormedSpace ℝ (∀ i : Fin (m + 1), BoundedSpatialJet Vec3 Vec3 i))
/-- The space of the tuples of bounded jets through the order `m` of velocity fields is a
Banach space: every Cauchy sequence in it converges. -/
local instance (m : ℕ) : CompleteSpace (SpatialJetTuple Vec3 Vec3 m) :=
  inferInstanceAs (CompleteSpace (∀ i : Fin (m + 1),
    Vec3 →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin (i : ℕ) => Vec3) Vec3))

/-- The derivative of order `m` of a smooth periodic velocity, as a bounded continuous function
on `ℝ³` with values in the `m`-linear maps. It is bounded because it is continuous and
periodic. -/
def smoothPeriodicVelocityJet (m : ℕ) (v : smoothPeriodicVelocity) :
    BoundedSpatialJet Vec3 Vec3 m := by
  let f := iteratedFDeriv ℝ m (v : Vec3 → Vec3)
  have hcont : Continuous f := (smoothPeriodicVelocity_smooth v).continuous_iteratedFDeriv (by simp)
  let h := exists_uniformBound_of_periodic
    (spatiallyPeriodic_iteratedFDeriv (smoothPeriodicVelocity_periodic v) m) hcont
  exact BoundedContinuousFunction.mkOfBound ⟨f, hcont⟩ (h.choose + h.choose)
    (fun x y => dist_le_norm_add_norm _ _ |>.trans (add_le_add (h.choose_spec x) (h.choose_spec y)))

@[simp] private theorem smoothPeriodicVelocityJet_apply (m : ℕ) (v : smoothPeriodicVelocity)
    (x : Vec3) :
    smoothPeriodicVelocityJet m v x = iteratedFDeriv ℝ m (v : Vec3 → Vec3) x :=
  rfl

/-- The canonical finite jet tuple of a smooth periodic velocity: the linear map that sends `v`
to the tuple of its derivatives of the orders `0, …, m`, each a bounded continuous function. -/
def smoothPeriodicVelocityJets (m : ℕ) :
    smoothPeriodicVelocity →ₗ[ℝ] SpatialJetTuple Vec3 Vec3 m where
  toFun v i := smoothPeriodicVelocityJet i v
  map_add' v w := by
    funext i
    apply BoundedContinuousFunction.ext
    intro x
    simp only [Pi.add_apply, smoothPeriodicVelocityJet_apply, add_apply]
    exact iteratedFDeriv_add_apply
      (((smoothPeriodicVelocity_smooth v).of_le (by simp)).contDiffAt)
      (((smoothPeriodicVelocity_smooth w).of_le (by simp)).contDiffAt)
  map_smul' c v := by
    funext i
    apply BoundedContinuousFunction.ext
    intro x
    simp only [RingHom.id_apply, Pi.smul_apply, smoothPeriodicVelocityJet_apply,
      smul_apply]
    exact iteratedFDeriv_const_smul_apply
      (((smoothPeriodicVelocity_smooth v).of_le (by simp)).contDiffAt)

/-- A smooth periodic velocity is determined by its jet tuple: the map
`smoothPeriodicVelocityJets m` is injective, since the component of order zero is the velocity
itself. -/
theorem smoothPeriodicVelocityJets_injective (m : ℕ) :
    Function.Injective (smoothPeriodicVelocityJets m) := by
  intro v w h
  apply Subtype.ext
  funext x
  have hx := congrArg (fun U : SpatialJetTuple Vec3 Vec3 m =>
    continuousMultilinearCurryFin0 ℝ Vec3 Vec3 (U 0 x)) h
  let C := continuousMultilinearCurryFin0 ℝ Vec3 Vec3
  change C (smoothPeriodicVelocityJet 0 v x) = C (smoothPeriodicVelocityJet 0 w x) at hx
  simpa only [smoothPeriodicVelocityJet_apply, iteratedFDeriv_zero_eq_comp,
    Function.comp_apply, LinearIsometryEquiv.apply_symm_apply, C] using hx

/-- The Banach space obtained by completing the compatible periodic velocity jets: the closure,
in the space of tuples of bounded continuous functions with the sup norms, of the set of the jet
tuples through the order `m` of smooth periodic velocities. It plays the role of the space `C^m`
of periodic velocities in the bootstrap in time; a closed subspace of a Banach space is a Banach
space, so curves in it can be integrated. -/
abbrev PeriodicVelocityJetSpace (m : ℕ) :=
  (LinearMap.range (smoothPeriodicVelocityJets m)).topologicalClosure

/-- The inclusion of the jet tuples of smooth periodic velocities into their closure
`PeriodicVelocityJetSpace m`, as a linear isometry. -/
def periodicVelocityJetInclusion (m : ℕ) :
    LinearMap.range (smoothPeriodicVelocityJets m) →ₗᵢ[ℝ] PeriodicVelocityJetSpace m where
  toLinearMap := Submodule.inclusion (LinearMap.range (smoothPeriodicVelocityJets m)).le_topologicalClosure
  norm_map' _ := rfl

/-- The jet tuples of smooth periodic velocities are dense in `PeriodicVelocityJetSpace m`. -/
theorem denseRange_periodicVelocityJetInclusion (m : ℕ) :
    DenseRange (periodicVelocityJetInclusion m) :=
  (denseRange_inclusion_iff subset_closure).2 subset_rfl

/-- The linear equivalence between the smooth periodic velocities and the set of their jet
tuples through the order `m`. -/
def smoothPeriodicVelocityJetRangeEquiv (m : ℕ) :=
  LinearEquiv.ofInjective (smoothPeriodicVelocityJets m) (smoothPeriodicVelocityJets_injective m)

/-- The linear map that sends a smooth periodic velocity to its jet tuple through the order
`m`, as a point of `PeriodicVelocityJetSpace m`. -/
def periodicVelocityJetsLinear (m : ℕ) : smoothPeriodicVelocity →ₗ[ℝ] PeriodicVelocityJetSpace m :=
  (periodicVelocityJetInclusion m).toLinearMap.comp (smoothPeriodicVelocityJetRangeEquiv m).toLinearMap

/-- A smooth velocity defines a compatible jet in the completed spatial jet space: the tuple of
the derivatives of `u` of the orders `0, …, m`, as a point of `PeriodicVelocityJetSpace m`. Its
norm is the largest of the sup norms of these derivatives. A curve of velocities is continuous or
smooth in time "in `C^m`" when the curve of these tuples is. -/
def periodicVelocityJets (m : ℕ) (u : smoothPeriodicVelocity) : PeriodicVelocityJetSpace m :=
  periodicVelocityJetsLinear m u

/-- The component of order `i` of `periodicVelocityJets m u`, at a point `x`, is the derivative
of order `i` of `u` at `x`. -/
@[simp] theorem periodicVelocityJets_apply (m : ℕ) (u : smoothPeriodicVelocity)
    (i : Fin (m + 1)) (x : Vec3) :
    (periodicVelocityJets m u : SpatialJetTuple Vec3 Vec3 m) i x =
      iteratedFDeriv ℝ (i : ℕ) (u : Vec3 → Vec3) x :=
  rfl

private def periodicVelocityJetComponent (m : ℕ) (i : Fin (m + 1)) :
    PeriodicVelocityJetSpace m →L[ℝ] BoundedSpatialJet Vec3 Vec3 i :=
  (ContinuousLinearMap.proj i).comp (PeriodicVelocityJetSpace m).subtypeL

private theorem norm_periodicVelocityJet_le (m : ℕ) (u : smoothPeriodicVelocity)
    (i : Fin (m + 1)) (x : Vec3) :
    ‖iteratedFDeriv ℝ (i : ℕ) (u : Vec3 → Vec3) x‖ ≤ ‖periodicVelocityJets m u‖ :=
  ((smoothPeriodicVelocityJet i u).norm_coe_le_norm x).trans <|
    norm_le_pi_norm (smoothPeriodicVelocityJets m u) i

/-- The signed bilinear expression in the projected Euler evolution: the field `-ℙ div(u ⊗ v)`,
where `u ⊗ v` is the tensor with the entries `uᵢ vⱼ`, the divergence is taken in the second index
and `ℙ` is the Leray projection on periodic fields. A smooth periodic divergence-free velocity
with `∂ₜu = periodicProjectedMomentum u u` solves the Euler equations with a pressure
(`exists_isEulerSolution_of_periodicProjectedMomentum`). -/
def periodicProjectedMomentum (u v : Vec3 → Vec3) : Vec3 → Vec3 :=
  -periodicLerayHolderLift (momentumTensorDivergence ∘ fderiv ℝ (fun x => momentumTensor (u x) (v x)))

/-- The tensor `u ⊗ v` of two smooth periodic velocities is a smooth function on `ℝ³`. -/
theorem periodicMomentumTensor_smooth (u v : smoothPeriodicVelocity) :
    ContDiff ℝ ∞ (fun x : Vec3 => momentumTensor ((u : Vec3 → Vec3) x) ((v : Vec3 → Vec3) x)) :=
  (momentumTensor.contDiff.comp (smoothPeriodicVelocity_smooth u)).clm_apply
    (smoothPeriodicVelocity_smooth v)

/-- The divergence `div(u ⊗ v)` of the tensor of two smooth periodic velocities, as a smooth
periodic velocity. -/
def periodicMomentumDivergence (u v : smoothPeriodicVelocity) : smoothPeriodicVelocity := by
  let q := fun x : Vec3 => momentumTensor ((u : Vec3 → Vec3) x) ((v : Vec3 → Vec3) x)
  have hper : SpatiallyPeriodic q := by
    intro n x
    dsimp only [q]
    rw [smoothPeriodicVelocity_periodic u n x, smoothPeriodicVelocity_periodic v n x]
  refine ⟨momentumTensorDivergence ∘ fderiv ℝ q, ?_, ?_⟩
  · exact momentumTensorDivergence.contDiff.comp
      ((periodicMomentumTensor_smooth u v).fderiv_right (by simp))
  · intro n x
    have hD : fderiv ℝ q (x + latticeVector n) = fderiv ℝ q x := by
      rw [← fderiv_comp_add_right]
      exact congrArg (fun f : Vec3 → MomentumTensor => fderiv ℝ f x) (funext (hper n))
    exact congrArg momentumTensorDivergence hD

private theorem periodicMomentumDivergence_apply (u v : smoothPeriodicVelocity) (x : Vec3) :
    (periodicMomentumDivergence u v : Vec3 → Vec3) x =
      momentumTensorDivergence (fderiv ℝ (fun y => momentumTensor
        ((u : Vec3 → Vec3) y) ((v : Vec3 → Vec3) y)) x) :=
  rfl

/-- The map `(u, v) ↦ div(u ⊗ v)` as a bilinear map on the smooth periodic velocities. -/
def periodicMomentumDivergenceBilinear :
    smoothPeriodicVelocity →ₗ[ℝ] smoothPeriodicVelocity →ₗ[ℝ] smoothPeriodicVelocity :=
  LinearMap.mk₂ ℝ periodicMomentumDivergence
    (fun u v w => by
      apply Subtype.ext
      funext x
      simp only [periodicMomentumDivergence_apply, Submodule.coe_add, Pi.add_apply, map_add, _root_.add_apply]
      rw [show (fun y : Vec3 => momentumTensor ((u : Vec3 → Vec3) y) ((w : Vec3 → Vec3) y) +
          momentumTensor ((v : Vec3 → Vec3) y) ((w : Vec3 → Vec3) y)) =
          ((fun y => momentumTensor ((u : Vec3 → Vec3) y) ((w : Vec3 → Vec3) y)) +
          (fun y => momentumTensor ((v : Vec3 → Vec3) y) ((w : Vec3 → Vec3) y))) from rfl,
        fderiv_add ((periodicMomentumTensor_smooth u w).differentiable (by simp) x)
          ((periodicMomentumTensor_smooth v w).differentiable (by simp) x), map_add])
    (fun c u v => by
      apply Subtype.ext
      funext x
      simp only [periodicMomentumDivergence_apply, Submodule.coe_smul, Pi.smul_apply, map_smul, _root_.smul_apply]
      rw [show (fun y : Vec3 => c • momentumTensor ((u : Vec3 → Vec3) y) ((v : Vec3 → Vec3) y)) =
          c • (fun y => momentumTensor ((u : Vec3 → Vec3) y) ((v : Vec3 → Vec3) y)) from rfl,
        fderiv_const_smul ((periodicMomentumTensor_smooth u v).differentiable (by simp) x),
        map_smul])
    (fun u v w => by
      apply Subtype.ext
      funext x
      simp only [periodicMomentumDivergence_apply, Submodule.coe_add, Pi.add_apply, map_add]
      rw [show (fun y : Vec3 => momentumTensor ((u : Vec3 → Vec3) y) ((v : Vec3 → Vec3) y) +
          momentumTensor ((u : Vec3 → Vec3) y) ((w : Vec3 → Vec3) y)) =
          ((fun y => momentumTensor ((u : Vec3 → Vec3) y) ((v : Vec3 → Vec3) y)) +
          (fun y => momentumTensor ((u : Vec3 → Vec3) y) ((w : Vec3 → Vec3) y))) from rfl,
        fderiv_add ((periodicMomentumTensor_smooth u v).differentiable (by simp) x)
          ((periodicMomentumTensor_smooth u w).differentiable (by simp) x), map_add])
    (fun c u v => by
      apply Subtype.ext
      funext x
      simp only [periodicMomentumDivergence_apply, Submodule.coe_smul, Pi.smul_apply, map_smul]
      rw [show (fun y : Vec3 => c • momentumTensor ((u : Vec3 → Vec3) y) ((v : Vec3 → Vec3) y)) =
          c • (fun y => momentumTensor ((u : Vec3 → Vec3) y) ((v : Vec3 → Vec3) y)) from rfl,
        fderiv_const_smul ((periodicMomentumTensor_smooth u v).differentiable (by simp) x),
        map_smul])

private theorem periodicLerayHolderLift_smul_smooth (c : ℝ) (f : smoothPeriodicVelocity) :
    periodicLerayHolderLift (c • (f : Vec3 → Vec3)) = c • periodicLerayHolderLift f := by
  have hf := spatialHolderHalf_of_contDiff_periodic (smoothPeriodicVelocity_smooth f)
    (smoothPeriodicVelocity_periodic f) 0
  obtain ⟨u, hu, _⟩ := exists_halfHolder_of_spatialHolderHalf_zero (smoothPeriodicVelocity_periodic f) hf
  have huv (x : Vec3) : HalfHolder.eval (toUnitTorus x) (c • u) = (c • (f : Vec3 → Vec3)) x := by
    rw [map_smul, hu]
    rfl
  rw [← funext huv, ← funext hu, periodicLerayHolderLift_pullback, periodicLerayHolderLift_pullback, map_smul]
  funext x
  exact (HalfHolder.eval (toUnitTorus x)).map_smul _ _

/-- The map `f ↦ -ℙf`, minus the Leray projection, as a linear map on the smooth periodic
velocities. The projection of a smooth periodic field is smooth and periodic. -/
def signedPeriodicLeray : smoothPeriodicVelocity →ₗ[ℝ] smoothPeriodicVelocity where
  toFun f := ⟨-periodicLerayHolderLift f,
    contDiff_infty.mpr fun m =>
      ((spatialHolderHalf_periodicLerayHolderLift (smoothPeriodicVelocity_periodic f)
        (spatialHolderHalf_of_contDiff_periodic (smoothPeriodicVelocity_smooth f)
          (smoothPeriodicVelocity_periodic f) m)).1.1).neg,
    fun n x => by simp only [Pi.neg_apply, spatiallyPeriodic_periodicLerayHolderLift _ n x]⟩
  map_add' f g := by
    apply Subtype.ext
    change -periodicLerayHolderLift ((f : Vec3 → Vec3) + g) =
      -periodicLerayHolderLift f + -periodicLerayHolderLift g
    rw [periodicLerayHolderLift_add (smoothPeriodicVelocity_periodic f) (smoothPeriodicVelocity_periodic g)
      (spatialHolderHalf_of_contDiff_periodic (smoothPeriodicVelocity_smooth f)
        (smoothPeriodicVelocity_periodic f) 0)
      (spatialHolderHalf_of_contDiff_periodic (smoothPeriodicVelocity_smooth g)
        (smoothPeriodicVelocity_periodic g) 0), neg_add]
  map_smul' c f := by
    apply Subtype.ext
    change -periodicLerayHolderLift (c • (f : Vec3 → Vec3)) = c • -periodicLerayHolderLift f
    rw [periodicLerayHolderLift_smul_smooth, smul_neg]

/-- The map `(u, v) ↦ -ℙ div(u ⊗ v)` as a bilinear map on the smooth periodic velocities. Its
value is `periodicProjectedMomentum u v`. -/
def periodicProjectedMomentumBilinear :
    smoothPeriodicVelocity →ₗ[ℝ] smoothPeriodicVelocity →ₗ[ℝ] smoothPeriodicVelocity :=
  periodicMomentumDivergenceBilinear.compr₂ signedPeriodicLeray

private theorem periodicProjectedMomentumBilinear_coe (u v : smoothPeriodicVelocity) :
    (periodicProjectedMomentumBilinear u v : Vec3 → Vec3) = periodicProjectedMomentum u v :=
  rfl

private theorem norm_iteratedFDeriv_le_holderNorm
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Vec3 → F} {m : ℕ}
    (hf : SpatialHolderHalf m f) {j : ℕ} (hj : j ≤ m) (x : Vec3) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ spatialHolderHalfNorm m f := by
  have hsemi (k : ℕ) (hk : k ≤ m) :
      0 ≤ spatialHolderHalfSeminorm (iteratedFDeriv ℝ k f) := by
    have h := le_ciSup (hf.2 k hk).2 ((0 : Vec3), (0 : Vec3))
    rw [show spatialHolderHalfQuotient (iteratedFDeriv ℝ k f) (0, 0) = 0 by
      simp [spatialHolderHalfQuotient]] at h
    exact h
  have hsup (k : ℕ) (hk : k ≤ m) : 0 ≤ spatialSupNorm (iteratedFDeriv ℝ k f) :=
    (norm_nonneg _).trans (norm_le_spatialSupNorm (hf.2 k hk).1 0)
  refine (norm_le_spatialSupNorm (hf.2 j hj).1 x).trans <|
    (le_add_of_nonneg_right (hsemi j hj)).trans ?_
  unfold spatialHolderHalfNorm
  exact Finset.single_le_sum (s := Finset.range (m + 1))
    (fun k hk => add_nonneg (hsup k (Finset.mem_range_succ_iff.mp hk))
      (hsemi k (Finset.mem_range_succ_iff.mp hk)))
    (Finset.mem_range_succ_iff.mpr hj)

private theorem periodicVelocityHolderNorm_le (m : ℕ) (u : smoothPeriodicVelocity) :
    SpatialHolderHalf m (u : Vec3 → Vec3) ∧
      spatialHolderHalfNorm m (u : Vec3 → Vec3) ≤
        (3 * (m + 1) : ℝ) * ‖periodicVelocityJets (m + 1) u‖ := by
  let R := ‖periodicVelocityJets (m + 1) u‖
  have h := spatialHolderHalf_of_bounded_jets (m := m) (smoothPeriodicVelocity_smooth u)
    (fun _ => R) (fun j hj x => norm_periodicVelocityJet_le (m + 1) u
      ⟨j, Nat.lt_succ_of_le hj⟩ x)
  refine ⟨h.1, h.2.trans ?_⟩
  have hsqrt : Real.sqrt (2 * R * R) ≤ 2 * R := Real.sqrt_le_iff.2
    ⟨by dsimp only [R]; positivity, by nlinarith [sq_nonneg R]⟩
  calc
    _ ≤ ∑ _ ∈ Finset.range (m + 1), (3 * R) :=
      Finset.sum_le_sum fun _ _ => by linarith
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, R]
      ring

/-- The constant `C_m` of `norm_periodicProjectedMomentumJets_le`: a product of the norm of the
Leray projection on `C^(0,1/2)`, the norms of the divergence and of the tensor product, and
factors that depend on `m` only. -/
def periodicMomentumJetBound (m : ℕ) : ℝ :=
  (2 * Real.sqrt 2 * ‖endpointStrongSpatialLeray‖) *
    ‖momentumTensorDivergence‖ *
    (3 * (m + 2) * ‖momentumTensor‖ * (2 : ℝ)^(m + 1)) *
    (3 * (m + 2)) ^ 2

private theorem nonneg_periodicMomentumJetBound (m : ℕ) : 0 ≤ periodicMomentumJetBound m := by
  unfold periodicMomentumJetBound
  positivity

/-- The projected nonlinear term loses two derivatives in the sup norms of the jets: for all
smooth periodic velocities `u`, `v` and every `m`,
`‖jets_m(-ℙ div(u ⊗ v))‖ ≤ periodicMomentumJetBound m * ‖jets_{m+2} u‖ * ‖jets_{m+2} v‖`, where
`jets_m` is `periodicVelocityJets m`. This bound makes the nonlinear term a bounded bilinear map
between the jet spaces, which the bootstrap in time needs. The proof passes through Hölder
norms: the jets up to the order `m + 2` bound the `C^(m+1,1/2)` norms of `u` and `v`, hence of
`u ⊗ v`; the divergence maps to `C^(m,1/2)`, on which the Leray projection is bounded; and the
`C^(m,1/2)` norm bounds the sup norms of the derivatives up to the order `m`. -/
theorem norm_periodicProjectedMomentumJets_le (m : ℕ) (u v : smoothPeriodicVelocity) :
    ‖periodicVelocityJets m (periodicProjectedMomentumBilinear u v)‖ ≤ periodicMomentumJetBound m *
      ‖periodicVelocityJets (m + 2) u‖ * ‖periodicVelocityJets (m + 2) v‖ := by
  let p := periodicMomentumDivergence u v
  let q := periodicLerayHolderLift (p : Vec3 → Vec3)
  have hu := periodicVelocityHolderNorm_le (m + 1) u
  have hv := periodicVelocityHolderNorm_le (m + 1) v
  have hq := spatialHolderHalf_bilinear momentumTensor hu.1 hv.1
  have hD := spatialHolderHalf_contraction_fderiv momentumTensorDivergence hq.1
  have hP := spatialHolderHalf_periodicLerayHolderLift (smoothPeriodicVelocity_periodic p) hD.1
  have hu₀ : 0 ≤ spatialHolderHalfNorm (m + 1) (u : Vec3 → Vec3) := by
    exact (norm_nonneg _).trans (norm_iteratedFDeriv_le_holderNorm hu.1 (Nat.zero_le _) 0)
  have hv₀ : 0 ≤ spatialHolderHalfNorm (m + 1) (v : Vec3 → Vec3) := by
    exact (norm_nonneg _).trans (norm_iteratedFDeriv_le_holderNorm hv.1 (Nat.zero_le _) 0)
  have hbound : spatialHolderHalfNorm m q ≤ periodicMomentumJetBound m *
      ‖periodicVelocityJets (m + 2) u‖ * ‖periodicVelocityJets (m + 2) v‖ := by
    have hC : 0 ≤ 2 * Real.sqrt 2 * ‖endpointStrongSpatialLeray‖ := by positivity
    calc
      spatialHolderHalfNorm m q ≤ (2 * Real.sqrt 2 * ‖endpointStrongSpatialLeray‖) *
          spatialHolderHalfNorm m (p : Vec3 → Vec3) := hP.2
      _ ≤ (2 * Real.sqrt 2 * ‖endpointStrongSpatialLeray‖) *
          (‖momentumTensorDivergence‖ * spatialHolderHalfNorm (m + 1)
            (fun x => momentumTensor ((u : Vec3 → Vec3) x) ((v : Vec3 → Vec3) x))) := by
        gcongr
        exact hD.2
      _ ≤ (2 * Real.sqrt 2 * ‖endpointStrongSpatialLeray‖) *
          (‖momentumTensorDivergence‖ * ((3 * ((m + 1 : ℕ) + 1) * ‖momentumTensor‖ *
            (2 : ℝ)^(m + 1)) * spatialHolderHalfNorm (m + 1) (u : Vec3 → Vec3) *
            spatialHolderHalfNorm (m + 1) (v : Vec3 → Vec3))) := by
        gcongr
        simpa only [Nat.cast_add, Nat.cast_one] using hq.2
      _ ≤ (2 * Real.sqrt 2 * ‖endpointStrongSpatialLeray‖) *
          (‖momentumTensorDivergence‖ * ((3 * ((m + 1 : ℕ) + 1) * ‖momentumTensor‖ *
            (2 : ℝ)^(m + 1)) * ((3 * ((m + 1 : ℕ) + 1) : ℝ) * ‖periodicVelocityJets (m + 2) u‖) *
            ((3 * ((m + 1 : ℕ) + 1) : ℝ) * ‖periodicVelocityJets (m + 2) v‖))) := by
        gcongr
        · simpa only [Nat.cast_add, Nat.cast_one] using hu.2
        · simpa only [Nat.cast_add, Nat.cast_one] using hv.2
      _ = _ := by
        simp only [periodicMomentumJetBound, Nat.cast_add, Nat.cast_one]
        ring
  change ‖smoothPeriodicVelocityJets m (periodicProjectedMomentumBilinear u v)‖ ≤ _
  have hnonneg : 0 ≤ periodicMomentumJetBound m * ‖periodicVelocityJets (m + 2) u‖ *
      ‖periodicVelocityJets (m + 2) v‖ :=
    mul_nonneg (mul_nonneg (nonneg_periodicMomentumJetBound m) (norm_nonneg _)) (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg hnonneg).2
  intro i
  apply BoundedContinuousFunction.norm_le hnonneg |>.2
  intro x
  change ‖smoothPeriodicVelocityJet i (periodicProjectedMomentumBilinear u v) x‖ ≤ _
  rw [smoothPeriodicVelocityJet_apply, periodicProjectedMomentumBilinear_coe,
    show periodicProjectedMomentum u v = -q from rfl, iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
  exact (norm_iteratedFDeriv_le_holderNorm hP.1 (Nat.le_of_lt_succ i.isLt) x).trans hbound

set_option maxHeartbeats 650000 in
/-- The map `(u, v) ↦ -ℙ div(u ⊗ v)` read on jet tuples: a bounded bilinear map from the jet
tuples through the order `m + 2` of smooth periodic velocities to `PeriodicVelocityJetSpace m`,
with norm at most `periodicMomentumJetBound m`. -/
def boundedPeriodicMomentumOnSmoothJets (m : ℕ) :
    LinearMap.range (smoothPeriodicVelocityJets (m + 2)) →L[ℝ]
      LinearMap.range (smoothPeriodicVelocityJets (m + 2)) →L[ℝ] PeriodicVelocityJetSpace m := by
  let e := smoothPeriodicVelocityJetRangeEquiv (m + 2)
  let j := periodicVelocityJetsLinear m
  let B := ((periodicProjectedMomentumBilinear.compr₂ j).compl₂ e.symm.toLinearMap).comp e.symm.toLinearMap
  refine B.mkContinuous₂ (periodicMomentumJetBound m) ?_
  intro a b
  obtain ⟨u, rfl⟩ := e.surjective a
  obtain ⟨v, rfl⟩ := e.surjective b
  change ‖j (periodicProjectedMomentumBilinear (e.symm (e u)) (e.symm (e v)))‖ ≤ _
  rw [e.symm_apply_apply, e.symm_apply_apply]
  exact norm_periodicProjectedMomentumJets_le m u v

/-- The actual signed periodic Euler momentum is bounded bilinear from order
`m+2` compatible velocities to order `m` compatible jets: the bounded bilinear map
`PeriodicVelocityJetSpace (m + 2) × PeriodicVelocityJetSpace (m + 2) → PeriodicVelocityJetSpace m`
that extends `(u, v) ↦ -ℙ div(u ⊗ v)` by continuity from the jets of smooth periodic velocities.
With it the right side of the projected Euler equation is a continuous function of the jets, so
uniform limits and derivatives in time pass through it. -/
def periodicProjectedMomentumJets (m : ℕ) :
    PeriodicVelocityJetSpace (m + 2) →L[ℝ]
      PeriodicVelocityJetSpace (m + 2) →L[ℝ] PeriodicVelocityJetSpace m :=
  extendJetBilinear (periodicVelocityJetInclusion (m + 2))
    (denseRange_periodicVelocityJetInclusion (m + 2)) (boundedPeriodicMomentumOnSmoothJets m)

private theorem periodicProjectedMomentumJets_smooth (m : ℕ) (u v : smoothPeriodicVelocity) :
    periodicProjectedMomentumJets m (periodicVelocityJets (m + 2) u) (periodicVelocityJets (m + 2) v) =
      periodicVelocityJets m (periodicProjectedMomentumBilinear u v) := by
  change extendJetBilinear _ _ (boundedPeriodicMomentumOnSmoothJets m)
    (periodicVelocityJetInclusion (m + 2) (smoothPeriodicVelocityJetRangeEquiv (m + 2) u))
    (periodicVelocityJetInclusion (m + 2) (smoothPeriodicVelocityJetRangeEquiv (m + 2) v)) = _
  rw [extendJetBilinear_apply]
  simp only [boundedPeriodicMomentumOnSmoothJets, LinearMap.mkContinuous₂_apply, LinearMap.comp_apply,
    LinearMap.compl₂_apply, LinearMap.compr₂_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    periodicVelocityJets]

/-- On smooth periodic inputs, the bounded momentum map returns the actual
spatial derivatives of the signed projected tensor divergence: for smooth periodic `u` and `v`,
the component of order `i ≤ m` of `periodicProjectedMomentumJets m` at their jets, at a point
`x`, is the derivative of order `i` of `-ℙ div(u ⊗ v)` at `x`. So the extended map is the
nonlinear term of the equation wherever it is evaluated on a velocity. The proof: the extension
agrees with the original map on the jets of smooth velocities. -/
theorem periodicProjectedMomentumJets_apply (m : ℕ) (u v : smoothPeriodicVelocity)
    (i : Fin (m + 1)) (x : Vec3) :
    (periodicProjectedMomentumJets m (periodicVelocityJets (m + 2) u)
      (periodicVelocityJets (m + 2) v) : SpatialJetTuple Vec3 Vec3 m) i x =
      iteratedFDeriv ℝ (i : ℕ) (periodicProjectedMomentum u v) x := by
  rw [periodicProjectedMomentumJets_smooth, periodicVelocityJets_apply,
    periodicProjectedMomentumBilinear_coe]


private theorem smoothPeriodicVelocityJet_hasFDerivAt (u : smoothPeriodicVelocity) (m : ℕ) (x : Vec3) :
    HasFDerivAt (fun y => smoothPeriodicVelocityJet m u y)
      ((smoothPeriodicVelocityJet (m + 1) u x).curryLeft) x := by
  simp only [smoothPeriodicVelocityJet_apply]
  have h := (smoothPeriodicVelocity_smooth u).contDiffOn.ftaylorSeriesWithin (s := univ) uniqueDiffOn_univ
  have hm : (m : ℕ∞ω) < ∞ := by exact_mod_cast (ENat.natCast_lt_top m)
  simpa only [ftaylorSeriesWithin, iteratedFDerivWithin_univ] using
    (h.fderivWithin m hm x (mem_univ x)).hasFDerivAt (univ_mem : univ ∈ 𝓝 x)

/-- Joint smoothness up to the initial face follows from spatial jet continuity
and the integrated evolution with the actual signed periodic Leray momentum.

Let `S > 0` and let `u` be a curve of smooth periodic velocities. If for every `m` the curve
`t ↦ periodicVelocityJets m (u t)` is continuous on `[0, S]`, and
`u t x = u 0 x - ∫₀ᵗ ℙ div(u ⊗ u)(x)` for all `t ∈ [0, S]` and all `x`, then `(t, x) ↦ u t x` is
smooth on `[0, S] × ℝ³`. The proof lifts the integrated equation to the jet spaces of all orders
(`integrated_spatialJets_of_zeroth`), obtains smoothness in time of all the curves of jets by
induction on the order of the time derivative, and concludes with
`contDiffOn_joint_of_spatialJets_time`. -/
theorem contDiffOn_periodicEulerVelocity_of_integrated_momentum {S : ℝ}
    (hS : 0 < S) (u : ℝ → smoothPeriodicVelocity)
    (hcont : ∀ m, ContinuousOn (fun t => periodicVelocityJets m (u t)) (Icc 0 S))
    (hEq : ∀ t ∈ Icc (0 : ℝ) S, ∀ x : Vec3,
      (u t : Vec3 → Vec3) x = (u 0 : Vec3 → Vec3) x +
        endpointPrimitive (fun s => periodicProjectedMomentum (u s) (u s) x) t) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Vec3 => (u p.1 : Vec3 → Vec3) p.2) (Icc 0 S ×ˢ univ) := by
  -- `V m` are the jets of the velocity and `W m` those of the nonlinear term, in the closed jet
  -- spaces; `J m` and `U m` are their components of order `m` as bounded functions
  let V m t := periodicVelocityJets m (u t)
  let W m t := periodicProjectedMomentumJets m (V (m + 2) t) (V (m + 2) t)
  let J (m : ℕ) (t : ℝ) := smoothPeriodicVelocityJet m (u t)
  let U (m : ℕ) (t : ℝ) := smoothPeriodicVelocityJet m (periodicProjectedMomentumBilinear (u t) (u t))
  have hWV (m : ℕ) (t : ℝ) :
      W m t = periodicVelocityJets m (periodicProjectedMomentumBilinear (u t) (u t)) :=
    periodicProjectedMomentumJets_smooth m (u t) (u t)
  have hcompV (m : ℕ) (i : Fin (m + 1)) (t : ℝ) :
      periodicVelocityJetComponent m i (V m t) = J i t := rfl
  have hcompW (m : ℕ) (i : Fin (m + 1)) (t : ℝ) :
      periodicVelocityJetComponent m i (W m t) = U i t := by
    rw [hWV]
    rfl
  have hW (m : ℕ) : ContinuousOn (W m) (Icc 0 S) :=
    (((periodicProjectedMomentumJets m).continuous.comp_continuousOn (hcont (m + 2))).clm_apply
      (hcont (m + 2)))
  have hU (m : ℕ) : ContinuousOn (U m) (Icc 0 S) := by
    let i : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    exact ((periodicVelocityJetComponent m i).continuous.comp_continuousOn (hW m)).congr
      (fun t _ => (hcompW m i t).symm)
  let C := continuousMultilinearCurryFin0 ℝ Vec3 Vec3
  have hC (f : Vec3 → Vec3) (x : Vec3) : C (iteratedFDeriv ℝ 0 f x) = f x := by
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, C.apply_symm_apply]
  -- the integrated equation at the order zero, as an identity between bounded functions
  have hEq0 (t : ℝ) (ht : t ∈ Icc 0 S) : J 0 t = J 0 0 + endpointPrimitive (U 0) t := by
    apply BoundedContinuousFunction.ext
    intro x
    apply C.injective
    change C (J 0 t x) = C (J 0 0 x + endpointPrimitive (U 0) t x)
    have hInt := ((hU 0).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
    have hComm : endpointPrimitive (fun s => C (U 0 s x)) t = C (endpointPrimitive (U 0) t x) :=
      (C.toContinuousLinearEquiv.toContinuousLinearMap.comp (evalCLM ℝ x)).intervalIntegral_comp_comm hInt
    have hRhs (s : ℝ) : C (U 0 s x) = periodicProjectedMomentum (u s) (u s) x := by
      change C (smoothPeriodicVelocityJet 0 (periodicProjectedMomentumBilinear (u s) (u s)) x) = _
      rw [smoothPeriodicVelocityJet_apply, hC, periodicProjectedMomentumBilinear_coe]
    rw [map_add, ← hComm, show (fun s : ℝ => C (U 0 s x)) =
      (fun s : ℝ => periodicProjectedMomentum (u s) (u s) x) from funext hRhs]
    simpa only [J, smoothPeriodicVelocityJet_apply, hC] using hEq t ht x
  -- hence the integrated equation at every order, and in every jet space
  have hEqs := integrated_spatialJets_of_zeroth hS.le J U
    (fun t _ => smoothPeriodicVelocityJet_hasFDerivAt (u t))
    (fun t _ => smoothPeriodicVelocityJet_hasFDerivAt (periodicProjectedMomentumBilinear (u t) (u t)))
    hU hEq0
  have hEqV (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 S) :
      V m t = V m 0 + endpointPrimitive (W m) t := by
    apply Subtype.ext
    funext i
    let L := periodicVelocityJetComponent m i
    change L (V m t) = L (V m 0 + endpointPrimitive (W m) t)
    have hInt := ((hW m).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
    have hComm : endpointPrimitive (fun s => L (W m s)) t = L (endpointPrimitive (W m) t) :=
      L.intervalIntegral_comp_comm hInt
    rw [map_add, ← hComm, show (fun s => L (W m s)) = U i from funext (hcompW m i)]
    simpa only [L, hcompV] using hEqs i t ht
  -- bootstrap: the curves of jets are smooth in time, with a loss of two orders at each step
  have hV := contDiffOn_jetTower_of_integrated hS V (fun m => m + 2)
    periodicProjectedMomentumJets hcont hEqV
  have hJ (m : ℕ) : ContDiffOn ℝ ∞ (J m) (Icc 0 S) := by
    let i : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    exact ((periodicVelocityJetComponent m i).contDiff.comp_contDiffOn (hV m)).congr
      (fun t _ => (hcompV m i t).symm)
  -- smooth curves of jets give joint smoothness in `(t, x)`
  have hjoint := contDiffOn_joint_of_spatialJets_time hS J hJ
    (fun t _ => smoothPeriodicVelocityJet_hasFDerivAt (u t)) 0
  refine (C.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hjoint).congr ?_
  intro p _
  change (u p.1 : Vec3 → Vec3) p.2 = C (smoothPeriodicVelocityJet 0 (u p.1) p.2)
  rw [smoothPeriodicVelocityJet_apply, hC]


/-- Joint continuity of the actual spatial jets implies continuity in the
uniform periodic jet norms by restriction to a compact fundamental cell: if `u` is a curve of
smooth periodic velocities whose spatial derivatives of every order are continuous in `(t, x)` on
`[0, S] × ℝ³`, then for every `m` the curve `t ↦ periodicVelocityJets m (u t)` is continuous on
`[0, S]`. It supplies the continuity in time that the bootstrap and the passage to the limit in
the equation need. The proof: by periodicity the sup over `ℝ³` is a sup over the centered cell,
and a continuous function on the compact set `[0, S] × cell` is uniformly continuous. -/
theorem continuousOn_periodicVelocityJets_of_joint_spatialJets {S : ℝ}
    (u : ℝ → smoothPeriodicVelocity)
    (h : ∀ m, ContinuousOn (fun p : ℝ × Vec3 =>
      iteratedFDeriv ℝ m (u p.1 : Vec3 → Vec3) p.2) (Icc 0 S ×ˢ univ))
    (m : ℕ) : ContinuousOn (fun t => periodicVelocityJets m (u t)) (Icc 0 S) := by
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  apply continuousOn_pi.mpr
  intro i
  apply Metric.continuousOn_iff.mpr
  intro t ht ε hε
  let H := fun p : ℝ × Vec3 => iteratedFDeriv ℝ (i : ℕ) (u p.1 : Vec3 → Vec3) p.2
  have hH : UniformContinuousOn H (Icc 0 S ×ˢ centeredCell) :=
    (isCompact_Icc.prod isCompact_centeredCell).uniformContinuousOn_of_continuous
      ((h i).mono (prod_mono_right (subset_univ _)))
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hH (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun s hs hst => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (by linarith : ε / 2 < ε)
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell x
  let y := x - latticeVector n
  have hxy : y + latticeVector n = x := sub_add_cancel _ _
  have hp (r : ℝ) : iteratedFDeriv ℝ (i : ℕ) (u r : Vec3 → Vec3) x =
      iteratedFDeriv ℝ (i : ℕ) (u r : Vec3 → Vec3) y := by
    simpa only [hxy] using spatiallyPeriodic_iteratedFDeriv
      (smoothPeriodicVelocity_periodic (u r)) i n y
  have htime : dist (s, y) (t, y) < δ := by
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hst
  have hd' := hd (s, y) ⟨hs, hn⟩ (t, y) ⟨ht, hn⟩ htime
  change ‖(periodicVelocityJets m (u s) : SpatialJetTuple Vec3 Vec3 m) i x -
    (periodicVelocityJets m (u t) : SpatialJetTuple Vec3 Vec3 m) i x‖ ≤ ε / 2
  rw [periodicVelocityJets_apply, periodicVelocityJets_apply, hp s, hp t]
  have heval : dist (H (s, y)) (H (t, y)) < ε / 2 := hd'
  rw [dist_eq_norm] at heval
  exact heval.le

/-- Closed-prefix joint smoothness from the actual integrated projected momentum,
periodicity, and jointly continuous spatial derivatives of every finite order.

Let `S > 0` and let `u` be a velocity such that for every `t ∈ [0, S]` the field `u t` is smooth
and periodic, and such that every spatial derivative of `u` is continuous in `(t, x)` on
`[0, S] × ℝ³`. If `u t x = u 0 x - ∫₀ᵗ ℙ div(u ⊗ u)(x)` for all `t ∈ [0, S]` and all `x`, then `u`
is smooth in `(t, x)` on `[0, S] × ℝ³`, the time `t = 0` included. This is the step of
Proposition 8.1 of the paper from the integrated equation to joint smoothness;
`periodicProjectedEuler_of_stage_limits` applies it to the limit of the stages. The proof
restates the hypotheses for a curve in `smoothPeriodicVelocity` and applies
`contDiffOn_periodicEulerVelocity_of_integrated_momentum`. -/
theorem contDiffOn_periodicEulerVelocity_of_integrated_projected_momentum {S : ℝ}
    (hS : 0 < S) {u : Velocity}
    (hsmooth : ∀ t ∈ Icc (0 : ℝ) S, ContDiff ℝ ∞ (u t))
    (hperiodic : ∀ t ∈ Icc (0 : ℝ) S, SpatiallyPeriodic (u t))
    (hjets : ∀ m, ContinuousOn (fun p : ℝ × Vec3 =>
      iteratedFDeriv ℝ m (u p.1) p.2) (Icc 0 S ×ˢ univ))
    (hEq : ∀ t ∈ Icc (0 : ℝ) S, ∀ x : Vec3, u t x = u 0 x +
      endpointPrimitive (fun s => periodicProjectedMomentum (u s) (u s) x) t) :
    ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 S ×ˢ univ) := by
  classical
  let v (t : ℝ) : smoothPeriodicVelocity :=
    if ht : t ∈ Icc 0 S then ⟨u t, hsmooth t ht, hperiodic t ht⟩ else 0
  have hV (t : ℝ) (ht : t ∈ Icc 0 S) : (v t : Vec3 → Vec3) = u t := by simp only [v, dite_eq_left ht]
  have hC := continuousOn_periodicVelocityJets_of_joint_spatialJets v (fun m =>
    (hjets m).congr fun p hp => by rw [hV p.1 hp.1])
  have hR (t : ℝ) (ht : t ∈ Icc 0 S) (x : Vec3) :
      (v t : Vec3 → Vec3) x = (v 0 : Vec3 → Vec3) x +
        endpointPrimitive (fun s => periodicProjectedMomentum (v s) (v s) x) t := by
    rw [hV t ht, hV 0 ⟨le_rfl, hS.le⟩]
    refine (hEq t ht x).trans (congrArg (u 0 x + ·) ?_)
    apply endpointPrimitive_congr_ae _ ht
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := S))]
      with s hs
    rw [hV s (Ioc_subset_Icc_self hs)]
  exact (contDiffOn_periodicEulerVelocity_of_integrated_momentum hS v hC hR).congr <|
    fun p hp => (congrFun (hV p.1 hp.1) p.2).symm


end

end TorusEuler
