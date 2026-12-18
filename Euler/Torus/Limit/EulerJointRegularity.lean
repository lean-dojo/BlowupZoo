/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EulerJointRegularity.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.JointDerivative
public import Euler.Torus.Endpoint.TimeRegularity
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Joint smoothness in time and space from curves of spatial jets

We regard the derivative of order `m` in `x` of a field at time `t` as a point `J m t` of the space
of bounded continuous functions with the sup norm. `TorusEuler.contDiffOn_joint_of_spatialJets_time`
shows: if every curve `J m` is smooth on `[0, S]` in this norm and `J (m + 1) t` is the derivative
in `x` of `J m t`, then every `(t, x) ↦ J m t x` is smooth on `[0, S] × E`.
`Euler.Torus.Limit.PeriodicEulerMomentumJets` applies it to the jets of a periodic velocity.

## Motivation

The limit velocity has continuous spatial derivatives of all orders and satisfies its equation
in the form integrated in time. Why is it smooth in time and space together, up to the initial
time? This is the last step of the proof of Proposition 8.1 of the paper (Section 8.1): the right
side of the equation is continuous in time in every spatial norm, so differentiating the equation
gives joint smoothness. This module proves the parts of that step that do not depend on the Euler
equations, on the slabs `[0, S] × E` with `S` before the final time.

## The idea

For each order `m` regard the spatial derivative of order `m` at time `t` as a point `J m t` of
the normed space of bounded continuous functions with the sup norm. Suppose that each curve
`t ↦ J m t` is smooth in this norm and that `J (m + 1) t` is the derivative in `x` of `J m t`. The
time derivatives of the curves then form a tower of the same kind: a difference quotient in time
converges in the sup norm, and a uniform limit of derivatives is the derivative of the limit. So
`(t, x) ↦ J m t x` has the partial derivatives `∂ₜJ m` and `J (m + 1)`, which are again members
of such towers. An induction on the order of differentiability gives joint smoothness.

Two more facts finish the step. An equation `J 0 t = J 0 0 + ∫₀ᵗ U 0` between the orders zero
of two towers implies the same equation at every order, because the derivative in `x` commutes
with the integral in time. And a function that is smooth on `[0, S] × E` for every `S < T` is
smooth on `[0, T) × E`.

## Main results

* **definition** `TorusEuler.BoundedSpatialJet`: the bounded continuous functions on `E` with
  values in the `m`-linear maps to `F`, with the sup norm; and `TorusEuler.SpatialJetTuple`: the
  tuples of such functions of the orders `0, …, m`.
* **lemma** `TorusEuler.contDiffOn_joint_of_spatialJets_time`: let `S > 0`, and let `J m` be
  curves on `[0, S]` of bounded jets of order `m`, for all `m`. If every `J m` is smooth on
  `[0, S]` in the sup norm, and `J (m + 1) t` is the derivative in `x` of `J m t` at every point,
  for all `t ∈ [0, S]`, then every `(t, x) ↦ J m t x` is smooth on `[0, S] × E`.
* **lemma** `TorusEuler.integrated_spatialJets_of_zeroth`: let `J` and `U` be two such towers on
  `[0, S]`, `S ≥ 0`, with every `U m` continuous in the sup norm and `F` a Banach space. If
  `J 0 t = J 0 0 + ∫₀ᵗ U 0` on `[0, S]`, then `J m t = J m 0 + ∫₀ᵗ U m` on `[0, S]` for every `m`.
* **lemma** `TorusEuler.contDiffOn_halfOpen_of_closedPrefixes`: if `u` is smooth on
  `[0, S] × E` for every `0 < S < T`, then `u` is smooth on `[0, T) × E`.

## Relations

The module uses the derivative of an evaluation from its partial derivatives,
`TorusEuler.hasFDerivWithinAt_eval_of_time_and_space` (`Euler.Torus.Endpoint.JointDerivative`),
and the time primitive `TorusEuler.endpointPrimitive` (`Euler.Torus.Endpoint.Primitive`).
`TorusEuler.contDiffOn_periodicEulerVelocity_of_integrated_momentum`
(`Euler.Torus.Limit.PeriodicEulerMomentumJets`) applies the first two lemmas to the jets of the
velocity and of the projected momentum. `TorusEuler.exists_inductive_periodicEulerProjectedLimit`
(`Euler.Torus.Limit.PeriodicEulerLimit`) uses the third to pass from the slabs `[0, S]` to
`[0, T)`. The tuples of jets are also used in `Euler.Torus.Terminal.ScheduledNormContinuity`.

## What stays open

Smoothness in time of the curves of jets is a hypothesis of the first lemma.
`Euler.Torus.Limit.PeriodicEulerMomentumJets` proves it for a periodic velocity that satisfies the
integrated projected equation, by a bootstrap in the order of the time derivative. The lemmas say
nothing at the final time `T`.
-/

@[expose] public section

open Asymptotics BoundedContinuousFunction ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff Topology

namespace TorusEuler

noncomputable section

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The order-(m) spatial jet with the uniform norm on the Euclidean lift.

It is the space of bounded continuous functions on `E` with values in the continuous `m`-linear
maps from `E` to `F`, with the sup norm. An element stands for the derivative of order `m` in `x`
of a field at one time. The limit argument measures the regularity in time of a velocity by the
regularity of the curves of its jets in these normed spaces. -/
abbrev BoundedSpatialJet (m : ℕ) :=
  E →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F

/-- All spatial jets through a fixed finite order: the tuples of bounded jets of the orders
`0, …, m`, with the norm of the product. A velocity with bounded derivatives up to the order `m`
gives one such tuple at each time. -/
abbrev SpatialJetTuple (m : ℕ) := ∀ i : Fin (m + 1), BoundedSpatialJet E F i

variable {E F}

/-- The bounded jets of order `m` are a normed group for the sup norm. -/
local instance (m : ℕ) : NormedAddCommGroup (BoundedSpatialJet E F m) :=
  inferInstanceAs (NormedAddCommGroup (E →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F))
/-- The bounded jets of order `m` are a real normed space for the sup norm. -/
local instance (m : ℕ) : NormedSpace ℝ (BoundedSpatialJet E F m) :=
  inferInstanceAs (NormedSpace ℝ (E →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F))
/-- The tuples of bounded jets through the order `m` are a normed group for the product norm. -/
local instance (m : ℕ) : NormedAddCommGroup (SpatialJetTuple E F m) :=
  inferInstanceAs (NormedAddCommGroup (∀ i : Fin (m + 1), BoundedSpatialJet E F i))
/-- The tuples of bounded jets through the order `m` are a real normed space. -/
local instance (m : ℕ) : NormedSpace ℝ (SpatialJetTuple E F m) :=
  inferInstanceAs (NormedSpace ℝ (∀ i : Fin (m + 1), BoundedSpatialJet E F i))

private theorem spatialJet_derivative_time_commutes {S : ℝ} (hS : 0 < S)
    (J : ∀ m, ℝ → BoundedSpatialJet E F m)
    (hJ : ∀ m, ContDiffOn ℝ ∞ (J m) (Icc 0 S))
    (hx : ∀ t ∈ Icc (0 : ℝ) S, ∀ m x,
      HasFDerivAt (fun y => J m t y) ((J (m + 1) t x).curryLeft) x)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S) (m : ℕ) (x : E) :
    HasFDerivAt (fun y => derivWithin (J m) (Icc 0 S) t y)
      ((derivWithin (J (m + 1)) (Icc 0 S) t x).curryLeft) x := by
  classical
  let I := Icc (0 : ℝ) S
  let l := 𝓝[I \ ({t} : Set ℝ)] t
  let q (k : ℕ) (s : ℝ) := if s ∈ I then slope (J k) t s else 0
  let d (k : ℕ) := derivWithin (J k) I t
  let : NeBot l := accPt_principal_iff_nhdsWithin.mp ((uniqueDiffOn_Icc hS t ht).accPt)
  have htend (k : ℕ) : Tendsto (q k) l (𝓝 (d k)) := by
    have hk := ((hJ k).differentiableOn (by simp) t ht).hasDerivWithinAt
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hk
    have hself : ∀ᶠ s in l, s ∈ I \ ({t} : Set ℝ) := self_mem_nhdsWithin
    have hmem : ∀ᶠ s in l, s ∈ I := hself.mono fun _ hs => hs.1
    refine hslope.congr' ?_
    exact hmem.mono fun s hs => by simp only [q, hs, ite_true]
  have hu (k : ℕ) : TendstoUniformly (fun s y => q k s y) (fun y => d k y) l :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (htend k)
  let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
  have hD := curry.isometry.uniformContinuous.comp_tendstoUniformly (hu (m + 1))
  refine hasFDerivAt_of_tendstoUniformly hD (fun s y => ?_) (fun y => (hu m).tendsto_at y) x
  by_cases hs : s ∈ I
  · have hsp := ((hx s hs m y).sub (hx t ht m y)).const_smul ((s - t)⁻¹ : ℝ)
    simp only [q, hs, ite_true, slope, vsub_eq_sub, FunLike.coe_smul,
      FunLike.coe_sub, Function.comp_apply]
    exact hsp
  · simp only [q, hs, ite_false, Function.comp_apply]
    change HasFDerivAt (fun _ => 0) (curry 0) y
    rw [show curry 0 = 0 from curry.toLinearEquiv.map_zero]
    exact hasFDerivAt_const _ _

/-- A tower of bounded spatial jets that is smooth in the uniform time norm
evaluates to a jointly smooth field on a closed slab.

Let `S > 0` and let `J m`, for every `m`, be a curve of bounded jets of order `m`. The
hypotheses: every `J m` is smooth on `[0, S]` as a curve in the sup norm, and for every
`t ∈ [0, S]` and every `m` the jet `J (m + 1) t` is the derivative in `x` of `J m t` at every
point. The conclusion: for every `m` the function `(t, x) ↦ J m t x` is smooth on `[0, S] × E`.
`contDiffOn_periodicEulerVelocity_of_integrated_momentum` applies it to the jets of the limit
velocity. The proof is an induction on the order `n` of joint differentiability, for all towers
at once: the time derivatives of a tower form a tower, and the derivative of `(t, x) ↦ J m t x`
is made of `∂ₜJ m` and `J (m + 1)`, to which the induction hypothesis applies. -/
theorem contDiffOn_joint_of_spatialJets_time {S : ℝ} (hS : 0 < S)
    (J : ∀ m, ℝ → BoundedSpatialJet E F m)
    (hJ : ∀ m, ContDiffOn ℝ ∞ (J m) (Icc 0 S))
    (hspace : ∀ t ∈ Icc (0 : ℝ) S, ∀ m x,
      HasFDerivAt (fun y => J m t y) ((J (m + 1) t x).curryLeft) x) :
    ∀ m, ContDiffOn ℝ ∞ (fun p : ℝ × E => J m p.1 p.2) (Icc 0 S ×ˢ univ) := by
  let I := Icc (0 : ℝ) S
  -- joint regularity of every finite order `n`, for all towers at once, by induction on `n`
  have h (n : ℕ) : ∀ (J : ∀ m, ℝ → BoundedSpatialJet E F m),
      (∀ m, ContDiffOn ℝ ∞ (J m) I) →
      (∀ t ∈ I, ∀ m x, HasFDerivAt (fun y => J m t y) ((J (m + 1) t x).curryLeft) x) →
      ∀ m, ContDiffOn ℝ n (fun p : ℝ × E => J m p.1 p.2) (I ×ˢ univ) := by
    induction n with
    | zero =>
      -- order zero: the evaluation of a continuous curve of bounded functions is continuous
      intro J hT _ m
      apply contDiffOn_zero.mpr
      have hPair := (((hT m).continuousOn.comp continuous_fst.continuousOn mapsTo_fst_prod)).prodMk
        (continuous_snd.continuousOn (s := I ×ˢ (univ : Set E)))
      exact continuous_eval.comp_continuousOn hPair
    | succ n ih =>
      intro J hT hx m
      -- the time derivatives of the tower form a tower with the same two properties
      let dJ (k : ℕ) := derivWithin (J k) I
      have hdT (k : ℕ) : ContDiffOn ℝ ∞ (dJ k) I :=
        (hT k).derivWithin (uniqueDiffOn_Icc hS) (by simp)
      have hdx (t : ℝ) (ht : t ∈ I) (k : ℕ) (x : E) :
          HasFDerivAt (fun y => dJ k t y) ((dJ (k + 1) t x).curryLeft) x :=
        spatialJet_derivative_time_commutes hS J hT hx t ht k x
      -- the candidate `D` for the joint derivative: the time part from `dJ m`, the space part
      -- from `J (m + 1)`; both are of class `C^n` by the induction hypothesis
      let G := ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F
      let A : G →L[ℝ] (ℝ × E) →L[ℝ] G :=
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × E) G) (fst ℝ ℝ E)
      let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
      let B : (E →L[ℝ] G) →L[ℝ] (ℝ × E) →L[ℝ] G :=
        (compL ℝ (ℝ × E) E G).flip (snd ℝ ℝ E)
      let D (p : ℝ × E) := A (dJ m p.1 p.2) + B (C (J (m + 1) p.1 p.2))
      have hAc : ContDiff ℝ n A :=
        ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n) (E := G) (F := (ℝ × E) →L[ℝ] G) A
      let BC := B.comp C.toContinuousLinearEquiv.toContinuousLinearMap
      have hBc : ContDiff ℝ n BC := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
        (E := ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) F)
        (F := (ℝ × E) →L[ℝ] G) BC
      have hA := hAc.comp_contDiffOn (ih dJ hdT hdx m)
      have hB := hBc.comp_contDiffOn (ih J hT hx (m + 1))
      have hD : ContDiffOn ℝ n D (I ×ˢ univ) := hA.add hB
      -- `D` is the derivative of `(t, x) ↦ J m t x` within the slab
      have hderiv (p : ℝ × E) (hp : p ∈ I ×ˢ univ) :
          HasFDerivWithinAt (fun z : ℝ × E => J m z.1 z.2) (D p) (I ×ˢ univ) p := by
        refine (hasFDerivWithinAt_eval_of_time_and_space
          (((hT m).differentiableOn (by simp) p.1 hp.1).hasDerivWithinAt) (hx p.1 hp.1 m p.2)).congr_fderiv ?_
        apply ContinuousLinearMap.ext
        intro z
        rfl
      have hI := (uniqueDiffOn_Icc hS).prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := E))
      rw [Nat.cast_succ]
      apply (contDiffOn_succ_iff_fderivWithin hI).mpr
      exact ⟨fun p hp => (hderiv p hp).differentiableWithinAt, by simp,
        hD.congr fun p hp => (hderiv p hp).fderivWithin (hI p hp)⟩
  exact fun m => contDiffOn_infty.mpr fun n => h n J hJ hspace m

private theorem hasFDerivAt_eval_timePrimitive [CompleteSpace F] {S t : ℝ}
    {U : ℝ → E →ᵇ F} {D : ℝ → E →ᵇ (E →L[ℝ] F)}
    (ht : t ∈ Icc (0 : ℝ) S)
    (hU : ContinuousOn U (Icc 0 S)) (hD : ContinuousOn D (Icc 0 S))
    (hx : ∀ s ∈ Icc (0 : ℝ) S, ∀ x, HasFDerivAt (fun y => U s y) (D s x) x) (x : E) :
    HasFDerivAt (fun y => endpointPrimitive U t y) (endpointPrimitive D t x) x := by
  let : NormedAddCommGroup (E →L[ℝ] F) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
  let : NormedAddCommGroup (E →ᵇ (E →L[ℝ] F)) := BoundedContinuousFunction.instNormedAddCommGroup
  have hSub : Icc (0 : ℝ) t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have huInt := (hU.mono hSub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hdInt : IntervalIntegrable D volume 0 t :=
    (hD.mono hSub).intervalIntegrable_of_Icc ht.1
  have hu (y : E) : IntervalIntegrable (fun s => U s y) volume 0 t :=
    (((evalCLM ℝ y).continuous.comp_continuousOn hU).mono hSub).intervalIntegrable_of_Icc ht.1
  have hd : IntervalIntegrable (fun s => D s x) volume 0 t :=
    (((evalCLM ℝ x).continuous.comp_continuousOn hD).mono hSub).intervalIntegrable_of_Icc ht.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  have htime : ∀ᵐ s ∂(volume.restrict (uIoc (0 : ℝ) t)), s ∈ Icc 0 S := by
    rw [uIoc_of_le ht.1]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => hSub (Ioc_subset_Icc_self hs)
  have hdiffer :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le'' (μ := volume)
      (F := fun y s => U s y) (F' := fun y s => D s y) (bound := fun _ => M)
      (s := univ) (x₀ := x) univ_mem
      (Eventually.of_forall fun y => (hu y).def'.aestronglyMeasurable)
      (hu x) hd.def'.aestronglyMeasurable
      (htime.mono fun s hs y _ => ((D s).norm_coe_le_norm y).trans (hM s hs))
      (intervalIntegrable_const) (htime.mono fun s hs y _ => hx s hs y)
  have hEq (y : E) : (∫ s in (0 : ℝ)..t, U s y) = endpointPrimitive U t y :=
    (evalCLM ℝ y).intervalIntegral_comp_comm huInt
  have hEqD : (∫ s in (0 : ℝ)..t, D s x) = endpointPrimitive D t x :=
    (evalCLM ℝ x).intervalIntegral_comp_comm hdInt
  rw [show (fun y => ∫ s in (0 : ℝ)..t, U s y) = (fun y => endpointPrimitive U t y) from funext hEq,
    hEqD] at hdiffer
  exact hdiffer

private theorem spatialJets_timePrimitive_hasFDerivAt [CompleteSpace F] {S t : ℝ}
    (U : ∀ m, ℝ → BoundedSpatialJet E F m) (hcont : ∀ m, ContinuousOn (U m) (Icc 0 S))
    (hx : ∀ s ∈ Icc (0 : ℝ) S, ∀ m x,
      HasFDerivAt (fun y => U m s y) ((U (m + 1) s x).curryLeft) x)
    (ht : t ∈ Icc (0 : ℝ) S) (m : ℕ) (x : E) :
    HasFDerivAt (fun y => endpointPrimitive (U m) t y)
      ((endpointPrimitive (U (m + 1)) t x).curryLeft) x := by
  let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
  let G := ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F
  let : NormedAddCommGroup (E →L[ℝ] G) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
  let : NormedAddCommGroup (E →ᵇ (E →L[ℝ] G)) := BoundedContinuousFunction.instNormedAddCommGroup
  let CL : BoundedSpatialJet E F (m + 1) →L[ℝ] (E →ᵇ (E →L[ℝ] G)) :=
    ContinuousLinearMap.compLeftContinuousBounded E C.toContinuousLinearEquiv.toContinuousLinearMap
  have hD : ContinuousOn (fun s => CL (U (m + 1) s)) (Icc 0 S) :=
    CL.continuous.comp_continuousOn (hcont (m + 1))
  have hd := hasFDerivAt_eval_timePrimitive ht (hcont m) hD
    (show ∀ s ∈ Icc (0 : ℝ) S, ∀ y, HasFDerivAt (fun z => U m s z) (CL (U (m + 1) s) y) y
      from fun s hs y => hx s hs m y) x
  have hu := ((hcont (m + 1)).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have heq : endpointPrimitive (fun s => CL (U (m + 1) s)) t =
      CL (endpointPrimitive (U (m + 1)) t) :=
    CL.intervalIntegral_comp_comm hu
  rw [heq] at hd
  exact hd

/-- The integrated equation at order zero yields its spatially differentiated
equations because taking the time primitive preserves the jet relation.

Let `S ≥ 0`, let `F` be a Banach space, and let `J` and `U` be two towers of bounded jets on
`[0, S]`: at every time of `[0, S]` and for every `m`, the jet of order `m + 1` is the derivative
in `x` of the jet of order `m`. Let every `U m` be continuous on `[0, S]` in the sup norm. If
`J 0 t = J 0 0 + ∫₀ᵗ U 0` for all `t ∈ [0, S]`, then `J m t = J m 0 + ∫₀ᵗ U m` for all `m` and all
`t ∈ [0, S]`. `contDiffOn_periodicEulerVelocity_of_integrated_momentum` uses it to pass from the
integrated equation for the velocity to the integrated equations for all its jets. The proof is an
induction on `m`: differentiate the equation of order `m` in `x`, and differentiate under the
integral in time. -/
theorem integrated_spatialJets_of_zeroth [CompleteSpace F] {S : ℝ} (hS : 0 ≤ S)
    (J U : ∀ m, ℝ → BoundedSpatialJet E F m)
    (hJ : ∀ t ∈ Icc (0 : ℝ) S, ∀ m x,
      HasFDerivAt (fun y => J m t y) ((J (m + 1) t x).curryLeft) x)
    (hU : ∀ t ∈ Icc (0 : ℝ) S, ∀ m x,
      HasFDerivAt (fun y => U m t y) ((U (m + 1) t x).curryLeft) x)
    (hcont : ∀ m, ContinuousOn (U m) (Icc 0 S))
    (hEq : ∀ t ∈ Icc (0 : ℝ) S, J 0 t = J 0 0 + endpointPrimitive (U 0) t) :
    ∀ m t, t ∈ Icc (0 : ℝ) S → J m t = J m 0 + endpointPrimitive (U m) t := by
  intro m
  induction m with
  | zero => exact hEq
  | succ m hm =>
    intro t ht
    have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS⟩
    apply BoundedContinuousFunction.ext
    intro x
    have h := hJ t ht m x
    have hEqF : (fun y => J m t y) = fun y => J m 0 y + endpointPrimitive (U m) t y := by
      funext y
      rw [hm t ht]
      rfl
    rw [hEqF] at h
    have hg := (hJ 0 h0 m x).add (spatialJets_timePrimitive_hasFDerivAt U hcont hU ht m x)
    let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
    apply C.injective
    change (J (m + 1) t x).curryLeft =
        C (J (m + 1) 0 x + endpointPrimitive (U (m + 1)) t x)
    rw [map_add]
    exact h.fderiv.symm.trans hg.fderiv

/-- Joint regularity on every positive closed prefix gives regularity on the
preterminal half-open slab, retaining its initial boundary.

If `u` is smooth on `[0, S] × E` for every `S` with `0 < S < T`, then `u` is smooth on
`[0, T) × E`, the time `t = 0` included. This is how
`exists_inductive_periodicEulerProjectedLimit` obtains the smoothness that the definition of an
Euler solution on `[0, T)` asks for. The proof: near a point with time `t < T` the set
`[0, T) × E` coincides with `[0, S] × E` for any `S` between `t` and `T`. -/
theorem contDiffOn_halfOpen_of_closedPrefixes {T : ℝ} {u : ℝ → E → F}
    (h : ∀ S : ℝ, 0 < S → S < T →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 S ×ˢ (univ : Set E))) :
    ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ (univ : Set E)) := by
  intro z hz
  obtain ⟨S, hzS, hST⟩ := exists_between hz.1.2
  have hlt : (fun w : ℝ × E => w.1) ⁻¹' Iio S ∈ 𝓝 z :=
    continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds hzS)
  have hnbh : Icc 0 S ×ˢ (univ : Set E) ∈ 𝓝[Ico 0 T ×ˢ (univ : Set E)] z := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hlt] with w hw hws
    exact ⟨⟨hw.1.1, (show w.1 < S from hws).le⟩, hw.2⟩
  exact (h S (hz.1.1.trans_lt hzS) hST z ⟨⟨hz.1.1, hzS.le⟩, hz.2⟩)
    |>.mono_of_mem_nhdsWithin hnbh

end

end TorusEuler
