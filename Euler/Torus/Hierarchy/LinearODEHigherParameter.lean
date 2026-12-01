/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/LinearODEHigherParameter.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Affine.LinearFlowExistence
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

/-!
# Smooth dependence of a forced linear differential equation on a parameter

A linear equation `x' = A x + f`, `x(0) = x₀` on `[0, T]` has a solution that depends on a parameter
as smoothly as its data do. `TorusEuler.exists_contDiff_parameterized_linearODE`: if `A`, `f` and
`x₀` are of class `Cⁿ` in the parameter, `A` and `f` as continuous paths with the uniform norm,
there is a solution `x` of class `Cⁿ` as a path in a Banach space. The proof inverts the Volterra
operator `Id - ∫₀ᵗ A ·`, since inversion of operators is smooth.
`Euler.Torus.Hierarchy.OscillatoryJointRegularity` and
`Euler.Torus.Amplification.LocalizedSeedRegularity` use it.

## Motivation

Does the solution of the transverse equation depend smoothly on the label and the phase? At a
fixed label and phase the transverse equation (5.17) of the paper is a linear ordinary
differential equation in time, and Proposition 5.4 (Section 5.5) asserts that the profiles of the
expansion are jointly smooth. This module proves the general fact behind that assertion: the
solution of `x' = A x + f`, `x(0) = x₀` on a closed time slab `[0, T]` depends on a parameter as
smoothly as the coefficient, the force and the initial value do, as a map into the continuous
paths with the uniform norm. The stages of the construction of Theorem 1.1 are smooth
approximate solutions because the profiles are smooth.

## The idea

The initial value problem is the Volterra equation `x - ∫₀ᵗ A x = x₀ + ∫₀ᵗ f` in the Banach space
of continuous paths `C([0, T]; E)`. The operator `Id - ∫₀ᵗ A ·` on this space depends linearly and
continuously on the path of coefficients `A`. It is a bijection, because a linear equation with
continuous coefficients has exactly one solution on a closed interval for every force, so by the
open mapping theorem it is invertible. Inversion is a smooth map on the invertible operators of
a Banach space. So `x = (Id - ∫₀ᵗ A ·)⁻¹ (x₀ + ∫₀ᵗ f)` is a composition of maps that are as smooth
as the data.

## Main results

* **lemma** `TorusEuler.exists_contDiff_parameterized_linearODE`: for every Banach space `E`,
  every normed space `P` of parameters, every `T ≥ 0` and every degree of smoothness `n`, finite,
  infinite or analytic: if `A : P → C([0, T]; E →L[ℝ] E)`, `f : P → C([0, T]; E)` and
  `x₀ : P → E` are of class `Cⁿ`, there is `x : P → C([0, T]; E)` of class `Cⁿ` with
  `x(p)(0) = x₀(p)` and `x(p)' = A(p) x(p) + f(p)` at every time of `[0, T]`, the derivative
  taken within the interval.

## Relations

Uniqueness and existence for one linear equation are `TorusEuler.linearODE_unique_of_mem`
(`Euler.Torus.Affine.LinearFlow`) and `TorusEuler.linearODE_inhom_exists_Icc`
(`Euler.Torus.Affine.LinearFlowExistence`). The theorem is used in
`Euler.Torus.Hierarchy.OscillatoryJointRegularity`, for the oscillation of each level as a
function of time, label and phase, and in `Euler.Torus.Amplification.LocalizedSeedRegularity`,
for the seed as a function of time and label.
`Euler.Torus.Hierarchy.LinearODEParameterDependence` gives the Lipschitz dependence under weaker
hypotheses.

## What stays open

The conclusion is smoothness in the parameter with values in the uniform norm in time. Joint
smoothness in time and parameter, and the time derivatives, are derived from the equation by the
modules that use the theorem. No bound for the derivatives in the parameter is given here; the
weighted bounds of Lemma 5.3 are proved separately.
-/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private abbrev Slab (T : ℝ) := Icc (0 : ℝ) T
private abbrev SlabPath (T : ℝ) (E : Type*) [TopologicalSpace E] := C(Slab T, E)

private noncomputable def extendSlabPath {T : ℝ} (hT : 0 ≤ T) (x : SlabPath T E) (t : ℝ) : E :=
  x (projIcc 0 T hT t)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem continuous_extendSlabPath {T : ℝ} (hT : 0 ≤ T) (x : SlabPath T E) :
    Continuous (extendSlabPath hT x) :=
  x.continuous.comp continuous_projIcc

private noncomputable def slabPrimitive {T : ℝ} (hT : 0 ≤ T) :
    SlabPath T E →L[ℝ] SlabPath T E := by
  let J : SlabPath T E →ₗ[ℝ] SlabPath T E :=
    { toFun := fun x =>
        ⟨fun t => ∫ u in 0..(t : ℝ), extendSlabPath hT x u,
          (intervalIntegral.continuous_primitive
            (continuous_extendSlabPath hT x).intervalIntegrable 0).comp continuous_subtype_val⟩
      map_add' := fun x y => by
        ext t
        exact intervalIntegral.integral_add
          ((continuous_extendSlabPath hT x).intervalIntegrable 0 t)
          ((continuous_extendSlabPath hT y).intervalIntegrable 0 t)
      map_smul' := fun c x => by
        ext t
        exact intervalIntegral.integral_smul c (extendSlabPath hT x) }
  exact J.mkContinuous T fun x => ((J x).norm_le (mul_nonneg hT (norm_nonneg x))).2 fun t => by
    change ‖∫ u in 0..(t : ℝ), extendSlabPath hT x u‖ ≤ T * ‖x‖
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := (t : ℝ)) (f := extendSlabPath hT x)
      (fun u _ => x.norm_coe_le_norm (projIcc 0 T hT u))
    rw [sub_zero, abs_of_nonneg t.property.1, mul_comm ‖x‖] at h
    exact h.trans (mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg x))

omit [CompleteSpace E] in
private theorem slabPrimitive_apply {T : ℝ} (hT : 0 ≤ T) (x : SlabPath T E) (t : Slab T) :
    slabPrimitive hT x t = ∫ u in 0..(t : ℝ), extendSlabPath hT x u := rfl

private noncomputable def slabAction {T : ℝ} (A : SlabPath T (E →L[ℝ] E)) :
    SlabPath T E →L[ℝ] SlabPath T E := by
  let L : SlabPath T E →ₗ[ℝ] SlabPath T E :=
    { toFun := fun x => ⟨fun t => A t (x t), A.continuous.clm_apply x.continuous⟩
      map_add' := fun x y => by ext t; exact (A t).map_add (x t) (y t)
      map_smul' := fun c x => by ext t; exact (A t).map_smul c (x t) }
  exact L.mkContinuous ‖A‖ fun x =>
    ((L x).norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg x))).2 fun t =>
      ((A t).le_opNorm _).trans (mul_le_mul (A.norm_coe_le_norm t) (x.norm_coe_le_norm t)
        (norm_nonneg _) (norm_nonneg _))

omit [CompleteSpace E] in
private theorem slabAction_apply {T : ℝ} (A : SlabPath T (E →L[ℝ] E)) (x : SlabPath T E) (t : Slab T) :
    slabAction A x t = A t (x t) := rfl

private noncomputable def slabActionLinear {T : ℝ} :
    SlabPath T (E →L[ℝ] E) →L[ℝ] (SlabPath T E →L[ℝ] SlabPath T E) := by
  let L : SlabPath T (E →L[ℝ] E) →ₗ[ℝ] (SlabPath T E →L[ℝ] SlabPath T E) :=
    { toFun := slabAction
      map_add' := fun A B => by
        ext x t
        simp only [add_apply, slabAction_apply, ContinuousMap.add_apply]
      map_smul' := fun c A => by
        ext x t
        simp only [smul_apply, slabAction_apply, ContinuousMap.smul_apply, RingHom.id_apply] }
  have hL (A : SlabPath T (E →L[ℝ] E)) : ‖L A‖ ≤ 1 * ‖A‖ := by
    change ‖slabAction A‖ ≤ 1 * ‖A‖
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
    exact ((slabAction A x).norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg x))).2 fun t => by
      rw [slabAction_apply]
      exact ((A t).le_opNorm _).trans (mul_le_mul (A.norm_coe_le_norm t) (x.norm_coe_le_norm t)
        (norm_nonneg _) (norm_nonneg _))
  exact LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := SlabPath T (E →L[ℝ] E))
    (F := SlabPath T E →L[ℝ] SlabPath T E) (σ := RingHom.id ℝ) L 1 hL

private noncomputable def slabVolterra {T : ℝ} (hT : 0 ≤ T) :
    SlabPath T (E →L[ℝ] E) →L[ℝ] (SlabPath T E →L[ℝ] SlabPath T E) :=
  (ContinuousLinearMap.compL ℝ (SlabPath T E) (SlabPath T E) (SlabPath T E)
    (slabPrimitive hT)).comp slabActionLinear

omit [CompleteSpace E] in
private theorem slabVolterra_apply {T : ℝ} (hT : 0 ≤ T)
    (A : SlabPath T (E →L[ℝ] E)) (x : SlabPath T E) (t : Slab T) :
    slabVolterra hT A x t =
      ∫ u in 0..(t : ℝ), extendSlabPath hT A u (extendSlabPath hT x u) :=
  rfl

private noncomputable def slabVolterraEquation {T : ℝ} (hT : 0 ≤ T)
    (A : SlabPath T (E →L[ℝ] E)) : SlabPath T E →L[ℝ] SlabPath T E :=
  ContinuousLinearMap.id ℝ _ - slabVolterra hT A

omit [CompleteSpace E] in
private theorem continuousOn_slabVolterra_inhom {T : ℝ} (hT : 0 ≤ T)
    (A : SlabPath T (E →L[ℝ] E)) (x : SlabPath T E) :
    Continuous (fun u => extendSlabPath hT A u (extendSlabPath hT x u)) :=
  (continuous_extendSlabPath hT A).clm_apply (continuous_extendSlabPath hT x)

private theorem hasDerivWithinAt_from_slabVolterra {T : ℝ} (hT : 0 ≤ T)
    {A : SlabPath T (E →L[ℝ] E)} {x g : SlabPath T E}
    (heq : slabVolterraEquation hT A x = g) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => extendSlabPath hT x u - extendSlabPath hT g u)
      (extendSlabPath hT A t (extendSlabPath hT x t)) (Icc 0 T) t := by
  let f (u : ℝ) := extendSlabPath hT A u (extendSlabPath hT x u)
  have hc : Continuous f := continuousOn_slabVolterra_inhom hT A x
  let _ : Fact (t ∈ Icc (0 : ℝ) T) := ⟨ht⟩
  refine (intervalIntegral.integral_hasDerivWithinAt_right (hc.intervalIntegrable 0 t)
    (hc.aestronglyMeasurable.stronglyMeasurableAtFilter) hc.continuousWithinAt).congr_of_mem ?_ ht
  intro u hu
  let v : Slab T := ⟨u, hu⟩
  have hv := congrArg (fun w : SlabPath T E => w v) heq
  change x v - slabVolterra hT A x v = g v at hv
  rw [slabVolterra_apply] at hv
  rw [extendSlabPath, extendSlabPath, projIcc_of_mem hT hu]
  change x v - g v = ∫ r in 0..u, f r
  rw [← hv]
  abel

private theorem slabVolterraEquation_bijective {T : ℝ} (hT : 0 ≤ T)
    (A : SlabPath T (E →L[ℝ] E)) :
    Function.Bijective (slabVolterraEquation hT A) := by
  constructor
  · intro x y heq
    let z := x - y
    have hz : slabVolterraEquation hT A z = 0 := by
      change slabVolterraEquation hT A (x - y) = 0
      rw [map_sub, heq, sub_self]
    have hz' (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt (extendSlabPath hT z)
        (extendSlabPath hT A t (extendSlabPath hT z t)) (Icc 0 T) t := by
      change HasDerivWithinAt (fun u => z (projIcc 0 T hT u))
        (extendSlabPath hT A t (extendSlabPath hT z t)) (Icc 0 T) t
      simpa only [extendSlabPath, ContinuousMap.zero_apply, sub_zero] using
        hasDerivWithinAt_from_slabVolterra hT hz t ht
    have h₀ : extendSlabPath hT z 0 = 0 := by
      have hz0 := congrArg (fun w : SlabPath T E => w (projIcc 0 T hT 0)) hz
      change extendSlabPath hT z 0 - slabVolterra hT A z (projIcc 0 T hT 0) = 0 at hz0
      rw [projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩),
        slabVolterra_apply, intervalIntegral.integral_same, sub_zero] at hz0
      exact hz0
    have he := linearODE_unique_of_mem (y := fun _ => (0 : E)) ordConnected_Icc ⟨le_rfl, hT⟩
      (continuous_extendSlabPath hT A).continuousOn hz'
      (fun t _ => by simpa only [map_zero] using hasDerivWithinAt_const t (Icc 0 T) (0 : E)) h₀
    ext t
    have hh := he t.property
    rw [extendSlabPath, projIcc_of_mem hT t.property] at hh
    exact sub_eq_zero.mp hh
  · intro g
    let B := extendSlabPath hT A
    let f (t : ℝ) := B t (extendSlabPath hT g t)
    obtain ⟨w, hinit, hw⟩ := linearODE_inhom_exists_Icc ⟨le_rfl, hT⟩
      (continuous_extendSlabPath hT A).continuousOn
      (continuousOn_slabVolterra_inhom hT A g).continuousOn (0 : E)
    let x : SlabPath T E :=
      ⟨fun t => w t + g t,
        ((HasDerivWithinAt.continuousOn hw).domRestrict).add g.continuous⟩
    refine ⟨x, ?_⟩
    ext t
    change w t + g t - slabVolterra hT A x t = g t
    rw [slabVolterra_apply]
    have hEq (u : ℝ) (hu : u ∈ Icc 0 T) : HasDerivWithinAt w
        (B u (extendSlabPath hT x u)) (Icc 0 T) u := by
      have h := hw u hu
      have hval : extendSlabPath hT x u = w u + extendSlabPath hT g u := by
        simp only [extendSlabPath, projIcc_of_mem hT hu, x]
        rfl
      rw [hval, map_add]
      exact h
    have hint :
        ∫ u in 0..(t : ℝ), B u (extendSlabPath hT x u) = w t - w 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
        ((HasDerivWithinAt.continuousOn hw).mono (Icc_subset_Icc_right t.property.2))
        (fun u hu => (hEq u ⟨hu.1.le, hu.2.le.trans t.property.2⟩).hasDerivAt
          (Icc_mem_nhds hu.1 (hu.2.trans_le t.property.2)))
        ((continuousOn_slabVolterra_inhom hT A x).intervalIntegrable _ _)
    change w t + g t - (∫ u in 0..(t : ℝ), B u (extendSlabPath hT x u)) = g t
    rw [hint, hinit, sub_zero]
    abel

private noncomputable def slabConst (T : ℝ) : E →L[ℝ] SlabPath T E := by
  let L : E →ₗ[ℝ] SlabPath T E :=
    { toFun := ContinuousMap.const _
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.mkContinuous 1 fun x => ((L x).norm_le (by positivity)).2 fun _ => by
    change ‖x‖ ≤ 1 * ‖x‖
    rw [one_mul]

/-- The forced solve is smooth as a map into the Banach space of continuous
paths, provided the coefficients and forcing are smooth maps into the
corresponding uniform path norms. The ODE holds within the closed slab.

Statement: let `E` be a Banach space, `P` a normed space, `T ≥ 0` and `n` a degree of
smoothness. Let `A : P → C([0, T]; E →L[ℝ] E)`, `f : P → C([0, T]; E)` and `x₀ : P → E` be of
class `Cⁿ`. Then there is `x : P → C([0, T]; E)` of class `Cⁿ` such that, for every parameter `p`,
`x(p)(0) = x₀(p)` and, at every `t ∈ [0, T]`, the path `x(p)` has within `[0, T]` the derivative
`A(p)(t) x(p)(t) + f(p)(t)`.

This gives the smoothness in label and phase of the solutions of the transverse equation (5.17)
and of the seed equation (3.2), which Proposition 5.4 asserts. The proof writes the problem as
the equation `(Id - ∫₀ᵗ A(p) ·) x = x₀(p) + ∫₀ᵗ f(p)` between continuous paths. The operator on the
left is bijective, hence invertible, depends smoothly on `p`, and inversion of operators is
smooth. -/
theorem exists_contDiff_parameterized_linearODE
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {T : ℝ} {n : ℕ∞ω} (hT : 0 ≤ T)
    {A : P → C(Icc (0 : ℝ) T, E →L[ℝ] E)} {f : P → C(Icc (0 : ℝ) T, E)} {x₀ : P → E}
    (hA : ContDiff ℝ n A) (hf : ContDiff ℝ n f) (hx₀ : ContDiff ℝ n x₀) :
    ∃ x : P → C(Icc (0 : ℝ) T, E), ContDiff ℝ n x ∧
      (∀ p, x p ⟨0, le_rfl, hT⟩ = x₀ p) ∧
      ∀ p t (ht : t ∈ Icc 0 T),
        HasDerivWithinAt (fun u => x p (projIcc 0 T hT u))
          (A p ⟨t, ht⟩ (x p ⟨t, ht⟩) + f p ⟨t, ht⟩) (Icc 0 T) t := by
  -- the Volterra equation `L(p) x = g(p)` between continuous paths, and its solution
  let L (p : P) := slabVolterraEquation hT (A p)
  let g (p : P) := slabConst T (x₀ p) + slabPrimitive hT (f p)
  let x (p : P) := Ring.inverse (L p) (g p)
  have hL (p : P) : IsUnit (L p) :=
    ContinuousLinearMap.isUnit_iff_bijective.mpr (slabVolterraEquation_bijective hT (A p))
  have heq (p : P) : L p (x p) = g p :=
    congrArg (fun K : SlabPath T E →L[ℝ] SlabPath T E => K (g p))
      (Ring.mul_inverse_cancel (L p) (hL p))
  let V : C(Icc (0 : ℝ) T, E →L[ℝ] E) →L[ℝ]
      (C(Icc (0 : ℝ) T, E) →L[ℝ] C(Icc (0 : ℝ) T, E)) := slabVolterra hT
  have hVc : ContDiff ℝ n V :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := SlabPath T (E →L[ℝ] E))
      (F := SlabPath T E →L[ℝ] SlabPath T E) (n := n) V
  have hVdiff : ContDiff ℝ n (fun p => slabVolterra (E := E) hT (A p)) :=
    hVc.comp hA
  have hLdiff : ContDiff ℝ n L := contDiff_const.sub hVdiff
  -- inversion is smooth on the invertible operators, so `p ↦ L(p)⁻¹` is as smooth as `A`
  have hLinvDiff : ContDiff ℝ n (fun p => Ring.inverse (L p)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    have hinv : ContDiffAt ℝ n Ring.inverse (L p) := by
      obtain ⟨u, hu⟩ := hL p
      rw [← hu]
      exact contDiffAt_ringInverse (R := SlabPath T E →L[ℝ] SlabPath T E) (n := n) ℝ u
    exact hinv.comp p hLdiff.contDiffAt
  have hgdiff : ContDiff ℝ n g :=
    ((slabConst (E := E) T).contDiff.comp hx₀).add ((slabPrimitive (E := E) hT).contDiff.comp hf)
  refine ⟨x, hLinvDiff.clm_apply hgdiff, ?_, ?_⟩
  -- the initial value: evaluate the Volterra equation at `t = 0`
  · intro p
    let t₀ : Slab T := ⟨0, le_rfl, hT⟩
    have h := congrArg (fun y : SlabPath T E => y t₀) (heq p)
    change x p t₀ - slabVolterra hT (A p) (x p) t₀ = x₀ p + slabPrimitive hT (f p) t₀ at h
    rw [slabVolterra_apply, slabPrimitive_apply] at h
    simpa only [t₀, intervalIntegral.integral_same, sub_zero, add_zero] using h
  -- the differential equation: differentiate the Volterra equation in time
  · intro p t ht
    have hg (u : ℝ) (hu : u ∈ Icc 0 T) :
        extendSlabPath hT (g p) u = x₀ p + ∫ d in 0..u, extendSlabPath hT (f p) d := by
      rw [extendSlabPath, projIcc_of_mem hT hu]
      change x₀ p + slabPrimitive hT (f p) ⟨u, hu⟩ = _
      rw [slabPrimitive_apply]
    have hdg : HasDerivWithinAt (extendSlabPath hT (g p))
        (extendSlabPath hT (f p) t) (Icc 0 T) t := by
      have hprim := ((continuous_extendSlabPath hT (f p)).integral_hasStrictDerivAt 0 t).hasDerivAt
      exact (hprim.hasDerivWithinAt.const_add (x₀ p)).congr_of_mem hg ht
    have hd := hasDerivWithinAt_from_slabVolterra hT (heq p) t ht
    have hder : HasDerivWithinAt (extendSlabPath hT (x p))
        (extendSlabPath hT (A p) t (extendSlabPath hT (x p) t) + extendSlabPath hT (f p) t)
        (Icc 0 T) t :=
      (hd.add hdg).congr_of_mem (fun u _ =>
        (sub_add_cancel (extendSlabPath hT (x p) u) (extendSlabPath hT (g p) u)).symm) ht
    change HasDerivWithinAt (fun u => x p (projIcc 0 T hT u))
      (A p (projIcc 0 T hT t) (x p (projIcc 0 T hT t)) + f p (projIcc 0 T hT t))
      (Icc 0 T) t at hder
    rw [projIcc_of_mem hT ht] at hder
    exact hder

end TorusEuler
