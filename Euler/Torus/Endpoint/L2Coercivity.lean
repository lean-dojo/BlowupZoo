/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointL2Coercivity.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.Coercivity
public import Euler.Torus.Endpoint.Density
public import Euler.Torus.Endpoint.Kinetic
public import Euler.Torus.Endpoint.L2Multiplier
public import Euler.Torus.Endpoint.Primitive

/-!
# Coercivity of the label energy for all square integrable velocities of mean zero

The lower bound for the label energy of operator fields `F`, `M` holds for every velocity `v` in
`L²(0, T)` with time integral zero. `TorusEuler.endpointL2Energy_coercive` gives
`‖v‖² / (2 D² (1 + L)²) ≤ Q(v)` for the form `Q` of `TorusEuler.endpointL2Energy`, where `D ≥ 1`
bounds a left inverse of `F`, `L` bounds `M`, `0 < T ≤ 1`, `F' = M F` and
`⟨-(M' + M²) x, x⟩ ≤ ‖x‖²`. The proof extends `TorusEuler.endpointLabelEnergy_coercive_velocity`,
the case of a continuous `v`, by density, and `Euler.Torus.Endpoint.MixedConcreteOperator` uses the
result.

## Motivation

Lemma 4.1 of the paper and hypothesis (A.2) of Theorem A.1 are statements about every
displacement `z` in `H¹₀(0, T)`, that is, about every label velocity `v = zₜ` in `L²(0, T)` whose
time integral is zero. The lower bound for the form `∫ (K v · v + Ω v · z) dt` is proved in
`Euler.Torus.Endpoint.Coercivity` for paths with a continuous derivative. Does it hold for all
such `v`? It must, because the inverse of Appendix A is built on the Hilbert space of these
velocities. The constant is `1 / (2 D₋² (1 + ‖M‖∞)²)`, the one in the proof of Theorem 4.2.

## The idea

At a fixed label write `F` for `DₐX` and `M` for the velocity gradient along the path, and let `J`
be the primitive in time, a bounded operator on `L²(0, T)`. The form is
`Q(v) = ‖F v‖² + ⟨Ω v, J v⟩` with `Ω = F* (M* − M) F`, and both terms are continuous in `v` for the
`L²` norm. So the set of the `v` with `c ‖v‖² ≤ Q(v)` is closed. It contains the smooth `v` with
integral zero: the primitive of such a `v` vanishes at both ends and has a continuous
derivative, so the bound for paths applies. These `v` are dense in the kernel of the time
integral, which gives the bound on the whole kernel.

## Main results

* **definition** `TorusEuler.endpointTimeMultiplier`: multiplication on `L²(0, T)` by an operator
  field that is continuous on `[0, T]`.
* **definition** `TorusEuler.endpointL2Energy`: the form `Q(v) = ‖F v‖² + ⟨Ω v, J v⟩` on
  `L²(0, T)`, for operator fields `F`, `M` that are continuous on `[0, T]`.
* **lemma** `TorusEuler.endpointL2Energy_eq_integral`: `Q(v)` is the integral over `[0, T]` of the
  label energy `K g · g + Ω g · z` of any representative `g` of `v` and its primitive `z`.
* **lemma** `TorusEuler.endpointL2Energy_coercive`: let `0 < T ≤ 1`, `D ≥ 1`, `L ≥ 0`, and let
  `F`, `G`, `M`, `Mₜ` be curves of bounded operators on a real Hilbert space with `∂ₜF = M F`,
  `∂ₜM = Mₜ` on `[0, T]`, `Mₜ` continuous, `G F = 1`, `‖G‖ ≤ D`, `‖M‖ ≤ L` and
  `⟨H x, x⟩ ≤ |x|²` for `H = −(Mₜ + M²)`. Then `‖v‖² / (2 D² (1 + L)²) ≤ Q(v)` for every `v` in
  `L²(0, T)` with time integral zero.

## Relations

`TorusEuler.endpointL2Energy_coercive` strengthens
`TorusEuler.endpointLabelEnergy_coercive_velocity` from paths with a continuous derivative to
all velocities of `L²(0, T)` with integral zero. The density is
`TorusEuler.closure_smooth_meanZero_L2`, the primitive on `L²` is
`TorusEuler.endpointPrimitiveLp`, and the multiplication operator is built from
`TorusEuler.endpointL2Multiplier`. The theorem is used by
`TorusEuler.endpointMixedPathCoefficient_coercive`, which reads it as the coercivity of the path
operator `K − JΩ` at each label. `TorusEuler.paper_mean_hardy` (Lemma 4.1) uses
`TorusEuler.endpointL2Energy`, its continuity and its integral formula. The skew coefficient
`Ω = F* (M* − M) F` of (4.1) is `TorusEuler.vorticityForm` of `Euler.Torus.Endpoint.Kinetic`.

## What stays open

The statement is about one label. The hypotheses on `F`, `G`, `M` are those of a parent flow
with the Hessian bound `H ≤ 1`; they are discharged where the theorem is applied to the parent
coefficients, in `Euler.Torus.Endpoint.PhysicalMeanSolve` and
`Euler.Torus.Paper.PhysicalMeanStatements`. The module does not treat the dependence on the
label or the divergence constraint.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "timeMeasure" T => volume.restrict (Ioc (0 : ℝ) T)
local notation "TimeL2" T => Lp E 2 (timeMeasure T)

omit [CompleteSpace E] in
/-- An operator field that is continuous on `[0, T]` is bounded by one constant at almost every
time of `(0, T]`. -/
theorem continuousOn_aebound {T : ℝ} {A : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Icc 0 T)) :
    ∃ C : ℝ, ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  exact ⟨C, (ae_restrict_mem measurableSet_Ioc).mono
    (fun t ht => hC t (Ioc_subset_Icc_self ht))⟩

/-- Multiplication by an operator field continuous on the closed time interval: the bounded
operator `v ↦ (t ↦ A(t) v(t))` on `L²(0, T)`. The label energy `endpointL2Energy` and Lemma 4.1
in `Euler.Torus.Paper.MeanStatements` are written with it. -/
noncomputable def endpointTimeMultiplier {T : ℝ} (A : ℝ → E →L[ℝ] E)
    (hA : ContinuousOn A (Icc 0 T)) : (TimeL2 T) →L[ℝ] (TimeL2 T) :=
  endpointL2Multiplier A
    (hA.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self)
    (Classical.choose_spec (continuousOn_aebound hA))

omit [CompleteSpace E] in
/-- The multiplication operator acts pointwise: at almost every time of `(0, T]` the value of
`endpointTimeMultiplier A hA v` is `A t (v t)`. -/
theorem endpointTimeMultiplier_apply_ae {T : ℝ} (A : ℝ → E →L[ℝ] E)
    (hA : ContinuousOn A (Icc 0 T)) (v : TimeL2 T) :
    ⇑(endpointTimeMultiplier A hA v) =ᵐ[timeMeasure T] fun t => A t (v t) :=
  endpointL2Multiplier_apply_ae _ _ _ _

/-- If the operator fields `F` and `M` are continuous on `[0, T]`, then so is the field
`t ↦ F(t)* (M(t)* − M(t)) F(t)`. -/
theorem continuousOn_vorticityForm {T : ℝ} {F M : ℝ → E →L[ℝ] E}
    (cF : ContinuousOn F (Icc 0 T)) (cM : ContinuousOn M (Icc 0 T)) :
    ContinuousOn (fun t => vorticityForm (F t) (M t)) (Icc 0 T) := by
  have hAdj : Continuous (fun A : E →L[ℝ] E => A.adjoint) :=
    ContinuousLinearMap.adjoint.continuous
  exact (hAdj.comp_continuousOn cF).clm_comp
    (((hAdj.comp_continuousOn cM).sub cM).clm_comp cF)

/-- The bounded quadratic form from (4.7), on the fixed-label velocity space: for operator fields
`F` and `M` that are continuous on `[0, T]` and `v` in `L²(0, T)`, the number
`‖F v‖² + ⟨Ω v, J v⟩`, where `Ω = F* (M* − M) F` and `J v` is the primitive of `v` in time. For a
displacement `z = J v` this is `∫ (K zₜ · zₜ + Ω zₜ · z) dt`, the left side of (4.7).
`endpointL2Energy_coercive` bounds it from below. -/
noncomputable def endpointL2Energy {T : ℝ} (hT : 0 ≤ T) (F M : ℝ → E →L[ℝ] E)
    (cF : ContinuousOn F (Icc 0 T)) (cM : ContinuousOn M (Icc 0 T)) (v : TimeL2 T) : ℝ :=
  ‖endpointTimeMultiplier F cF v‖ ^ 2 +
    ⟪endpointTimeMultiplier (fun t => vorticityForm (F t) (M t))
      (continuousOn_vorticityForm cF cM) v, endpointPrimitiveLp hT v⟫_ℝ

/-- The form `endpointL2Energy` is continuous in `v` for the norm of `L²(0, T)`. -/
theorem continuous_endpointL2Energy {T : ℝ} (hT : 0 ≤ T) (F M : ℝ → E →L[ℝ] E)
    (cF : ContinuousOn F (Icc 0 T)) (cM : ContinuousOn M (Icc 0 T)) :
    Continuous (endpointL2Energy hT F M cF cM) :=
  ((endpointTimeMultiplier F cF).continuous.norm.pow 2).add
    ((endpointTimeMultiplier (fun t => vorticityForm (F t) (M t))
      (continuousOn_vorticityForm cF cM)).continuous.inner (endpointPrimitiveLp hT).continuous)

/-- The L² quadratic form agrees with the integral on any representative and its primitive.

Let `F` and `M` be continuous on `[0, T]`, `T ≥ 0`, and let the function `g` equal `v` at almost
every time of `(0, T]`. Then `endpointL2Energy` at `v` is `∫₀ᵀ (K g · g + Ω g · z) dt`, where `z`
is the primitive of `g` from time zero and the integrand is `endpointLabelEnergy`. This links
the form on `L²` to the form on paths, both in `endpointL2Energy_coercive` and in Lemma 4.1 of
`Euler.Torus.Paper.MeanStatements`. The proof writes both terms as integrals of pointwise inner
products. -/
theorem endpointL2Energy_eq_integral {T : ℝ} (hT : 0 ≤ T)
    {F M : ℝ → E →L[ℝ] E} (cF : ContinuousOn F (Icc 0 T)) (cM : ContinuousOn M (Icc 0 T))
    {v : TimeL2 T} {g : ℝ → E} (hg : v =ᵐ[timeMeasure T] g) :
    endpointL2Energy hT F M cF cM v =
      ∫ t in (0 : ℝ)..T, endpointLabelEnergy (F t) (M t) (endpointPrimitive g t) (g t) := by
  let w := endpointTimeMultiplier F cF v
  let y := endpointTimeMultiplier (fun t => vorticityForm (F t) (M t))
    (continuousOn_vorticityForm cF cM) v
  let z := endpointPrimitiveLp hT v
  change ‖w‖ ^ 2 + ⟪y, z⟫_ℝ = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_add
    (L2.integrable_inner w w) (L2.integrable_inner y z), intervalIntegral.integral_of_le hT]
  apply integral_congr_ae
  filter_upwards [endpointTimeMultiplier_apply_ae F cF v,
    endpointTimeMultiplier_apply_ae (fun t => vorticityForm (F t) (M t))
      (continuousOn_vorticityForm cF cM) v,
    endpointPrimitiveLp_apply_ae hT v, hg, ae_restrict_mem measurableSet_Ioc] with t hw hy hz hvg ht
  have hz' := endpointPrimitive_congr_ae hg (Ioc_subset_Icc_self ht)
  change ⟪w t, w t⟫_ℝ + ⟪y t, z t⟫_ℝ = _
  change w t = F t (v t) at hw
  change y t = vorticityForm (F t) (M t) (v t) at hy
  change z t = endpointPrimitive v t at hz
  rw [hw, hy, hz, hz', hvg]
  simp only [endpointLabelEnergy, vorticityForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- Fixed-label coercivity on all zero-mean velocities, with the coefficient in Theorem 4.2.
The displacement is the absolutely continuous primitive with L² derivative.

Let `0 < T ≤ 1`, `D ≥ 1` and `L ≥ 0`. Let `F`, `G`, `M`, `Mt` be curves of bounded operators on
a real Hilbert space such that on `[0, T]`: `F` and `M` are continuous, `F` has the derivative
`M F` and `M` the derivative `Mt`, `Mt` is continuous, `G F = 1`, `‖G‖ ≤ D`, `‖M‖ ≤ L`, and
`⟨H x, x⟩ ≤ ‖x‖²` for `H = −(Mt + M²)`. Then every `v` in `L²(0, T)` with time integral zero has
`‖v‖² / (2 D² (1 + L)²) ≤ endpointL2Energy` at `v`. This is hypothesis (A.2) of Theorem A.1 of
the paper for the coefficients of a parent, and `endpointMixedPathCoefficient_coercive` applies
it at each label. The proof checks the bound for smooth `v` of integral zero with
`endpointLabelEnergy_coercive_velocity` and extends it by density and continuity. -/
theorem endpointL2Energy_coercive {T D L : ℝ} {F G M Mt : ℝ → E →L[ℝ] E}
    (hT : 0 < T) (hT1 : T ≤ 1) (hD : 1 ≤ D) (hL : 0 ≤ L)
    (cF : ContinuousOn F (Icc 0 T)) (cM : ContinuousOn M (Icc 0 T))
    (hF : ∀ t ∈ Icc 0 T, HasDerivWithinAt F ((M t).comp (F t)) (Icc 0 T) t)
    (hM : ∀ t ∈ Icc 0 T, HasDerivWithinAt M (Mt t) (Icc 0 T) t)
    (hMt : ContinuousOn Mt (Icc 0 T))
    (hGF : ∀ t ∈ Icc 0 T, (G t).comp (F t) = ContinuousLinearMap.id ℝ E)
    (hGbound : ∀ t ∈ Icc 0 T, ‖G t‖ ≤ D) (hMbound : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ L)
    (hupper : ∀ t ∈ Icc 0 T, ∀ x : E, ⟪endpointHessian (M t) (Mt t) x, x⟫_ℝ ≤ ‖x‖ ^ 2)
    (v : TimeL2 T) (hv : endpointIntegral T v = 0) :
    (1 / (2 * D ^ 2 * (1 + L) ^ 2)) * ‖v‖ ^ 2 ≤ endpointL2Energy hT.le F M cF cM v := by
  let c : ℝ := 1 / (2 * D ^ 2 * (1 + L) ^ 2)
  let good : Set (TimeL2 T) := {w | c * ‖w‖ ^ 2 ≤ endpointL2Energy hT.le F M cF cM w}
  have hgood : IsClosed good :=
    isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (continuous_endpointL2Energy hT.le F M cF cM)
  have hsmooth : {w : TimeL2 T | ∃ g : ℝ → E, w =ᵐ[timeMeasure T] g ∧
      ContDiff ℝ ∞ g ∧ (∫ t, g t ∂timeMeasure T) = 0} ⊆ good := by
    rintro w ⟨g, hwg, hg, hmean⟩
    have hz : ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (endpointPrimitive g) (g t) (Icc 0 T) t :=
      fun t _ => (hasDerivAt_endpointPrimitive hg.continuous t).hasDerivWithinAt
    have hzT : endpointPrimitive g T = 0 := by
      simpa only [endpointPrimitive, intervalIntegral.integral_of_le hT.le] using hmean
    have hnorm : ‖w‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT.le]
      exact integral_congr_ae (hwg.mono fun t ht => by
        change ⟪w t, w t⟫_ℝ = ‖g t‖ ^ 2
        rw [ht, real_inner_self_eq_norm_sq])
    change c * ‖w‖ ^ 2 ≤ endpointL2Energy hT.le F M cF cM w
    rw [hnorm, endpointL2Energy_eq_integral hT.le cF cM hwg]
    exact endpointLabelEnergy_coercive_velocity hT.le hT1 hD hL hF hM hz hMt
      hg.continuous.continuousOn (by simp [endpointPrimitive]) hzT hGF hGbound hMbound hupper
  have hsubset := closure_minimal hsmooth hgood
  rw [closure_smooth_meanZero_L2 hT] at hsubset
  exact hsubset hv

end TorusEuler
