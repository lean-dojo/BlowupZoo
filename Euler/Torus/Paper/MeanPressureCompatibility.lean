/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperMeanPressureCompatibility.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Fourier.TruncatedParentProjectedMomentum
public import Euler.Torus.Paper.MeanStatements

/-!
# Theorem 4.2: the pressure form of the endpoint problem (4.9) and its projected form agree

## Motivation

Is a solution of the endpoint problem with a pressure the one that the inverse produces?
The paper states the endpoint problem (4.9) of Subsection 4.3 with three unknowns: the
displacement `z` with `z(0) = z(T) = 0`, a divergence-free field `c` that does not depend on time,
and a label gradient `∇φ`, in `K v - ∫₀ᵗ Ω v + L = c + ∇φ` with `v = zₜ`. The inverse of the library
solves the projected form: the Leray projection of the left side is one field `c` at all times.
Theorem 4.2 asserts existence and uniqueness for the first form. This module shows that every
solution in the sense of the paper is a solution in the projected sense, so that the uniqueness
of the library applies to it, and that the remaining data of the paper are determined: the
gradient, the potential of mean zero, and the constant, which is the initial velocity.

## The idea

The Leray projection annihilates the gradient of a periodic function. For a smooth potential
this is integration by parts against divergence-free fields. A potential of the paper is only
`C¹`, with a gradient in `C^{0,1/2}`; the smooth Fourier cutoffs of the gradient are gradients of
smooth potentials and converge to it uniformly, and the projection is continuous from uniform
convergence to `L²`. So projecting (4.9) removes `∇φ` and leaves `c`, which the projection fixes
because it is divergence free. At `t = 0` the integral is empty, so if `K(0) = Id` and `L(0) = 0`
the equation reads `v(0) = c + ∇φ(0)` and its projection gives `c = v(0)`: the constant is the
initial velocity that the two end conditions select. A function on `ℝ³` with zero gradient is
constant, and a constant of mean zero over the cell is zero, which gives the uniqueness of the
normalized potential.

## Main results

* **lemma** `TorusEuler.paperMean_projection_C1_gradient_zero`: if a field `g` of the Hölder
  space `C^{0,1/2}(𝕋³; ℝ³)` is the gradient of a periodic `C¹` function, then its Leray
  projection is zero.
* **lemma** `TorusEuler.PaperMeanIntegratedSolution.exists_of_displacement_pressure_equation`:
  for all coefficient curves `K`, `Ω` and every source, a displacement `z` with values in the
  divergence-free Hölder fields, with continuous velocity `v = zₜ` on `[0, T]` and
  `z(0) = z(T) = 0`, that satisfies (4.9) with a constant `c` and periodic potentials `φ(t)`
  whose gradients are Hölder fields, is a solution in the projected sense, with the same `v`
  and `c`.
* **lemma** `TorusEuler.PaperMeanIntegratedSolution.pressure_gradient_eq_on`: two instances of
  (4.9) with the same velocity on `[0, T]` and the same constant have the same gradient field
  at every time of `[0, T]`.
* **lemma** `TorusEuler.PaperMeanIntegratedSolution.constant_eq_initial`: if `K(0) = Id` and the
  source vanishes at `t = 0`, the constant of a solution is its velocity at time zero.
* **lemma** `TorusEuler.paperMean_normalized_potential_eq`: two functions on `ℝ³` with the same
  gradient field and integral zero over the centered cell are equal.
* **definition** `TorusEuler.PaperMeanIntegratedSolution.of_pressure_equation`: the solution in
  the projected sense made from a velocity, a constant and `C¹` potentials that satisfy (4.9).

## Relations

The projected form `TorusEuler.PaperMeanIntegratedSolution`, the left side
`TorusEuler.paperMeanIntegratedMomentum` and the opposite direction, from the projected form to
a potential, `TorusEuler.PaperMeanIntegratedSolution.exists_potential`, are in
`Euler.Torus.Paper.MeanStatements`, where `TorusEuler.paperMean_projection_gradient_zero` is the
case of a smooth potential. The approximation uses
`TorusEuler.realVectorFourierCutoff_gradient`
(`Euler.Torus.Fourier.TruncatedParentProjectedMomentum`) and
`TorusEuler.tendstoUniformly_lift_smoothFourierCutoff` (`Euler.Torus.Endpoint.PressureRecovery`).
`Euler.Torus.Paper.AppendixARecovery` uses `paperMean_projection_C1_gradient_zero` for the same
compatibility in Theorem A.1. The other results are used by no other module: the authors'
ledger lists them under Theorem 4.2, for the uniqueness of the pressure, and neither of the
two main theorems depends on them.

## What stays open

Existence, the uniqueness of the velocity and the Hölder bound are not proved here; they are
`TorusEuler.paper_mean_inverse` (`Euler.Torus.Paper.PhysicalMeanStatements`). The two hypotheses
of `constant_eq_initial`, `K(0) = Id` and `L(0) = 0`, hold for the coefficients of a flow that
starts at the identity and for the source of a force, as the paper notes after (4.9); this
module does not instantiate them. The coefficients `K` and `Ω` are arbitrary curves here: no
coercivity is used.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "C½" => HalfHolder A Vec3
local notation "K½" => HalfHolder A (Vec3 →L[ℝ] Vec3)
local notation "S" => endpointHalfHolderSolenoidal
local notation "P" => endpointStrongSpatialProjection

/-- The spatial Leray projection kills the gradient of any periodic (C^1)
potential whose gradient belongs to the spatial Hölder space.

Statement: if `g` is a field of `C^{0,1/2}(𝕋³; ℝ³)`, `q` is a periodic `C¹` function on `ℝ³`, and
`g = ∇q` at every point, then the Leray projection of `g` is zero.

Use. It turns the equation (4.9) with a pressure gradient into its projected form
(`PaperMeanIntegratedSolution.of_pressure_equation`), and the same in Theorem A.1.

Proof. The smooth Fourier cutoffs of `g` are gradients of the cutoffs of `q`, which are smooth
potentials, so their projections vanish; they converge to `g` uniformly, and the projection is
continuous from the uniform norm to `L²`. -/
theorem paperMean_projection_C1_gradient_zero (g : C½) (q : Vec3 → ℝ)
    (hq₁ : ContDiff ℝ 1 q) (hqper : SpatiallyPeriodic q)
    (hq : ∀ x, HalfHolder.eval (toUnitTorus x) g = gradient q x) :
    P g = 0 := by
  -- `q` as a continuous function on the torus, and `g` as a continuous field
  obtain ⟨p, hp⟩ := hqper.exists_continuousTorusFunction hq₁.continuous
  let d := endpointHalfHolderToContinuous g
  have hpEq : (fun x => p (toUnitTorus x)) = q := funext hp
  have hp₁ : ContDiff ℝ 1 (fun x => p (toUnitTorus x)) := by rwa [hpEq]
  have hd (x : Vec3) : d (toUnitTorus x) = gradient (fun y => p (toUnitTorus y)) x := by
    rw [hpEq]
    exact hq x
  -- the smooth Fourier cutoffs of `q` at the frequencies `n + 1`, and their gradients
  let ψ := dyadicMultiplierCutoff
  let Λ (n : ℕ) := (n : ℝ) + 1
  let qn (n : ℕ) : EndpointSmoothPotential :=
    ⟨fun x => realScalarFourierCutoff ψ (Λ n) p (toUnitTorus x),
      Complex.reCLM.contDiff.comp
        (contDiff_lift_smoothFourierCutoff ψ (Λ n) (fun a => (p a : ℂ))),
      fun j _ => congrArg (realScalarFourierCutoff ψ (Λ n) p)
        ((toUnitTorus_eq_iff _ _).mpr ⟨j, rfl⟩)⟩
  let Gn n := endpointPotentialGradient (qn n)
  -- the gradient of the cutoff of `q` is the cutoff of `g`
  have hn (n : ℕ) (x : Vec3) :
      Gn n (toUnitTorus x) = realVectorFourierCutoff ψ (Λ n) d (toUnitTorus x) := by
    rw [show Gn n = endpointPotentialGradient (qn n) from rfl, endpointPotentialGradient_toUnitTorus]
    exact (congrFun (realVectorFourierCutoff_gradient ψ (Λ n) p d hp₁ hd) x).symm
  -- the cutoffs of `g` converge to `g` uniformly
  have happrox := periodicRealPartVector.uniformContinuous.comp_tendstoUniformly
    (tendstoUniformly_lift_smoothFourierCutoff
      (fun ξ hξ => dyadicMultiplierCutoff_zero ξ hξ.le) dyadicMultiplierCutoff_smooth
      (dyadicMultiplierCutoff_unit 0 (by simp)) (endpointComplexifyContinuous d))
  change TendstoUniformly (fun (n : ℕ) x => realVectorFourierCutoff ψ (Λ n) d (toUnitTorus x))
    (fun x => periodicRealPartVector (endpointComplexifyContinuous d (toUnitTorus x))) atTop at happrox
  have hre (a : A) : periodicRealPartVector (endpointComplexifyContinuous d a) = d a :=
    periodicRealPartVector_complexifyVector _
  simp_rw [hre, ← hn] at happrox
  have ht : Tendsto Gn atTop (𝓝 d) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp happrox (ε / 2) (half_pos hε)] with n hn'
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (ContinuousMap.dist_le (half_pos hε).le).mpr
    intro a
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective a
    rw [dist_comm]
    exact (hn' x).le
  -- the projection vanishes on each smooth gradient, hence on the limit
  let Q := endpointWeakSpatialProjection.comp (ContinuousMap.toLp (E := Vec3) 2 unitTorusMeasure ℝ)
  have hzero (n : ℕ) : Q (Gn n) = 0 := by
    let w := (Gn n).toLp 2 unitTorusMeasure ℝ
    let : CompleteSpace endpointSpatialSolenoidal := isClosed_endpointSpatialSolenoidal.completeSpace_coe
    change endpointSpatialSolenoidal.orthogonalProjectionOnto w = 0
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    apply (endpointSpatialSolenoidal.mem_orthogonal' w).mpr
    intro v hv
    rw [L2.inner_def]
    have hEq := (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) unitTorusMeasure
      (Gn n)).mono fun a ha => congrArg (fun x : Vec3 => ⟪x, v a⟫_ℝ) ha
    exact (integral_congr_ae hEq).trans ((mem_endpointSpatialSolenoidal v).mp hv (qn n))
  have hlim := (Q.continuous.tendsto d).comp ht
  have hlim' : Tendsto (fun n : ℕ => Q (Gn n)) atTop (𝓝 (0 : endpointSpatialSolenoidal)) :=
    tendsto_const_nhds.congr fun n => (hzero n).symm
  have hdzero : Q d = 0 := tendsto_nhds_unique hlim hlim'
  change endpointWeakSpatialProjection ((endpointHalfHolderToContinuous g).toLp 2 unitTorusMeasure ℝ) = 0 at hdzero
  rw [endpointHalfHolderToContinuous_toLp, endpointStrongSpatialProjection_agrees_weak] at hdzero
  apply endpointSolenoidalEmbedding_injective
  rw [map_zero]
  exact hdzero

/-- A solution of (4.9) in the original periodic pressure formulation
is a solution of the compressed equation used by the inverse.

Given a continuous velocity `v` on `[0, T]` with values in the divergence-free Hölder fields
whose primitive vanishes at `T`, a divergence-free field `c`, and periodic `C¹` potentials `φ(t)`
with gradient fields `Gφ(t)` such that `K v - ∫₀ᵗ Ω v + src = c + Gφ` on `[0, T]`, this is the
solution in the projected sense with velocity `v` and constant `c`. The projection removes `Gφ`
and fixes `c`. -/
def PaperMeanIntegratedSolution.of_pressure_equation {T : ℝ} {K Ω : ℝ → K½} {src : ℝ → C½}
    (v : ℝ → S) (c : S) (hv : ContinuousOn v (Icc 0 T)) (hEnd : endpointPrimitive v T = 0)
    (φ : Pressure) (Gφ : ℝ → C½)
    (hφ : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (φ t) ∧ ContDiff ℝ 1 (φ t) ∧
      ∀ x, HalfHolder.eval (toUnitTorus x) (Gφ t) = gradient (φ t) x)
    (hEq : ∀ t ∈ Icc 0 T, paperMeanIntegratedMomentum K Ω src v t = (c : C½) + Gφ t) :
    PaperMeanIntegratedSolution T K Ω src where
  velocity := v
  constant := c
  continuous := hv
  terminal := hEnd
  projected := by
    intro t ht
    obtain ⟨hp, h₁, hg⟩ := hφ t ht
    rw [hEq t ht, map_add, paperMean_projection_C1_gradient_zero (Gφ t) (φ t) h₁ hp hg, add_zero]
    apply Subtype.ext
    exact (endpointStrongSpatialLeray_fixed_iff c.val).2 c.property


/-- A represented Hölder gradient makes its potential continuously differentiable: if a
function `q` on `ℝ³` has at every point the gradient given by a field of `C^{0,1/2}(𝕋³; ℝ³)`,
then `q` is of class `C¹`. -/
theorem paperMean_contDiff_one_of_hasGradientAt (g : C½) (q : Vec3 → ℝ)
    (h : ∀ x, HasGradientAt q (HalfHolder.eval (toUnitTorus x) g) x) :
    ContDiff ℝ 1 q := by
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun x => (h x).hasFDerivAt.differentiableAt, ?_⟩
  have heq : fderiv ℝ q = fun x =>
      InnerProductSpace.toDual ℝ Vec3 (endpointHalfHolderToContinuous g (toUnitTorus x)) :=
    funext fun x => (h x).hasFDerivAt.fderiv
  rw [heq]
  exact (InnerProductSpace.toDual ℝ Vec3).continuous.comp
    ((endpointHalfHolderToContinuous g).continuous.comp isOpenQuotientMap_toUnitTorus.continuous)

/-- The gradient in (4.9) is unique as a continuous Hölder curve on the slab
once the velocity and the solenoidal constant agree.

Statement: if `K v - ∫₀ᵗ Ω v + src = c + Gφ` and `K w - ∫₀ᵗ Ω w + src = k + Gψ` on `[0, T]`, with
`v = w` on `[0, T]` and `c = k`, then `Gφ = Gψ` on `[0, T]`. With the uniqueness of `v` and `c` in
Theorem 4.2 this gives the uniqueness of the gradient `∇φ`. The two left sides are equal, so
the gradients are. -/
theorem PaperMeanIntegratedSolution.pressure_gradient_eq_on {T : ℝ} {K Ω : ℝ → K½}
    {src : ℝ → C½} {v w : ℝ → S} {c k : S} {Gφ Gψ : ℝ → C½}
    (hv : EqOn v w (Icc 0 T)) (hc : c = k)
    (hφ : ∀ t ∈ Icc 0 T, paperMeanIntegratedMomentum K Ω src v t = (c : C½) + Gφ t)
    (hψ : ∀ t ∈ Icc 0 T, paperMeanIntegratedMomentum K Ω src w t = (k : C½) + Gψ t) :
    EqOn Gφ Gψ (Icc 0 T) := by
  intro t ht
  have hI : endpointPrimitive (fun r => (Ω r).coefficientMul (v r).val) t =
      endpointPrimitive (fun r => (Ω r).coefficientMul (w r).val) t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro r hr
    change (Ω r).coefficientMul (v r).val = (Ω r).coefficientMul (w r).val
    rw [hv (Icc_subset_Icc_right ht.2 hr)]
  have hEq : paperMeanIntegratedMomentum K Ω src v t =
      paperMeanIntegratedMomentum K Ω src w t := by
    unfold paperMeanIntegratedMomentum
    rw [hv ht, hI]
  rw [hφ t ht, hψ t ht, hc] at hEq
  exact add_left_cancel hEq

/-- If the kinetic coefficient starts at the identity and the integrated source
vanishes initially, the solenoidal constant equals the initial velocity.

Statement: for a solution of the projected problem on `[0, T]`, `T ≥ 0`, if `K(0)` is the identity
at every label and `src(0) = 0`, then its constant is its velocity at time zero. This is the
remark after (4.9): the constant `c` is the initial value of the correction that the end
conditions select. At `t = 0` the equation reads `P(v(0)) = c`, and `v(0)` is divergence free. -/
theorem PaperMeanIntegratedSolution.constant_eq_initial {T : ℝ} {K Ω : ℝ → K½}
    {src : ℝ → C½} (hT : 0 ≤ T) (s : PaperMeanIntegratedSolution T K Ω src)
    (hK : ∀ a, HalfHolder.eval a (K 0) = ContinuousLinearMap.id ℝ Vec3) (hsrc : src 0 = 0) :
    s.constant = s.velocity 0 := by
  have hmul : (K 0).coefficientMul (s.velocity 0).val = (s.velocity 0).val := by
    apply HalfHolder.ext
    intro a
    rw [HalfHolder.eval_coefficientMul, hK, ContinuousLinearMap.id_apply]
  have hp := s.projected 0 ⟨le_rfl, hT⟩
  simp only [paperMeanIntegratedMomentum, endpointPrimitive, intervalIntegral.integral_same,
    sub_zero, hsrc, add_zero, hmul] at hp
  rw [← hp]
  exact Subtype.ext ((endpointStrongSpatialLeray_fixed_iff _).2 (s.velocity 0).property)


/-- Two mean-zero potentials with the same represented gradient coincide.

Statement: if two functions `φ`, `ψ` on `ℝ³` have at every point the same gradient, given by a
field of `C^{0,1/2}(𝕋³; ℝ³)`, and both have integral zero over the centered cell, then `φ = ψ`.
This is the uniqueness of the normalized pressure potential in Theorem 4.2. The difference has
zero derivative, so it is a constant, and its integral over the cell of volume one is zero. -/
theorem paperMean_normalized_potential_eq (G : C½) {φ ψ : Vec3 → ℝ}
    (hφ : ∀ x, HasGradientAt φ (HalfHolder.eval (toUnitTorus x) G) x)
    (hψ : ∀ x, HasGradientAt ψ (HalfHolder.eval (toUnitTorus x) G) x)
    (mφ : (∫ x in centeredCell, φ x) = 0) (mψ : (∫ x in centeredCell, ψ x) = 0) :
    φ = ψ := by
  let k : ℝ := φ 0 - ψ 0
  have hφd : Differentiable ℝ φ := fun x => (hφ x).hasFDerivAt.differentiableAt
  have hψd : Differentiable ℝ ψ := fun x => (hψ x).hasFDerivAt.differentiableAt
  have heq : (fun x => φ x - ψ x) = fun _ => k := by
    apply eq_of_fderiv_eq (hφd.sub hψd) (differentiable_const k) _ 0 rfl
    intro x
    rw [((hφ x).hasFDerivAt.sub (hψ x).hasFDerivAt).fderiv, sub_self, fderiv_fun_const, Pi.zero_apply]
  have hI : (∫ x in centeredCell, φ x - ψ x) = 0 := by
    rw [integral_sub (hφd.continuous.continuousOn.integrableOn_compact isCompact_centeredCell)
      (hψd.continuous.continuousOn.integrableOn_compact isCompact_centeredCell), mφ, mψ, sub_zero]
  rw [heq] at hI
  let : IsProbabilityMeasure unitTorusMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin 3 =>
      (AddCircle.haarAddCircle : Measure UnitAddCircle)))
  have hvol : (volume : Measure Vec3).real centeredCell = 1 := by
    have h := torusIntegral_eq_centeredCell (fun _ => (1 : ℝ))
    simpa only [integral_const, setIntegral_const, measureReal_def, Measure.restrict_apply_univ,
      measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one] using h.symm
  have hk : k = 0 := by simpa only [setIntegral_const, hvol, one_smul] using hI
  exact funext fun x => sub_eq_zero.mp ((congrFun heq x).trans hk)


/-- Local shortcut instance: the space `S` of divergence-free fields of `C^{0,1/2}(𝕋³; ℝ³)` is a
normed group, with the norm of the Hölder space. -/
local instance paperPressureSolenoidalNormedGroup : NormedAddCommGroup S := inferInstance
/-- Local shortcut instance: the space `S` of divergence-free Hölder fields is a real normed
space. -/
local instance paperPressureSolenoidalNormedSpace : NormedSpace ℝ S := inferInstance

set_option maxHeartbeats 1800000 in
/-- A solenoidal displacement with zero endpoint values and the original
periodic-pressure equation gives a solution in the inverse's domain.

Statement. Let `z` and `v` be curves of divergence-free Hölder fields on `[0, T]`, `T ≥ 0`, with
`v` continuous, `zₜ = v` on `[0, T]` and `z(0) = z(T) = 0`. Let `c` be a divergence-free field and
`φ(t)` periodic functions with gradient fields `Gφ(t)` in `C^{0,1/2}` such that
`K v - ∫₀ᵗ Ω v + src = c + Gφ` on `[0, T]`. Then there is a solution `s` in the projected sense
with velocity `v` and constant `c`, and the primitive of its velocity is `z` on `[0, T]`.

Use. A solution of (4.9) as the paper states it is in the class where the library proves
uniqueness.

Proof. The primitive of `v` is `z`, because `z(0) = 0`, so it vanishes at `T`. Each `φ(t)` is `C¹`,
and `of_pressure_equation` applies. -/
theorem PaperMeanIntegratedSolution.exists_of_displacement_pressure_equation
    {T : ℝ} {K Ω : ℝ → K½} {src : ℝ → C½} (hT : 0 ≤ T)
    (z v : ℝ → S) (c : S) (hv : ContinuousOn v (Icc 0 T))
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (v t) (Icc 0 T) t)
    (h0 : z 0 = 0) (hEnd : z T = 0) (φ : Pressure) (Gφ : ℝ → C½)
    (hφ : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (φ t) ∧
      ∀ x, HasGradientAt (φ t) (HalfHolder.eval (toUnitTorus x) (Gφ t)) x)
    (hEq : ∀ t ∈ Icc 0 T, paperMeanIntegratedMomentum K Ω src v t = (c : C½) + Gφ t) :
    ∃ s : PaperMeanIntegratedSolution T K Ω src,
      s.velocity = v ∧ s.constant = c ∧ EqOn (endpointPrimitive s.velocity) z (Icc 0 T) := by
  let : CompleteSpace S := isClosed_endpointHalfHolderSolenoidal.completeSpace_coe
  have hZ : EqOn (endpointPrimitive v) z (Icc 0 T) := by
    intro t ht
    have hI : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    apply Subtype.ext
    apply HalfHolder.ext
    intro a
    let ev : S →L[ℝ] Vec3 := (HalfHolder.eval a).comp endpointHalfHolderSolenoidal.subtypeL
    have hDeriv (r : ℝ) (hr : r ∈ Icc 0 T) :
        HasDerivWithinAt (fun u => ev (z u)) (ev (v r)) (Icc 0 T) r :=
      ev.hasFDerivAt.comp_hasDerivWithinAt r (hz r hr)
    have hzc : ContinuousOn (fun r => ev (z r)) (Icc 0 T) := fun r hr =>
      (hDeriv r hr).continuousWithinAt
    have hInt : IntervalIntegrable v volume 0 t :=
      (hv.mono hI).intervalIntegrable_of_Icc ht.1
    have hIntEv : IntervalIntegrable (fun r => ev (v r)) volume 0 t :=
      (ev.continuous.comp_continuousOn (hv.mono hI)).intervalIntegrable_of_Icc ht.1
    change ev (∫ r in (0 : ℝ)..t, v r) = ev (z t)
    rw [← ev.intervalIntegral_comp_comm hInt, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      ht.1 (hzc.mono hI) (fun r hr => (hDeriv r (hI (Ioo_subset_Icc_self hr))).hasDerivAt
        (mem_of_superset (isOpen_Ioo.mem_nhds hr) (Ioo_subset_Icc_self.trans hI))) hIntEv,
      h0, map_zero, sub_zero]
  let u := PaperMeanIntegratedSolution.of_pressure_equation v c hv
    ((hZ ⟨hT, le_rfl⟩).trans hEnd) φ Gφ
    (fun t ht => ⟨(hφ t ht).1, paperMean_contDiff_one_of_hasGradientAt (Gφ t) (φ t) (hφ t ht).2,
      fun x => ((hφ t ht).2 x).gradient.symm⟩) hEq
  exact ⟨u, rfl, rfl, hZ⟩

end

end TorusEuler
