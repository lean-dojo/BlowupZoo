/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/MeanPressureHessian.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.CoefficientCompatibility
public import Euler.Torus.Fourier.PressureHessianMultiplier
public import Euler.Torus.Fourier.SmoothPeriodicHolder
public import Euler.Torus.Fourier.TruncatedParentPoissonPressure

/-!
# The Poisson equation of the mean pressure and the bound for its Hessian

In the linearized Euler equation `∂ₜV + (U·∇)V + (V·∇)U + ∇q = f` with divergence-free `U`, `V`, the
pressure solves `Δq = div f - 2 tr(∇U ∇V)`. For smooth enough periodic fields on `[0, T]` with `∇U`
at most `MU` in `C^{0,1/2}` and `V`, `f` at most `MV`, `Mf` in `C^{1,1/2}`,
`TorusEuler.meanPressureHessian_closedSlab_bound` bounds `D²q(t)` by `48 ‖D²Δ⁻¹‖ (Mf + MU MV)` in
`C^{0,1/2}`. Here `‖D²Δ⁻¹‖` is the norm of `TorusEuler.pressureHessianMultiplier`.
`Euler.Torus.Hierarchy.PhysicalPressureBounds` and `Euler.Torus.Induction.StagePressureBounds` use
this bound with `TorusEuler.meanPressureHessian_rate_absorption`.

## Motivation

The endpoint problem of the next step needs an upper bound for the pressure Hessian of the new
parent. Lemma 5.9 of the paper bounds the Hessian of the pressure that a step adds, (5.49), and
one part of that pressure is the sum of the mean pressures. In Eulerian coordinates the mean
correction `B` solves the linearized Euler equation (4.12) over the parent `U` with a pressure
`q` and a source `f`. How large is the Hessian of `q`? This module carries the step of the proof
of Lemma 5.9 that answers: `q` solves a Poisson equation, so its Hessian is bounded in `C^{0,1/2}`
by the source and by the product of the two velocity gradients. The bound enters the pressure
budget of the induction of Theorem 7.1.

## The idea

Take the divergence of `∂ₜB + (U·∇)B + (B·∇)U + ∇q = f`. The time derivative of a divergence-free
field is divergence free. For divergence-free `U` and `B` the two advection terms have divergence
`2 tr(∇U ∇B)`: this follows from `div((v·∇)v) = tr((∇v)²)` applied to `U + B`, `U` and `B`. So
`Δq = div f − 2 tr(∇U ∇B)`. The right side is a Hölder function on the torus, bounded by
`3 ‖∇f‖ + 12 ‖∇U‖ ‖∇B‖` in the Hölder norm. The operator `D² Δ⁻¹` is a Fourier multiplier of
order zero that is bounded on `C^{0,1/2}`, which gives the bound for `D²q`. With the sizes of
the paper, `‖∇U‖ ≤ C 𝖣²` and source and mean of size `𝖣ᵇ λ^(-5/2)`, the Hessian is of size
`𝖣^(b+2) λ^(-5/2)`.

## Main results

* **lemma** `TorusEuler.divergence_linearizedAdvection_eq_two_trace`: for divergence-free fields
  `U`, `V` of class `C²` on `ℝ³`, `div((U·∇)V + (V·∇)U) = 2 tr(∇U ∇V)`.
* **lemma** `TorusEuler.meanPressure_poisson_closedSlab`: for `T > 0`, if `U` and `V` are `C²` on
  `[0, T] × ℝ³` and divergence free, `q(t)` is `C²`, and
  `∂ₜV + (U·∇)V + (V·∇)U + ∇q = f` holds on `[0, T]` with the time derivative taken within
  `[0, T]`, then `Δq = div f − 2 tr(∇U ∇V)` at every time of `[0, T]`.
* **definition** `TorusEuler.meanPressurePoissonSource`: the Hölder function
  `tr(Df) − 2 tr(DU DV)` of three Hölder matrix fields.
* **lemma** `TorusEuler.meanPressureHessian_halfHolder_of_periodicPoisson`: if `q` is smooth and
  periodic, `DU`, `DV`, `Df` are periodic matrix fields of class `C^{0,1/2}`, and
  `Δq = tr(Df) − 2 tr(DU DV)`, then `D²q` is of class `C^{0,1/2}` with norm at most
  `48 ‖D²Δ⁻¹‖ (‖Df‖ + ‖DU‖ ‖DV‖)`.
* **lemma** `TorusEuler.meanPressureHessian_closedSlab_bound`: under the hypotheses of the
  Poisson lemma, with `q(t)` smooth and all fields periodic, if at every time of `[0, T]` the
  norms of `∇U` in `C^{0,1/2}` and of `V` and `f` in `C^{1,1/2}` are at most `MU`, `MV`, `Mf`, then
  the `C^{0,1/2}` norm and the supremum of `D²q(t)` are at most `48 ‖D²Δ⁻¹‖ (Mf + MU MV)`,
  uniformly on `[0, T]`.
* **lemma** `TorusEuler.meanPressureHessian_rate_absorption`: if `MU ≤ Cparent D²` and `MV`, `Mf`
  are at most `Cmean Dᵇ λ^(-5/2)`, with `D ≥ 1`, then that bound is at most
  `48 ‖D²Δ⁻¹‖ Cmean (1 + Cparent) D^(b+2) λ^(-5/2)`.

## Relations

The identity `div((v·∇)v) = tr((∇v)²)` is `TorusEuler.divergence_advection_eq_trace_square`
(`Euler.Torus.Fourier.CutoffResidual`). The operator `D² Δ⁻¹` on the Hölder space of the torus
is `TorusEuler.pressureHessianMultiplier`, and
`TorusEuler.pressureHessianMultiplier_eq_of_periodicPoisson` identifies it with the Hessian of a
periodic solution of the Poisson equation (`Euler.Torus.Fourier.PressureHessianMultiplier`). The
trace of a matrix as a bounded functional, `TorusEuler.pressureTraceCLM`, and the product of two
Hölder fields of matrices, `TorusEuler.halfHolderGradientProduct`, are those of that module. The
Hölder classes on `ℝ³` are `TorusEuler.SpatialHolderHalf`, with representatives on the torus
from `TorusEuler.exists_halfHolder_of_spatialHolderHalf_zero`. The slab bound and the rate lemma
are used by `Euler.Torus.Hierarchy.PhysicalPressureBounds`, which applies them to the sum of
the mean corrections of an expansion, and by `Euler.Torus.Induction.StagePressureBounds`.

## What stays open

The linearized momentum equation, the divergence-free conditions and the three size bounds are
hypotheses. `Euler.Torus.Hierarchy.PhysicalPressureBounds` derives them for the mean of an
expansion. The statements are about any fields that satisfy the equation, not only about the
mean that the endpoint problem selects. The constant contains the operator norm of `D² Δ⁻¹` on
`C^{0,1/2}`, which is not computed.
-/

@[expose] public section

open Set UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)
local notation "Gradient" => (Vec3 →L[ℝ] Vec3)

private theorem contDiff_one_crossAdvection {F G : Vec3 → Vec3}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) :
    ContDiff ℝ 1 (fun x => fderiv ℝ F x (G x)) :=
  (hF.fderiv_right (m := 1) (by norm_num)).clm_apply (hG.of_le (by norm_num))

/-- The divergence of the two linearized advection terms is twice the mixed gradient trace.

For divergence-free fields `U` and `V` of class `C²` on `ℝ³` and every point `x`,
`div((U·∇)V + (V·∇)U)(x) = 2 tr(∇U(x) ∇V(x))`. This is the nonlinear term of the Poisson
equation for the pressure of the linearized Euler equation. The proof applies
`divergence_advection_eq_trace_square`, the identity `div((v·∇)v) = tr((∇v)²)`, to `U + V`, to
`U` and to `V`, and subtracts. -/
theorem divergence_linearizedAdvection_eq_two_trace {U V : Vec3 → Vec3}
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hUdiv : ∀ x, divergence U x = 0) (hVdiv : ∀ x, divergence V x = 0) (x : Vec3) :
    divergence ((fun y => fderiv ℝ V y (U y)) + (fun y => fderiv ℝ U y (V y))) x =
      2 * LinearMap.trace ℝ Vec3 ((fderiv ℝ U x).comp (fderiv ℝ V x)).toLinearMap := by
  let A := fun y => fderiv ℝ U y (U y)
  let B := fun y => fderiv ℝ V y (V y)
  let C := (fun y => fderiv ℝ V y (U y)) + (fun y => fderiv ℝ U y (V y))
  let DU := fderiv ℝ U x
  let DV := fderiv ℝ V x
  have hUg := hU.differentiable (by norm_num)
  have hVg := hV.differentiable (by norm_num)
  have hA : ContDiff ℝ 1 A := contDiff_one_crossAdvection hU hU
  have hB : ContDiff ℝ 1 B := contDiff_one_crossAdvection hV hV
  have hC : ContDiff ℝ 1 C := (contDiff_one_crossAdvection hV hU).add (contDiff_one_crossAdvection hU hV)
  have hdiv (y : Vec3) : divergence (U + V) y = 0 := by
    rw [divergence_add (hUg y) (hVg y), hUdiv, hVdiv, add_zero]
  -- the advection of `U + V` is the advection of `U`, that of `V`, and the two mixed terms `C`
  have hpolarize : (fun y => fderiv ℝ (U + V) y ((U + V) y)) = (A + B) + C := by
    funext y
    rw [fderiv_add (hUg y) (hVg y)]
    simp only [A, B, C, Pi.add_apply, _root_.add_apply, map_add]
    abel
  have htotal := divergence_advection_eq_trace_square (show ContDiff ℝ 2 (U + V) from hU.add hV) hdiv x
  rw [hpolarize, divergence_add
    (show DifferentiableAt ℝ (A + B) x from (hA.differentiable (by simp) x).add (hB.differentiable (by simp) x))
    (hC.differentiable (by simp) x), divergence_add (hA.differentiable (by simp) x)
      (hB.differentiable (by simp) x), fderiv_add (hUg x) (hVg x)] at htotal
  -- the trace of the square of `∇U + ∇V`, expanded with `tr(∇U ∇V) = tr(∇V ∇U)`
  have htrace : LinearMap.trace ℝ Vec3 ((DU + DV).comp (DU + DV)).toLinearMap =
      LinearMap.trace ℝ Vec3 (DU.comp DU).toLinearMap +
        LinearMap.trace ℝ Vec3 (DV.comp DV).toLinearMap +
        2 * LinearMap.trace ℝ Vec3 (DU.comp DV).toLinearMap := by
    change LinearMap.trace ℝ Vec3 ((DU.toLinearMap + DV.toLinearMap).comp
      (DU.toLinearMap + DV.toLinearMap)) =
        LinearMap.trace ℝ Vec3 (DU.toLinearMap.comp DU.toLinearMap) +
        LinearMap.trace ℝ Vec3 (DV.toLinearMap.comp DV.toLinearMap) +
        2 * LinearMap.trace ℝ Vec3 (DU.toLinearMap.comp DV.toLinearMap)
    simp only [LinearMap.add_comp, LinearMap.comp_add, map_add]
    rw [LinearMap.trace_comp_comm' DU.toLinearMap DV.toLinearMap]
    ring
  -- subtract the identities for `U` and for `V` from the identity for `U + V`
  change divergence A x + divergence B x + divergence C x =
    LinearMap.trace ℝ Vec3 ((DU + DV).comp (DU + DV)).toLinearMap at htotal
  change divergence C x = 2 * LinearMap.trace ℝ Vec3 (DU.comp DV).toLinearMap
  rw [htrace, divergence_advection_eq_trace_square hU hUdiv x,
      divergence_advection_eq_trace_square hV hVdiv x] at htotal
  linarith only [htotal]

/-- The exact Poisson equation for the mean pressure, obtained by taking the
spatial divergence of the Eulerian linearized momentum equation. -/
theorem divergence_gradient_meanPressure_of_linearizedMomentum
    {U V W f : Vec3 → Vec3} {q : Vec3 → ℝ}
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V) (hW : Differentiable ℝ W) (hq : ContDiff ℝ 2 q)
    (hUdiv : ∀ x, divergence U x = 0) (hVdiv : ∀ x, divergence V x = 0)
    (hWdiv : ∀ x, divergence W x = 0)
    (hMom : ∀ x, W x + fderiv ℝ V x (U x) + fderiv ℝ U x (V x) + gradient q x = f x)
    (x : Vec3) :
    divergence (gradient q) x = divergence f x -
      2 * LinearMap.trace ℝ Vec3 ((fderiv ℝ U x).comp (fderiv ℝ V x)).toLinearMap := by
  let A := (fun y => fderiv ℝ V y (U y)) + (fun y => fderiv ℝ U y (V y))
  have hA : ContDiff ℝ 1 A := (contDiff_one_crossAdvection hV hU).add (contDiff_one_crossAdvection hU hV)
  have hG : ContDiff ℝ 1 (gradient q) := (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp
    (hq.fderiv_right (m := 1) (by norm_num))
  have hEq : W + A + gradient q = f := by
    funext y
    change W y + (fderiv ℝ V y (U y) + fderiv ℝ U y (V y)) + gradient q y = f y
    exact (by rw [← add_assoc]; exact hMom y)
  have hd := congrArg (fun F : Vec3 → Vec3 => divergence F x) hEq
  rw [divergence_add ((hW x).add (hA.differentiable (by simp) x))
      (hG.differentiable (by simp) x), divergence_add (hW x) (hA.differentiable (by simp) x),
    hWdiv x, zero_add, show divergence A x = 2 * LinearMap.trace ℝ Vec3
      ((fderiv ℝ U x).comp (fderiv ℝ V x)).toLinearMap from
      divergence_linearizedAdvection_eq_two_trace hU hV hUdiv hVdiv x] at hd
  linarith only [hd]

/-- The Eulerian mean pressure Poisson equation holds on the whole closed slab,
with the time derivative taken within the slab.

Let `T > 0`. Let `U` and `V` be of class `C²` on `[0, T] × ℝ³` and divergence free at every time
of `[0, T]`, let `q t` be of class `C²`, and let
`∂ₜV + (U·∇)V + (V·∇)U + ∇q = f` hold at every point and every time of `[0, T]`, with the time
derivative taken within `[0, T]`. Then `Δ(q t) = div(f t) − 2 tr(∇(U t) ∇(V t))` at every point
and every time of `[0, T]`, both ends included. `meanPressureHessian_closedSlab_bound` uses this
equation. The proof is `divergence_gradient_meanPressure_of_linearizedMomentum` at a fixed
time, with the fact that the time derivative of a divergence-free field is divergence free. -/
theorem meanPressure_poisson_closedSlab {T : ℝ} (hT : 0 < T)
    {U V f : Velocity} {q : Pressure}
    (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hV : ContDiffOn ℝ 2 (Function.uncurry V) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hq : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (q t))
    (hUdiv : ∀ t ∈ Icc 0 T, ∀ x, divergence (U t) x = 0)
    (hVdiv : ∀ t ∈ Icc 0 T, ∀ x, divergence (V t) x = 0)
    (hMom : ∀ t ∈ Icc 0 T, ∀ x,
      derivWithin (fun r => V r x) (Icc 0 T) t + fderiv ℝ (V t) x (U t x) +
        fderiv ℝ (U t) x (V t x) + gradient (q t) x = f t x) :
    ∀ t ∈ Icc 0 T, ∀ x,
      divergence (gradient (q t)) x = divergence (f t) x -
        2 * LinearMap.trace ℝ Vec3 ((fderiv ℝ (U t) x).comp (fderiv ℝ (V t) x)).toLinearMap := by
  intro t ht x
  exact divergence_gradient_meanPressure_of_linearizedMomentum
    (contDiff_spatialSlice hU ht) (contDiff_spatialSlice hV ht)
    (fun y => (hasFDerivAt_slabVelocityTimeDerivative hT ht hV y).differentiableAt)
    (hq t ht) (hUdiv t ht) (hVdiv t ht) (divergence_slabVelocityTimeDerivative hT ht hV hVdiv)
    (hMom t ht) x



section Source

variable {X : Type*} [MetricSpace X]

/-- The scalar mean-pressure source from the two velocity gradients and the forcing gradient:
the Hölder function `tr(Df) − 2 tr(DU DV)` of three Hölder fields of matrices. With `DU = ∇U`,
`DV = ∇V` and `Df = ∇f` it is the right side `div f − 2 tr(∇U ∇V)` of the Poisson equation for
the mean pressure, in the form to which the multiplier `D² Δ⁻¹` is applied. -/
def meanPressurePoissonSource (DU DV Df : HalfHolder X (Vec3 →L[ℝ] Vec3)) : HalfHolder X ℝ :=
  HalfHolder.map pressureTraceCLM Df -
    (2 : ℝ) • HalfHolder.map pressureTraceCLM (halfHolderGradientProduct DU DV)

/-- The source is the forcing divergence minus twice the contracted velocity gradients. -/
theorem meanPressurePoissonSource_eval (DU DV Df : HalfHolder X (Vec3 →L[ℝ] Vec3)) (x : X) :
    HalfHolder.eval x (meanPressurePoissonSource DU DV Df) =
      LinearMap.trace ℝ Vec3 (HalfHolder.eval x Df).toLinearMap -
        2 * LinearMap.trace ℝ Vec3 ((HalfHolder.eval x DU).comp (HalfHolder.eval x DV)).toLinearMap := by
  simp only [meanPressurePoissonSource, map_sub, map_smul, HalfHolder.eval_map,
    eval_halfHolderGradientProduct, ContinuousLinearMap.mul_def, pressureTraceCLM_apply, smul_eq_mul]

/-- The trace and composition estimates preserve the half-Hölder source with explicit factors. -/
theorem norm_meanPressurePoissonSource_le (DU DV Df : HalfHolder X (Vec3 →L[ℝ] Vec3)) :
    ‖meanPressurePoissonSource DU DV Df‖ ≤ 3 * ‖Df‖ + 12 * ‖DU‖ * ‖DV‖ := by
  have hTrace (D : HalfHolder X VelocityGradient) : ‖HalfHolder.map pressureTraceCLM D‖ ≤ 3 * ‖D‖ :=
    (HalfHolder.map pressureTraceCLM).le_of_opNorm_le
      ((HalfHolder.norm_map_le pressureTraceCLM).trans norm_pressureTraceCLM_le) D
  unfold meanPressurePoissonSource
  refine (norm_sub_le _ _).trans (add_le_add (hTrace Df) ?_)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * ‖HalfHolder.map pressureTraceCLM (halfHolderGradientProduct DU DV)‖ ≤
        2 * (3 * (2 * ‖DU‖ * ‖DV‖)) := by
      exact mul_le_mul_of_nonneg_left ((hTrace _).trans
        (mul_le_mul_of_nonneg_left (norm_halfHolderGradientProduct_le DU DV) (by norm_num))) (by norm_num)
    _ = 12 * ‖DU‖ * ‖DV‖ := by ring


end Source

private theorem spatialHolderHalfSeminorm_zero_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Vec3 → E} (hf : SpatialHolderHalf 0 f) :
    0 ≤ spatialHolderHalfSeminorm f := by
  have h := le_ciSup ((spatialHolderHalf_zero_iff f).mp hf).2.2 ((0 : Vec3), (0 : Vec3))
  have hz : spatialHolderHalfQuotient f (0, 0) = 0 := by simp [spatialHolderHalfQuotient]
  rw [hz] at h
  exact h

private theorem spatialHolderHalfNorm_zero_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Vec3 → E} (hf : SpatialHolderHalf 0 f) :
    0 ≤ spatialHolderHalfNorm 0 f := by
  rw [spatialHolderHalfNorm_zero_eq]
  exact add_nonneg ((norm_nonneg (f 0)).trans
    (norm_le_spatialSupNorm ((spatialHolderHalf_zero_iff f).mp hf).2.1 0))
    (spatialHolderHalfSeminorm_zero_nonneg hf)

set_option maxHeartbeats 1000000 in
/-- The Hessian of the actual periodic mean pressure has a half-Hölder bound
in the lift norms of the parent gradient, mean gradient, and force gradient.

Let `q` be smooth and periodic on `ℝ³`, let `DU`, `DV`, `Df` be periodic `C^{0,1/2}` fields of
matrices, and let `Δq = tr(Df) − 2 tr(DU DV)` at every point. Then the Hessian of `q` is of
the same Hölder class, and its `C^{0,1/2}` norm is at most `48 ‖pressureHessianMultiplier‖` times
`‖Df‖ + ‖DU‖ ‖DV‖`, with the `C^{0,1/2}` norms of the three fields on `ℝ³`. This is how the
proof of Lemma 5.9 of the paper uses the boundedness of `D² Δ⁻¹` on `C^{0,1/2}`, and
`meanPressureHessian_closedSlab_bound` applies it at each time. The proof moves the three
fields and the Hessian to Hölder fields on the torus, identifies the Hessian with the
multiplier applied to `meanPressurePoissonSource`, and uses the bound of that source. The
factor `48` collects the constants of the source bound and of the passage between the norms on
`ℝ³` and on the torus. -/
theorem meanPressureHessian_halfHolder_of_periodicPoisson
    {DU DV Df : Vec3 → Gradient} {q : Vec3 → ℝ}
    (hq : ContDiff ℝ ∞ q) (hqper : SpatiallyPeriodic q)
    (hUper : SpatiallyPeriodic DU) (hVper : SpatiallyPeriodic DV) (hfper : SpatiallyPeriodic Df)
    (hU : SpatialHolderHalf 0 DU) (hV : SpatialHolderHalf 0 DV) (hf : SpatialHolderHalf 0 Df)
    (hPoisson : ∀ x, divergence (gradient q) x = LinearMap.trace ℝ Vec3 (Df x).toLinearMap -
      2 * LinearMap.trace ℝ Vec3 ((DU x).comp (DV x)).toLinearMap) :
    SpatialHolderHalf 0 (fderiv ℝ (gradient q)) ∧
      spatialHolderHalfNorm 0 (fderiv ℝ (gradient q)) ≤
        (48 * ‖pressureHessianMultiplier‖) * (spatialHolderHalfNorm 0 Df +
          spatialHolderHalfNorm 0 DU * spatialHolderHalfNorm 0 DV) := by
  -- Hölder fields on the torus for the three matrix fields, for `q` and for its Hessian
  obtain ⟨U, hUrep, hUnorm⟩ := exists_halfHolder_of_spatialHolderHalf_zero hUper hU
  obtain ⟨V, hVrep, hVnorm⟩ := exists_halfHolder_of_spatialHolderHalf_zero hVper hV
  obtain ⟨f, hfrep, hfnorm⟩ := exists_halfHolder_of_spatialHolderHalf_zero hfper hf
  obtain ⟨qT, hqrep⟩ := hqper.exists_continuousTorusFunction hq.continuous
  have hG : ContDiff ℝ ∞ (gradient q) := (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp
    (hq.fderiv_right (m := ∞) (by simp))
  have hDq : ContDiff ℝ ∞ (fderiv ℝ (gradient q)) := hG.fderiv_right (m := ∞) (by simp)
  have hHper : SpatiallyPeriodic (fderiv ℝ (gradient q)) :=
    (hqper.gradient (hq.differentiable (by simp))).fderiv (hG.differentiable (by simp))
  obtain ⟨H, hHrep, _⟩ := exists_halfHolder_of_spatialHolderHalf_zero hHper
    (spatialHolderHalf_of_contDiff_periodic hDq hHper 0)
  -- the source of the Poisson equation on the torus; the multiplier sends it to the Hessian
  let F := meanPressurePoissonSource U V f
  have hFrep (x : Vec3) : HalfHolder.eval (toUnitTorus x) F = divergence (gradient q) x := by
    rw [meanPressurePoissonSource_eval, hUrep, hVrep, hfrep, hPoisson]
  have hH : pressureHessianMultiplier F = H := pressureHessianMultiplier_eq_of_periodicPoisson F H
    (hq.of_le (by simp)) hqper qT hqrep hHrep hFrep
  have h0 := spatialHolderHalf_zero_of_halfHolder H
  rw [funext hHrep] at h0
  refine ⟨h0.1, ?_⟩
  -- the bound: norms on the torus against norms on `ℝ³` (factor `√2`), then the source bound
  let A := spatialHolderHalfNorm 0 DU
  let B := spatialHolderHalfNorm 0 DV
  let C := spatialHolderHalfNorm 0 Df
  let M := ‖pressureHessianMultiplier‖
  have hA : 0 ≤ A := spatialHolderHalfNorm_zero_nonneg hU
  have hB : 0 ≤ B := spatialHolderHalfNorm_zero_nonneg hV
  have hC : 0 ≤ C := spatialHolderHalfNorm_zero_nonneg hf
  have hM : 0 ≤ M := norm_nonneg pressureHessianMultiplier
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsqrt₂ : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hUpper : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  change ‖U‖ ≤ Real.sqrt 2 * A at hUnorm
  change ‖V‖ ≤ Real.sqrt 2 * B at hVnorm
  change ‖f‖ ≤ Real.sqrt 2 * C at hfnorm
  have hUV : ‖U‖ * ‖V‖ ≤ 2 * (A * B) := by
    calc
      _ ≤ (Real.sqrt 2 * A) * (Real.sqrt 2 * B) :=
        mul_le_mul hUnorm hVnorm (norm_nonneg V) (mul_nonneg hsqrt hA)
      _ = (Real.sqrt 2)^2 * (A * B) := by ring
      _ = _ := by rw [hsqrt₂]
  have hfn : ‖f‖ ≤ 2 * C := hfnorm.trans
    (mul_le_mul_of_nonneg_right hUpper hC)
  have hForce : ‖F‖ ≤ 24 * (C + A * B) := by
    refine (norm_meanPressurePoissonSource_le U V f).trans ?_
    nlinarith only [hfn, hUV, hC]
  calc
    _ ≤ 2 * ‖H‖ := h0.2
    _ ≤ 2 * (M * ‖F‖) := by
      rw [← hH]
      exact mul_le_mul_of_nonneg_left (norm_pressureHessianMultiplier_apply_le F) (by norm_num)
    _ ≤ 2 * (M * (24 * (C + A * B))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hForce hM) (by norm_num)
    _ = _ := by dsimp only [M, C, A, B]; ring


/-- The actual mean pressure Hessian on the closed slab has its uniform
spatial Hölder bound and its supremum bound from the linearized momentum.

Let `T > 0`. Let `U`, `V` be of class `C²` on `[0, T] × ℝ³`, periodic and divergence free at each
time of `[0, T]`, let `q t` be smooth and periodic, let `f t` be periodic, and let
`∂ₜV + (U·∇)V + (V·∇)U + ∇q = f` hold on `[0, T]`, with the time derivative taken within `[0, T]`.
Assume that at every time of `[0, T]` the `C^{0,1/2}` norm of `∇(U t)` is at most `MU` and the
`C^{1,1/2}` norms of `V t` and of `f t` are at most `MV` and `Mf`. Put
`K = 48 ‖pressureHessianMultiplier‖ (Mf + MU MV)`. Then at every time of `[0, T]` the Hessian of
`q t` is of class `C^{0,1/2}` with norm at most `K`, and the suprema over `[0, T]` of its
`C^{0,1/2}` norm and of its supremum norm are at most `K`. This is the bound for the Hessian of
the sum of the mean pressures in the proof of Lemma 5.9 of the paper;
`Euler.Torus.Hierarchy.PhysicalPressureBounds` applies it with `V` the sum of the mean
corrections. The proof combines `meanPressure_poisson_closedSlab` with
`meanPressureHessian_halfHolder_of_periodicPoisson` at each time. -/
theorem meanPressureHessian_closedSlab_bound {T MU MV Mf : ℝ} (hT : 0 < T)
    {U V f : Velocity} {q : Pressure}
    (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hV : ContDiffOn ℝ 2 (Function.uncurry V) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hq : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (q t)) (hqper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (q t))
    (hUper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) (hVper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (V t))
    (hfper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (f t))
    (hUdiv : ∀ t ∈ Icc 0 T, ∀ x, divergence (U t) x = 0)
    (hVdiv : ∀ t ∈ Icc 0 T, ∀ x, divergence (V t) x = 0)
    (hMom : ∀ t ∈ Icc 0 T, ∀ x,
      derivWithin (fun r => V r x) (Icc 0 T) t + fderiv ℝ (V t) x (U t x) +
        fderiv ℝ (U t) x (V t x) + gradient (q t) x = f t x)
    (hUsize : ∀ t ∈ Icc 0 T, SpatialHolderHalf 0 (fderiv ℝ (U t)) ∧
      spatialHolderHalfNorm 0 (fderiv ℝ (U t)) ≤ MU)
    (hVsize : ∀ t ∈ Icc 0 T, SpatialHolderHalf 1 (V t) ∧ spatialHolderHalfNorm 1 (V t) ≤ MV)
    (hfsize : ∀ t ∈ Icc 0 T, SpatialHolderHalf 1 (f t) ∧ spatialHolderHalfNorm 1 (f t) ≤ Mf) :
    let H := fun t => fderiv ℝ (gradient (q t))
    let I := {t : ℝ // t ∈ Icc 0 T}
    let K := (48 * ‖pressureHessianMultiplier‖) * (Mf + MU * MV)
    (∀ t ∈ Icc 0 T, SpatialHolderHalf 0 (H t) ∧ spatialHolderHalfNorm 0 (H t) ≤ K) ∧
      (⨆ t : I, spatialHolderHalfNorm 0 (H t)) ≤ K ∧
      (⨆ t : I, spatialSupNorm (H t)) ≤ K := by
  intro H I K
  have hBound (t : ℝ) (ht : t ∈ Icc 0 T) :
      SpatialHolderHalf 0 (H t) ∧ spatialHolderHalfNorm 0 (H t) ≤ K := by
    have hU' := hUsize t ht
    have hV' := spatialHolderHalf_fderiv_zero (hVsize t ht).1
    have hf' := spatialHolderHalf_fderiv_zero (hfsize t ht).1
    have hUdiff := (contDiff_spatialSlice hU ht).differentiable (by norm_num)
    have hVdiff := (contDiff_spatialSlice hV ht).differentiable (by norm_num)
    have hfdiff := (hfsize t ht).1.1.differentiable (by simp)
    have hΔ (x : Vec3) : divergence (gradient (q t)) x =
        LinearMap.trace ℝ Vec3 (fderiv ℝ (f t) x).toLinearMap -
          2 * LinearMap.trace ℝ Vec3 ((fderiv ℝ (U t) x).comp (fderiv ℝ (V t) x)).toLinearMap := by
      rw [← divergence_eq_trace_fderiv]
      exact meanPressure_poisson_closedSlab hT hU hV (fun r hr => (hq r hr).of_le (by simp))
        hUdiv hVdiv hMom t ht x
    obtain ⟨hh, hnorm⟩ := meanPressureHessian_halfHolder_of_periodicPoisson (hq t ht) (hqper t ht)
      ((hUper t ht).fderiv hUdiff) ((hVper t ht).fderiv hVdiff) ((hfper t ht).fderiv hfdiff)
      hU'.1 hV'.1 hf'.1 hΔ
    have hMU : 0 ≤ MU := (spatialHolderHalfNorm_zero_nonneg hU'.1).trans hU'.2
    have hp : spatialHolderHalfNorm 0 (fderiv ℝ (U t)) * spatialHolderHalfNorm 0 (fderiv ℝ (V t))
        ≤ MU * MV := mul_le_mul hU'.2 (hV'.2.trans (hVsize t ht).2)
          (spatialHolderHalfNorm_zero_nonneg hV'.1) hMU
    exact ⟨hh, hnorm.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hf'.2.trans (hfsize t ht).2) hp) (by positivity))⟩
  have : Nonempty I := ⟨⟨0, le_rfl, hT.le⟩⟩
  refine ⟨hBound, ciSup_le fun t => (hBound t t.property).2, ciSup_le fun t => ?_⟩
  have he := (hBound t t.property).1
  refine le_trans ?_ (hBound t t.property).2
  rw [spatialHolderHalfNorm_zero_eq]
  exact le_add_of_nonneg_right (spatialHolderHalfSeminorm_zero_nonneg he)


/-- The source and mean velocity rate in the proof of Lemma 5.9 gives the same
frequency decay for the pressure Hessian after absorbing the parent factor.

Let `D ≥ 1`, let `frequency > 0`, and let `Cparent`, `Cmean`, `MV` be nonnegative. If
`MU ≤ Cparent * D ^ 2` and `MV`, `Mf` are at most `Cmean * D ^ b * frequency ^ (-5 / 2)`, then the
bound `48 ‖pressureHessianMultiplier‖ (Mf + MU MV)` of `meanPressureHessian_closedSlab_bound` is
at most `48 ‖pressureHessianMultiplier‖ Cmean (1 + Cparent) D ^ (b + 2) frequency ^ (-5 / 2)`.
These are the sizes of the paper: `‖∇U‖ ≤ C 𝖣²` in `C^{0,1/2}`, and the source and the mean of
size `𝖣^C λ^(-5/2)` in `C^{1,1/2}`. `Euler.Torus.Induction.StagePressureBounds` uses the result
for the pressure budget of a stage. The proof is a direct estimate of real numbers. -/
theorem meanPressureHessian_rate_absorption {D frequency MU MV Mf Cparent Cmean : ℝ} {b : ℕ}
    (hD : 1 ≤ D) (hfrequency : 0 < frequency) (hCparent : 0 ≤ Cparent) (hCmean : 0 ≤ Cmean)
    (hMV₀ : 0 ≤ MV) (hMU : MU ≤ Cparent * D ^ 2)
    (hMV : MV ≤ Cmean * D ^ b * frequency ^ (-5 / 2 : ℝ))
    (hMf : Mf ≤ Cmean * D ^ b * frequency ^ (-5 / 2 : ℝ)) :
    (48 * ‖pressureHessianMultiplier‖) * (Mf + MU * MV) ≤
      (48 * ‖pressureHessianMultiplier‖ * Cmean * (1 + Cparent)) * D^(b + 2) * frequency ^ (-5 / 2 : ℝ) := by
  let m := Cmean * D^b * frequency ^ (-5 / 2 : ℝ)
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hparent : 0 ≤ Cparent * D^2 := by positivity
  have hpow : 1 ≤ D^2 := one_le_pow₀ hD
  calc
    _ ≤ (48 * ‖pressureHessianMultiplier‖) * (m + (Cparent * D^2) * m) :=
      mul_le_mul_of_nonneg_left (add_le_add hMf (mul_le_mul hMU hMV hMV₀ hparent)) (by positivity)
    _ ≤ (48 * ‖pressureHessianMultiplier‖) * (D^2 * m + (Cparent * D^2) * m) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left hm hpow) le_rfl) (by positivity)
    _ = _ := by dsimp only [m]; rw [pow_add]; ring

end

end TorusEuler
