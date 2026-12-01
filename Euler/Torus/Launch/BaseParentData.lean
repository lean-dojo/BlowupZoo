/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/BaseParentData.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Affine.WaveCurl
public import Euler.Torus.Endpoint.PeriodicLerayL2
public import Euler.Torus.Flow.TorusLabelFlow
public import Euler.Torus.Flow.WaveDivergence
public import Euler.Torus.Launch.ActivationProfiles
public import Euler.Torus.Launch.StationaryShear
public import Euler.Torus.Phase.WaveProfile
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Trace

/-!
# The stationary shear as the first parent: its modes, its flow, its pressure and its residual

The stationary shear `U₀(x) = sin(2π x₁) (e₀ + s e₂)` is explicit, and we compute what the induction
asks of its first parent: the two Fourier modes, the flow `a + t U₀(a)`, the zero pressure and the
zero residual. `TorusEuler.stationaryShearFlow_jacobian_norms` bounds the Jacobian of the flow and
of its inverse by `1 + 4π` for `|s| ≤ 1` and `t ∈ [0, 1]`. `TorusEuler.stationaryShear_base_T1`
collects smoothness, periodicity, oddness, zero divergence and the frequency band `‖k‖ ≤ 2 λ₀^5`.
`Euler.Torus.Induction.StageConstruction` assembles the first stage of the induction from them.

## Motivation

Does the stationary shear `U₀` of (6.1) have the properties that the induction asks of a parent?
Theorem 7.1 of the paper starts from `U₀` with the properties (T1) to (T3) at the index zero, and
the first lines of its proof (Subsection 7.2) check them: `U₀` has the Fourier modes `±e₂` only,
its pressure and its residual vanish, and by (6.2) its deformation and the inverse have norm at
most `1 + 4π` on `[0, S₀] = [0, 1]`. This module proves these facts. They make the shear the
field `U₀` from which the sequence of approximate solutions in the proof of Theorem 1.1 starts.

## The idea

Everything is explicit. Lean numbers the coordinates from zero, so the shear is
`U₀(x) = sin(2π x₁) (e₀ + s e₂)`. Its complexification is the sum of the two modes `e^{±2πi x₁}`
with the coefficients `±(1/2i) (e₀ + s e₂)`. The Fourier coefficients of a finite sum of modes
are its coefficients, and both modes have length one, which is at most the cutoff `2 λ₀^5` when
`λ₀ ≥ 1`. The flow is `X₀(t, a) = a + t U₀(a)`, because a particle keeps its coordinate `a₁` and
`U₀` depends on that coordinate only. The inverse of the flow map at time `t` is the flow map at
time `-t`. So the Jacobian and the inverse Jacobian are `Id ± t cos(2π a₁) B_s`, the two formulas
of (6.2), and `‖B_s‖ ≤ 4π` bounds both by `1 + 4π` for `0 ≤ t ≤ 1` and `|s| ≤ 1`. The gradient of
`U₀` is `cos(2π x₁) B_s` and `B_s² = 0`, so `tr((∇U₀)²) = 0`: the pressure of mean zero with
`Δp = -tr((∇U₀)²)` is zero. With zero pressure the residual `∂ₜU₀ + (U₀·∇)U₀ + ∇p` vanishes,
since `(U₀·∇)U₀ = 0`.

## Main results

All statements hold for every real parameter `s` of the shear unless a bound on `s` is named.

* **definition** `TorusEuler.stationaryShearComplexTorus`: the field on the torus that is the
  sum of the two modes `e^{±2πi x₁}` with the coefficients `±(1/2i) (e₀ + s e₂)`.
* **one example** `TorusEuler.stationaryShearComplexTorus_lift` and
  `TorusEuler.stationaryShear_mFourierCoeff_ne_zero_iff`: on the lift this field is the
  complexified shear, and its Fourier coefficient at `k ∈ ℤ³` is nonzero exactly for
  `k = ±(0, 1, 0)`.
* **one example** `TorusEuler.stationaryShear_isLabelFlowOn`: `X r t a = a + (t - r) U₀(a)` is a
  two-time flow of the shear on every set of times.
* **one example** `TorusEuler.stationaryShearFlow_jacobians_eq` and
  `TorusEuler.stationaryShearFlow_jacobian_norms`: the Jacobian of the flow and the Jacobian of
  the inverse flow are `Id ± t cos(2π a₁) B_s`, and for `|s| ≤ 1` and `t ∈ [0, 1]` both have norm
  at most `1 + 4π`.
* **one example** `TorusEuler.stationaryShear_normalized_pressure` and
  `TorusEuler.stationaryShear_closed_residual`: the zero pressure has mean zero and solves
  `Δp = -tr((∇U₀)²)`, and with it the residual of the shear vanishes at every point, with the
  time derivative taken within `[0, 1]`.
* **one example** `TorusEuler.stationaryShear_base_T1`: property (T1) at the index zero. For
  `λ₀ ≥ 1` the shear is smooth on `[0, 1] × ℝ³`, periodic, odd and divergence free, and its
  Fourier coefficients vanish outside the band `‖k‖ ≤ 2 λ₀^5`.

## Relations

The shear, its gradient `B_s` and its explicit flow are defined in
`Euler.Torus.Launch.StationaryShear`, with `stationaryShear_advection`,
`stationaryShearGradient_sq`, `norm_stationaryShearGradient_le` and
`isEulerSolution_stationaryShear`, which this module uses. The finite Fourier sums and the band
of frequencies are `finiteFourierSum` and `frequencyBand` (`Euler.Torus.Fourier.TorusFourier`),
the two-time flow is `IsLabelFlowOn` (`Euler.Torus.Flow.TorusLabelFlow`), and the complexification
is `periodicComplexifyVector` (`Euler.Torus.Endpoint.PeriodicLerayL2`).

`stationaryInductiveEulerStage` (`Euler.Torus.Induction.StageConstruction`) assembles the stage
`U₀` of the induction from `stationaryShear_base_T1`, `stationaryShearComplexTorus_lift`,
`stationaryShearFlow_jacobian_norms`, `stationaryShear_normalized_pressure` and
`stationaryShear_closed_residual`. The flow and the two Jacobians are used again for the first
wave, in `Euler.Torus.Launch.FirstWaveHierarchyInput` and
`Euler.Torus.Launch.FirstWavePrimaryPressureBound`.

## What stays open

The module proves the pieces of (T1) to (T3) for the shear and does not assemble them. The
bounds of (T2) and (T3) in terms of the frequencies, the bound `‖U₀‖ ≤ 2 ≤ λ₀`, and the choice
`s = ε₁` of the parameter are made in `stationaryInductiveEulerStage`, which needs
`1 + 4π ≤ λ₀`. The time interval of the bounds is `[0, 1]`, the interval `[0, S₀]` of the paper.
-/

@[expose] public section

open Filter Set MeasureTheory UnitAddTorus ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

/-- The positive second-coordinate Fourier frequency of the shear. -/
def stationaryShearMode : Fin 3 → ℤ := Pi.single 1 1

private theorem stationaryShearMode_ne_neg : stationaryShearMode ≠ -stationaryShearMode := by
  intro h
  have h₁ := congrFun h 1
  norm_num [stationaryShearMode] at h₁

/-- The direction `e₀ + s e₂` of the shear, as a vector with complex components. -/
def shearFourierDirection (s : ℝ) : ComplexEuclideanVec3 :=
  periodicComplexifyVector
    ((EuclideanSpace.single 0 1 : Vec3) + s • EuclideanSpace.single 2 1)

private theorem shearFourierDirection_ne_zero (s : ℝ) : shearFourierDirection s ≠ 0 := by
  intro h
  have h₀ := congrArg (fun z : ComplexEuclideanVec3 => z 0) h
  norm_num [shearFourierDirection, PiLp.add_apply, PiLp.smul_apply,
    show (0 : Fin 3) ≠ 2 by decide] at h₀

/-- The number `1 / (2i)`, the coefficient of `e^{iz}` in `sin z = (e^{iz} - e^{-iz}) / (2i)`. -/
def shearFourierFactor : ℂ := 1 / (2 * Complex.I)

private theorem shearFourierFactor_ne_zero : shearFourierFactor ≠ 0 :=
  div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)

/-- The two nonzero coefficients of the complexified real shear are the
sine coefficients times the fixed shear direction. -/
def stationaryShearFourierCoeff (s : ℝ) (k : Fin 3 → ℤ) : ComplexEuclideanVec3 := by
  classical
  exact if k = stationaryShearMode then shearFourierFactor • shearFourierDirection s else
    if k = -stationaryShearMode then (-shearFourierFactor) • shearFourierDirection s else 0

/-- The torus field given by the two signed second-coordinate modes: the finite Fourier sum
`(1 / (2i)) (e^{2πi x₁} - e^{-2πi x₁}) (e₀ + s e₂)`, with complex components. It is the shear as
a function on the torus, the form in which the frequency support of a parent is stated. -/
def stationaryShearComplexTorus (s : ℝ) : UnitAddTorus (Fin 3) → ComplexEuclideanVec3 := by
  classical
  exact finiteFourierSum {stationaryShearMode, -stationaryShearMode} (stationaryShearFourierCoeff s)

private theorem fourierMode_shear_signed (x : Vec3) :
    fourierMode stationaryShearMode x =
      Complex.exp (((2 * Real.pi * x 1 : ℝ) : ℂ) * Complex.I) ∧
    fourierMode (-stationaryShearMode) x =
      Complex.exp (-((2 * Real.pi * x 1 : ℝ) : ℂ) * Complex.I) := by
  constructor <;> rw [fourierMode_eq_exp] <;> congr 1 <;>
    simp [stationaryShearMode, Fin.sum_univ_three] <;> ring

private theorem sine_from_signed_modes (z : ℂ) :
    Complex.exp (z * Complex.I) * shearFourierFactor +
      Complex.exp ((-z) * Complex.I) * (-shearFourierFactor) = Complex.sin z := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  unfold shearFourierFactor
  field_simp [Complex.I_ne_zero]
  ring

/-- The two-mode torus field is the complexification of the actual
stationary shear on its Euclidean lift: at the class of a point `x` of `ℝ³` it equals
`sin(2π x₁) (e₀ + s e₂)`. So a statement about the Fourier coefficients of the two-mode field is
a statement about the shear, and the base stage of the induction uses it in this way. The proof
is the identity `sin z = (e^{iz} - e^{-iz}) / (2i)` for the two modes. -/
theorem stationaryShearComplexTorus_lift (s : ℝ) (x : Vec3) :
    stationaryShearComplexTorus s (toUnitTorus x) = periodicComplexifyVector (stationaryShear s x) := by
  classical
  have hnot : stationaryShearMode ∉ ({-stationaryShearMode} : Finset _) := by
    simpa only [Finset.mem_singleton] using stationaryShearMode_ne_neg
  obtain ⟨hp, hm⟩ := fourierMode_shear_signed x
  have hpos : stationaryShearFourierCoeff s stationaryShearMode =
      shearFourierFactor • shearFourierDirection s := by
    rw [stationaryShearFourierCoeff, ite_eq_left rfl]
  have hneg : stationaryShearFourierCoeff s (-stationaryShearMode) =
      (-shearFourierFactor) • shearFourierDirection s := by
    rw [stationaryShearFourierCoeff, ite_eq_right (Ne.symm stationaryShearMode_ne_neg),
      ite_eq_left rfl]
  unfold stationaryShearComplexTorus finiteFourierSum
  rw [Finset.sum_insert hnot, Finset.sum_singleton]
  simp only [hpos, hneg, smul_smul, ← add_smul]
  rw [← fourierMode, ← fourierMode, hp, hm, sine_from_signed_modes, ← Complex.ofReal_sin]
  change ((Real.sin (2 * Real.pi * x 1) : ℝ) : ℂ) • shearFourierDirection s =
    periodicComplexifyVector (Real.sin (2 * Real.pi * x 1) •
      ((EuclideanSpace.single 0 1 : Vec3) + s • EuclideanSpace.single 2 1))
  apply PiLp.ext
  intro i
  simp [shearFourierDirection, PiLp.smul_apply, smul_eq_mul]

/-- The Fourier coefficients of the two-mode field are the coefficients in its definition:
`(1 / (2i)) (e₀ + s e₂)` at the mode `(0, 1, 0)`, the opposite vector at `(0, -1, 0)`, and zero at
every other mode. -/
theorem stationaryShear_mFourierCoeff (s : ℝ) (k : Fin 3 → ℤ) :
    mFourierCoeff (stationaryShearComplexTorus s) k = stationaryShearFourierCoeff s k := by
  classical
  unfold stationaryShearComplexTorus
  rw [mFourierCoeff_finiteFourierSum]
  by_cases hp : k = stationaryShearMode
  · simp [hp]
  by_cases hm : k = -stationaryShearMode
  · simp [hm]
  · simp [hp, hm, stationaryShearFourierCoeff]

/-- The Fourier support is exactly the two signed second-coordinate modes: the coefficient of the
two-mode field at `k ∈ ℤ³` is nonzero if and only if `k = (0, 1, 0)` or `k = (0, -1, 0)`. This is
the statement of §6.1 of the paper that the shear is supported on the modes `±e₂`, and it gives
the frequency bound in `stationaryShear_base_T1`. The proof reads the coefficients off the finite
sum and uses that `1 / (2i)` and the direction `e₀ + s e₂` are not zero. -/
theorem stationaryShear_mFourierCoeff_ne_zero_iff (s : ℝ) (k : Fin 3 → ℤ) :
    mFourierCoeff (stationaryShearComplexTorus s) k ≠ 0 ↔
      k = stationaryShearMode ∨ k = -stationaryShearMode := by
  classical
  rw [stationaryShear_mFourierCoeff]
  by_cases hp : k = stationaryShearMode
  · rw [stationaryShearFourierCoeff, ite_eq_left hp]
    exact iff_of_true (smul_ne_zero shearFourierFactor_ne_zero (shearFourierDirection_ne_zero s))
      (Or.inl hp)
  by_cases hm : k = -stationaryShearMode
  · rw [stationaryShearFourierCoeff, ite_eq_right hp, ite_eq_left hm]
    exact iff_of_true
      (smul_ne_zero (neg_ne_zero.mpr shearFourierFactor_ne_zero) (shearFourierDirection_ne_zero s))
      (Or.inr hm)
  · simp [stationaryShearFourierCoeff, hp, hm]

private theorem norm_latticeVector_stationaryShearMode : ‖latticeVector stationaryShearMode‖ = 1 := by
  have h : latticeVector stationaryShearMode = EuclideanSpace.single 1 (1 : ℝ) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [latticeVector, stationaryShearMode,
      Fin.zero_eta, Fin.mk_one]
  rw [h]
  simp [EuclideanSpace.single, PiLp.norm_single]

/-- The actual explicit shear gives a two-time label flow on the whole
closed slab: for every parameter `s` and every set `J` of times, `X r t a = a + (t - r) U₀(a)` is
the position at time `t` of the particle that is at `a` at time `r`. This is the flow `X₀` of
(6.2). It is the flow of the base stage of the induction and of the parent of the first wave.
The proof differentiates in `t` and uses that `U₀` is constant along each path, because a path
keeps its coordinate `x₁`. -/
theorem stationaryShear_isLabelFlowOn (s : ℝ) (J : Set ℝ) :
    IsLabelFlowOn (fun _ => stationaryShear s) (fun r t => stationaryShearFlow s (t - r)) J where
  initial r _ a := by simp [stationaryShearFlow]
  trajectory r _ a t _ := by
    have h := (hasDerivAt_stationaryShearFlow s (t - r) a).scomp t
      ((hasDerivAt_id t).sub_const r)
    simpa only [Function.comp_def, id_eq, one_smul] using h.hasDerivWithinAt (s := J)

/-- The explicit flow of the shear commutes with the integer translations of the label:
`X₀(t, a + n) = X₀(t, a) + n` for `n ∈ ℤ³`. -/
theorem stationaryShearFlow_lattice_equiv (s t : ℝ) (n : Fin 3 → ℤ) (a : Vec3) :
    stationaryShearFlow s t (a + latticeVector n) =
      stationaryShearFlow s t a + latticeVector n := by
  simp only [stationaryShearFlow, spatiallyPeriodic_stationaryShear s n a]
  abel

/-- The Jacobian of the inverse flow at the particle and the forward label
Jacobian are the two explicit maps in (6.2): with `c = t cos(2π a₁)`, the Jacobian of `X₀(t, ·)`
at `a` is `Id + c B_s`, and the Jacobian of the inverse map at the point `X₀(t, a)` is
`Id - c B_s`, for all real `s` and `t` and all labels `a`. The first wave takes its wave vector
`κ = (DₐX₀)⁻ᵀ k` from the second formula. The proof: the inverse of the flow map at time `t` is
the flow map at time `-t`, and a path keeps its coordinate `a₁`, so both formulas are the
derivative of `a ↦ a + t U₀(a)`. -/
theorem stationaryShearFlow_jacobians_eq (s t : ℝ) (a : Vec3) :
    let F := fderiv ℝ (stationaryShearFlow s t) a
    let G := fderiv ℝ (stationaryShearFlow s (-t)) (stationaryShearFlow s t a)
    let c := t * Real.cos (2 * Real.pi * a 1)
    F = ContinuousLinearMap.id ℝ Vec3 + c • stationaryShearGradient s ∧
      G = ContinuousLinearMap.id ℝ Vec3 - c • stationaryShearGradient s := by
  dsimp only
  refine ⟨(hasFDerivAt_stationaryShearFlow s t a).fderiv, ?_⟩
  rw [(hasFDerivAt_stationaryShearFlow s (-t) (stationaryShearFlow s t a)).fderiv,
    stationaryShearFlow_second]
  apply ContinuousLinearMap.ext
  intro y
  change y + ((-t) * Real.cos (2 * Real.pi * a 1)) • (stationaryShearGradient s) y =
    y - (t * Real.cos (2 * Real.pi * a 1)) • (stationaryShearGradient s) y
  rw [sub_eq_add_neg, neg_mul, _root_.neg_smul]

/-- Both actual Jacobians have norm at most `1 + 4π` for `S₀=1`: for `|s| ≤ 1`, every
`t ∈ [0, 1]` and every label, the Jacobian of the flow of the shear and the Jacobian of the
inverse flow have operator norm at most `1 + 4π`. This is the bound for the deformation in (T2)
of Theorem 7.1 at the index zero, as soon as `1 + 4π ≤ λ₀`. It follows from the formulas (6.2)
and from `‖B_s‖ ≤ 4π`. -/
theorem stationaryShearFlow_jacobian_norms {s t : ℝ} (hs : |s| ≤ 1) (ht : t ∈ Icc 0 1)
    (a : Vec3) :
    ‖fderiv ℝ (stationaryShearFlow s t) a‖ ≤ 1 + 4 * Real.pi ∧
      ‖fderiv ℝ (stationaryShearFlow s (-t)) (stationaryShearFlow s t a)‖ ≤ 1 + 4 * Real.pi := by
  obtain ⟨hF, hG⟩ := stationaryShearFlow_jacobians_eq s t a
  let c := t * Real.cos (2 * Real.pi * a 1)
  have hcos : |Real.cos (2 * Real.pi * a 1)| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hc : |c| ≤ 1 := by
    unfold c
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_mul ht.2 hcos (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hD : ‖c • stationaryShearGradient s‖ ≤ 4 * Real.pi := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hc (norm_stationaryShearGradient_le hs) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  rw [hF, hG]
  exact ⟨(norm_add_le _ _).trans (add_le_add norm_id_le hD),
    (norm_sub_le _ _).trans (add_le_add norm_id_le hD)⟩

private theorem stationaryShear_gradient_square (s : ℝ) (x : Vec3) :
    (fderiv ℝ (stationaryShear s) x).comp (fderiv ℝ (stationaryShear s) x) = 0 := by
  rw [(hasFDerivAt_stationaryShear s x).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  have hB : (stationaryShearGradient s) ((stationaryShearGradient s) v) = 0 := by
    simpa only [comp_apply, zero_apply] using DFunLike.congr_fun (stationaryShearGradient_sq s) v
  simp only [comp_apply, smul_apply, map_smul, hB, smul_zero, zero_apply]

/-- Zero pressure is mean-zero and solves the parent's Poisson equation
at every point, since the velocity gradient is square-zero: `Δ0 = -tr((∇U₀)²)`, because
`(∇U₀)² = cos²(2π x₁) B_s² = 0`. So the pressure `p_U` that Subsection 5.1 of the paper attaches
to a parent is zero for the shear, which gives (T3) of Theorem 7.1 at the index zero. -/
theorem stationaryShear_normalized_pressure (s : ℝ) :
    ((∫ _ in centeredCell, (0 : ℝ)) = 0) ∧
      ∀ x, divergence (gradient (fun _ : Vec3 => (0 : ℝ))) x =
        -LinearMap.trace ℝ Vec3
          ((fderiv ℝ (stationaryShear s) x).comp (fderiv ℝ (stationaryShear s) x)).toLinearMap := by
  refine ⟨by simp, fun x => ?_⟩
  simp [stationaryShear_gradient_square, divergence]

/-- The parent's residual vanishes on the closed slab, including its
one-sided derivative at activation: `∂ₜU₀ + (U₀·∇)U₀ + ∇0 = 0` at every point, with the time
derivative taken within `[0, 1]`. This gives the bound for the residual in (T2) of Theorem 7.1
at the index zero. The proof: the shear does not depend on time, and `(U₀·∇)U₀ = 0`. -/
theorem stationaryShear_closed_residual (s t : ℝ) (x : Vec3) :
    derivWithin (fun _ : ℝ => stationaryShear s x) (Icc 0 1) t +
        fderiv ℝ (stationaryShear s) x (stationaryShear s x) +
        gradient (fun _ : Vec3 => (0 : ℝ)) x = 0 := by
  simp [stationaryShear_advection]

/-- (T1) at index zero, using `S₀=1` and `Λ₀ = λ₀^5`: for every `s` and every `λ₀ ≥ 1` the shear
is smooth on `[0, 1] × ℝ³`, periodic, odd and divergence free, and the Fourier coefficients of
its two-mode field vanish at every `k` outside the band `‖k‖ ≤ 2 λ₀^5`. The base stage of the
induction, `stationaryInductiveEulerStage`, takes its regularity and its frequency support from
this theorem. The proof: the two modes of the shear have length one, which is at most
`2 λ₀^5`. -/
theorem stationaryShear_base_T1 {s freq₀ : ℝ} (hfreq₀ : 1 ≤ freq₀) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun _ : ℝ => stationaryShear s))
      (Icc 0 1 ×ˢ (univ : Set Vec3)) ∧
    SpatiallyPeriodic (stationaryShear s) ∧ Function.Odd (stationaryShear s) ∧
    (∀ x, divergence (stationaryShear s) x = 0) ∧
    ∀ k ∉ frequencyBand (2 * freq₀ ^ 5), mFourierCoeff (stationaryShearComplexTorus s) k = 0 := by
  have hEuler := isEulerSolution_stationaryShear s (T := 2) (by norm_num)
  have hband : stationaryShearMode ∈ frequencyBand (2 * freq₀ ^ 5) := by
    rw [mem_frequencyBand, norm_latticeVector_stationaryShearMode]
    have hpow : 1 ≤ freq₀ ^ 5 := one_le_pow₀ hfreq₀
    linarith only [hpow]
  refine ⟨hEuler.smooth_velocity.mono ?_, spatiallyPeriodic_stationaryShear s,
    odd_stationaryShear s, divergence_stationaryShear s, fun k hk => ?_⟩
  · rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨ht.1, ht.2.trans_lt (by norm_num)⟩, hx⟩
  · by_contra hnonzero
    rcases (stationaryShear_mFourierCoeff_ne_zero_iff s k).mp hnonzero with rfl | rfl
    · exact hk hband
    · exact hk ((mem_frequencyBand_neg _ _).mpr hband)

end
end TorusEuler
