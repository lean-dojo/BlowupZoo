/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PressureHessianMultiplier.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.AngularLeraySymbol
public import Euler.Torus.Endpoint.Complexification
public import Euler.Torus.Endpoint.HalfHolderFourierMultiplier
public import Euler.Torus.Endpoint.SmoothSlices
public import Euler.Torus.Fourier.CutoffResidual
public import Euler.Torus.Limit.EulerAdvectionBounds

/-!
# The Hessian of the pressure as a Fourier multiplier, and the pressure bound of (5.56)

On the torus `D²Δ⁻¹`, which multiplies the mode of frequency `k ≠ 0` by `k ⊗ k / |k|²`, is the
bounded operator `TorusEuler.pressureHessianMultiplier` on `C^{0,1/2}`.
`TorusEuler.norm_cutoffPressureHessian_of_residual_le`: if `div v = 0`, `w + (v·∇)v + ∇π = R`,
`div w = 0` and `Δp = -tr((∇u)²)`, then
`‖D²(p - π)‖ ≤ ‖D²Δ⁻¹‖ (6 ‖∇u - ∇v‖ (‖∇u‖ + ‖∇v‖) + 3 ‖∇R‖)`. Here `v`, `p`, `π` are `C²`, `w` is
differentiable, `p - π` is periodic, and the norms are those of `C^{0,1/2}` on the torus.
`Euler.Torus.Induction.TruncatedChildStage` applies it.

## Motivation

How large is the Hessian of the difference between the pressure `p` of the truncated velocity and
the pressure `Π` of the expansion? The proof of Proposition 5.11 of the paper subtracts the two
Poisson equations, `Δ(p - Π) = -tr(∇v_Λ ∇V) - tr(∇u ∇v_Λ) - div R_V`, and uses that the pressure
Hessian multiplier `D²Δ⁻¹`, of order zero, is bounded on `C^{0,1/2}`. This gives the bound for
`‖D²(p - Π)‖_{C^{0,1/2}}` in (5.56), which enters the upper bound (5.57) for the pressure Hessian of
the next parent. That upper bound keeps the endpoint problem of the next step coercive. This module
defines the multiplier, identifies it with the Hessian of an actual periodic solution of the Poisson
equation, and proves the estimate.

## The idea

On the mode of frequency `k ≠ 0` the operator `D²Δ⁻¹` multiplies by the matrix `k ⊗ k / |k|²`, the
projection onto the direction of `k`, and it is zero at `k = 0`. This symbol is even, homogeneous of
degree zero and smooth away from the origin. The multiplier theorem of the folder `Endpoint`
therefore gives a bounded operator on the functions of class `C^{0,1/2}` on the torus. If a periodic
function `p` of class `C²` solves `Δp = f`, integration by parts over the cell shows that the
Fourier coefficients of `∂ᵢ∂ⱼp` are `(2πi kᵢ)(2πi kⱼ)` times those of `p`, which is the symbol
applied to those of `f`. Continuous functions with the same Fourier coefficients are equal, so the
Hessian of `p` is the multiplier applied to `f`. For the pressure difference the source is
`-(tr((∇u)²) - tr((∇V)²)) - div R_V`. The difference of the two traces is `tr((U - V)V + U(U - V))`
with `U = ∇u` and `V = ∇V`, and products are bounded in `C^{0,1/2}`. This gives a bound by
`‖∇u - ∇V‖ (‖∇u‖ + ‖∇V‖)` and `‖∇R_V‖`.

## Main results

* **definition** `TorusEuler.pressureHessianSymbol`: the symbol of `D²Δ⁻¹` at a frequency `ξ ∈ ℝ³`.
  A scalar `s` is sent to `s` times the complexified projection onto the direction of `ξ`; the
  symbol is zero at `ξ = 0`.
* **lemma** `TorusEuler.pressureHessianSymbol_lattice_apply`: for every `k ∈ ℤ³`, the entry `(i, j)`
  of the symbol at `k` is `(2πi kᵢ)(2πi kⱼ)` times the symbol of the inverse Laplacian, also for
  `k = 0`.
* **definition** `TorusEuler.pressureHessianMultiplier`: the bounded linear operator `D²Δ⁻¹` from
  real functions of class `C^{0,1/2}` on the torus to matrix fields of that class.
* **lemma** `TorusEuler.centeredCell_fourier_coordinate_deriv`: for a periodic complex function `f`
  of class `C¹`, the Fourier integral over the cell of `∂ᵢf` at `k` is `2πi kᵢ` times that of `f`.
* **lemma** `TorusEuler.pressureHessianMultiplier_eq_of_periodicPoisson`: if a periodic function of
  class `C²` on `ℝ³` has the Laplacian `f` and the Hessian `H`, both of class `C^{0,1/2}` on the
  torus, then `H` is the multiplier applied to `f`.
* **lemma** `TorusEuler.norm_cutoffPressureHessian_of_periodicPoisson_le`: if moreover `f` is the
  source `TorusEuler.cutoffPressureDifferenceSource U V DR`, then
  `‖H‖ ≤ ‖D²Δ⁻¹‖ (6 ‖U - V‖ (‖U‖ + ‖V‖) + 3 ‖DR‖)` in `C^{0,1/2}`.
* **lemma** `TorusEuler.divergence_gradient_cutoffPressureDifference`: on a spatial slice, if `V` is
  divergence free of class `C²`, `W + (V·∇)V + ∇π = R` with `div W = 0`, and `Δp = -tr((∇u)²)`, then
  `Δ(p - π) = -(tr((∇u)²) - tr((∇V)²)) - div R`.
* **all** `TorusEuler.norm_cutoffPressureHessian_of_residual_le`: the pressure bound of (5.56) on a
  spatial slice. For a divergence-free velocity `v` of class `C²` with `w + (v·∇)v + ∇π = R` and
  `div w = 0`, a pressure `p` with `Δp = -tr((∇u)²)` and `p - π` periodic, and `∇u`, `∇v`, `∇R`,
  `D²(p - π)` of class `C^{0,1/2}` on the torus:
  `‖D²(p - π)‖ ≤ ‖D²Δ⁻¹‖ (6 ‖∇u - ∇v‖ (‖∇u‖ + ‖∇v‖) + 3 ‖∇R‖)`.

## Relations

The module uses the angular Leray symbol `angularLeray` (`Euler.Torus.Endpoint.AngularLeraySymbol`),
the multiplier theorem `homogeneousHalfHolderMultiplier` with
`mFourierCoeff_homogeneousHalfHolderMultiplier`
(`Euler.Torus.Endpoint.HalfHolderFourierMultiplier`), the Banach space `HalfHolder` of
`Euler.Torus.Endpoint.HalfHolderSpace`, the symbols `inverseLaplacianMode` and `laplacianMode` of
`Euler.Torus.Fourier.TorusLerayModes`, `eq_of_mFourierCoeff_eq` of
`Euler.Torus.Fourier.CutoffBounds`, and `divergence_advection_eq_trace_square` of
`Euler.Torus.Fourier.CutoffResidual`. `Euler.Torus.Induction.TruncatedChildStage` applies
`norm_cutoffPressureHessian_of_residual_le` to the truncated stage of a step.
`Euler.Torus.Endpoint.MeanPressureHessian` uses `pressureHessianMultiplier_eq_of_periodicPoisson`
for the Hessian of the mean pressures. The norm of `pressureHessianMultiplier` is a constant in the
pressure bounds of `Euler.Torus.Hierarchy.PhysicalPressureBounds` and
`Euler.Torus.Induction.StagePressureBounds`. `centeredCell_fourier_coordinate_deriv` is used in
`Euler.Torus.Fourier.TruncatedParentProjectedMomentum` and
`Euler.Torus.Fourier.TruncationFourierCommutation`.

## What stays open

The operator norm of `pressureHessianMultiplier` is a fixed finite number that is not computed. It
plays the role of the constant `C` of the pressure bound in (5.56). The norms here are those of
`HalfHolder`: the maximum of the supremum and of the Hölder seminorm of exponent one half, for the
distance of the torus. The estimate is on one spatial slice. The fields of the truncated stage, the
periodicity of the pressures and their representation on the torus are supplied in
`Euler.Torus.Induction.TruncatedChildStage`. The one-sided bound (5.57) for `D²(p - p_U)` also needs
the bound of Lemma 5.9 for the pressure of the expansion, and it is not in this module.
-/

@[expose] public section

open ContinuousLinearMap MeasureTheory Set UnitAddTorus
open scoped ContDiff InnerProductSpace ComplexConjugate

namespace TorusEuler

noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)
local notation "RealOp" => (Vec3 →L[ℝ] Vec3)
local notation "ComplexOp" => (ComplexEuclideanVec3 →L[ℂ] ComplexEuclideanVec3)

/-- The rank-one angular projection onto the spatial frequency direction.
The zero mode vanishes. -/
def pressureHessianAngular (ξ : Vec3) : RealOp := 1 - angularLeray ξ

/-- The angular projection vanishes at the zero frequency. -/
@[simp] theorem pressureHessianAngular_zero : pressureHessianAngular 0 = 0 := by
  simp [pressureHessianAngular]

/-- The angular projection is even in the frequency. -/
@[simp] theorem pressureHessianAngular_neg (ξ : Vec3) :
    pressureHessianAngular (-ξ) = pressureHessianAngular ξ := by
  simp [pressureHessianAngular]

/-- The angular projection is homogeneous of degree zero: it does not change when the frequency is
multiplied by a positive number. -/
theorem pressureHessianAngular_pos_smul {c : ℝ} (hc : 0 < c) (ξ : Vec3) :
    pressureHessianAngular (c • ξ) = pressureHessianAngular ξ := by
  simp [pressureHessianAngular, angularLeray_pos_smul hc]

/-- The angular projection sends `v` to `(ξ·v/|ξ|²) ξ`, the component of `v` along `ξ`. -/
theorem pressureHessianAngular_apply (ξ v : Vec3) :
    pressureHessianAngular ξ v = (⟪ξ, v⟫_ℝ / ‖ξ‖ ^ 2) • ξ := by
  change v - angularLeray ξ v = _
  rw [angularLeray_apply, sub_sub_cancel]

private theorem contDiffOn_pressureHessianAngular :
    ContDiffOn ℝ ∞ pressureHessianAngular ({0}ᶜ : Set Vec3) := by
  have h : ContDiffOn ℝ ∞ (fun _ : Vec3 => (1 : RealOp)) ({0}ᶜ : Set Vec3) :=
    contDiffOn_const
  exact h.sub contDiffOn_angularLeray

/-- The complex symbol of D² Δ⁻¹, taking a scalar coefficient to a Hessian. At a frequency `ξ ∈ ℝ³`
it sends a scalar `s` to `s` times the complexified projection `v ↦ (ξ·v/|ξ|²) ξ`, and it is zero at
`ξ = 0`. It is even, homogeneous of degree zero and smooth away from the origin, so the multiplier
theorem of `Euler.Torus.Endpoint.HalfHolderFourierMultiplier` applies to it and gives
`pressureHessianMultiplier`. -/
def pressureHessianSymbol (ξ : Vec3) : ℂ →L[ℂ] ComplexOp :=
  toSpanSingleton ℂ (endpointComplexifySpatialOperator (pressureHessianAngular ξ))

/-- The symbol sends a scalar `s` to `s` times the complexified angular projection. -/
theorem pressureHessianSymbol_apply (ξ : Vec3) (s : ℂ) :
    pressureHessianSymbol ξ s = s • endpointComplexifySpatialOperator (pressureHessianAngular ξ) :=
  rfl

/-- The symbol vanishes at the zero frequency. -/
@[simp] theorem pressureHessianSymbol_zero : pressureHessianSymbol 0 = 0 := by
  simp [pressureHessianSymbol]

/-- The symbol is even in the frequency. -/
@[simp] theorem pressureHessianSymbol_neg (ξ : Vec3) :
    pressureHessianSymbol (-ξ) = pressureHessianSymbol ξ := by
  simp [pressureHessianSymbol]

/-- The symbol is homogeneous of degree zero. -/
theorem pressureHessianSymbol_pos_smul (c : ℝ) (hc : 0 < c) (ξ : Vec3) :
    pressureHessianSymbol (c • ξ) = pressureHessianSymbol ξ := by
  rw [pressureHessianSymbol, pressureHessianAngular_pos_smul hc]
  rfl

/-- The symbol is smooth away from the zero frequency. With the homogeneity of degree zero, this is
what the multiplier theorem needs. -/
theorem contDiffOn_pressureHessianSymbol :
    ContDiffOn ℝ ∞ pressureHessianSymbol ({0}ᶜ : Set Vec3) := by
  let L : ComplexOp →L[ℝ] (ℂ →L[ℂ] ComplexOp) :=
    ((toSpanSingletonLIE ℂ ComplexOp).toContinuousLinearMap).restrictScalars ℝ
  have hL : ContDiff ℝ ∞ (⇑L) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ComplexOp) (F := ℂ →L[ℂ] ComplexOp) L
  have hC : ContDiff ℝ ∞ (⇑endpointComplexifySpatialOperator) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := RealOp) (F := ComplexOp) endpointComplexifySpatialOperator
  exact hL.comp_contDiffOn (hC.comp_contDiffOn contDiffOn_pressureHessianAngular)

private theorem pressureHessianAngular_lattice_apply (k : Fin 3 → ℤ) (i j : Fin 3) :
    pressureHessianAngular (latticeVector k) (EuclideanSpace.single j 1) i =
      ((k j : ℝ) / frequencyNormSq k) * (k i : ℝ) := by
  rw [pressureHessianAngular_apply, EuclideanSpace.inner_single_right]
  have hnorm : ‖latticeVector k‖ ^ 2 = frequencyNormSq k := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hnorm]
  simp [latticeVector]

private theorem periodicComplexifyVector_single_one (j : Fin 3) :
    periodicComplexifyVector (EuclideanSpace.single j (1 : ℝ)) =
      EuclideanSpace.single j (1 : ℂ) := by
  apply PiLp.ext
  intro l
  by_cases hl : l = j <;> simp [hl]

/-- At every integer frequency the symbol is exactly the second derivative of the mean-zero inverse
Laplacian, including the zero mode: for every `k ∈ ℤ³`, every scalar `s` and all `i`, `j`, the entry
`(i, j)` of the symbol at `k` applied to `s` is `(2πi kᵢ)(2πi kⱼ) * inverseLaplacianMode k * s`.
This identifies the multiplier with `∂ᵢ∂ⱼΔ⁻¹` on each mode, and it links the multiplier to the
Hessian of a solution of the Poisson equation. The proof is the identity
`(2πi)² (-(2π)²|k|²)⁻¹ = |k|⁻²` for `k ≠ 0`; both sides vanish at `k = 0`. -/
theorem pressureHessianSymbol_lattice_apply (k : Fin 3 → ℤ) (s : ℂ) (i j : Fin 3) :
    (pressureHessianSymbol (latticeVector k) s (EuclideanSpace.single j 1)) i =
      fourierDerivativeSymbol k i * fourierDerivativeSymbol k j * inverseLaplacianMode k * s := by
  rw [pressureHessianSymbol_apply, _root_.smul_apply, ← periodicComplexifyVector_single_one,
    endpointComplexifySpatialOperator_ofReal]
  change s * ((pressureHessianAngular (latticeVector k) (EuclideanSpace.single j 1) i : ℝ) : ℂ) = _
  rw [pressureHessianAngular_lattice_apply]
  by_cases hk : k = 0
  · subst k
    simp [fourierDerivativeSymbol]
  · have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hn : (frequencyNormSq k : ℂ) ≠ 0 := by
      exact_mod_cast (frequencyNormSq_pos hk).ne'
    have hprod : fourierDerivativeSymbol k i * fourierDerivativeSymbol k j =
        -(2 * (Real.pi : ℂ)) ^ 2 * (k i : ℂ) * (k j : ℂ) := by
      unfold fourierDerivativeSymbol
      calc
        _ = (2 * (Real.pi : ℂ)) ^ 2 * Complex.I ^ 2 * (k i : ℂ) * (k j : ℂ) := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [hprod, inverseLaplacianMode, laplacianMode]
    push_cast
    field_simp

/-- Restrict a complex operator to real input and take the real part of its output. -/
def realSpatialOperatorPart : ComplexOp →L[ℝ] RealOp :=
  (((compL ℝ Vec3 ComplexEuclideanVec3 Vec3).flip periodicComplexifyVector).comp
    ((compL ℝ ComplexEuclideanVec3 ComplexEuclideanVec3 Vec3) periodicRealPartVector)).comp
    (restrictScalarsL ℂ ComplexEuclideanVec3 ComplexEuclideanVec3 ℝ ℝ)

/-- The real part of a complex operator sends a real vector `v` to the real part of the operator
applied to the complexification of `v`. -/
theorem realSpatialOperatorPart_apply (A : ComplexOp) (v : Vec3) :
    realSpatialOperatorPart A v = periodicRealPartVector (A (periodicComplexifyVector v)) := rfl

/-- The bounded complex periodic Hessian multiplier. -/
def complexPressureHessianMultiplier : HalfHolder Labels ℂ →L[ℝ] HalfHolder Labels ComplexOp :=
  homogeneousHalfHolderMultiplier dyadicMultiplierCutoff_smooth
    dyadicMultiplierCutoff_unit dyadicMultiplierCutoff_zero contDiffOn_pressureHessianSymbol

/-- The real scalar-source to real Hessian multiplier on the periodic half-Hölder spaces: the
bounded linear operator `D²Δ⁻¹` from real functions of class `C^{0,1/2}` on the torus to matrix
fields of that class. It complexifies the source, applies the multiplier with the symbol
`pressureHessianSymbol` and takes the real part. Its operator norm plays the role of the constant
`C` in the pressure bound of (5.56) of the paper, and it is a constant in the pressure bounds of the
folders `Hierarchy` and `Induction`. -/
def pressureHessianMultiplier : HalfHolder Labels ℝ →L[ℝ] HalfHolder Labels RealOp :=
  (HalfHolder.map realSpatialOperatorPart).comp
    (complexPressureHessianMultiplier.comp (HalfHolder.map Complex.ofRealCLM))

/-- The Fourier coefficient at `k` of the complex Hessian multiplier of `f` is the symbol at `k`
applied to the coefficient of `f`. -/
theorem mFourierCoeff_complexPressureHessianMultiplier (f : HalfHolder Labels ℂ) (k : Fin 3 → ℤ) :
    mFourierCoeff (continuousHalfHolder (complexPressureHessianMultiplier f)) k =
      pressureHessianSymbol (latticeVector k) (mFourierCoeff (continuousHalfHolder f) k) :=
  mFourierCoeff_homogeneousHalfHolderMultiplier dyadicMultiplierCutoff_smooth
    dyadicMultiplierCutoff_unit dyadicMultiplierCutoff_zero contDiffOn_pressureHessianSymbol
    (fun c hc ξ _ => pressureHessianSymbol_pos_smul c hc ξ) f k

/-- The periodic pressure Hessian difference is bounded by its scalar source in the same norm. -/
theorem norm_pressureHessianMultiplier_apply_le (f : HalfHolder Labels ℝ) :
    ‖pressureHessianMultiplier f‖ ≤ ‖pressureHessianMultiplier‖ * ‖f‖ :=
  pressureHessianMultiplier.le_opNorm f

section CutoffSource

/-- The space of velocity gradients, the continuous linear maps of `Vec3`. -/
abbrev VelocityGradient := Vec3 →L[ℝ] Vec3

/-- The trace of a velocity gradient, as a continuous linear functional. -/
def pressureTraceCLM : VelocityGradient →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.apply ℝ Vec3 (EuclideanSpace.single i 1))

/-- The functional `pressureTraceCLM` is the trace: `pressureTraceCLM D = tr D` for every matrix `D`. -/
theorem pressureTraceCLM_apply (D : VelocityGradient) :
    pressureTraceCLM D = LinearMap.trace ℝ Vec3 D.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [pressureTraceCLM, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- The trace on the `3 × 3` matrices, with the operator norm on them, has norm at most `3`. -/
theorem norm_pressureTraceCLM_le : ‖pressureTraceCLM‖ ≤ 3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro D
  have h (i : Fin 3) : ‖(D (EuclideanSpace.single i 1)) i‖ ≤ ‖D‖ := by
    calc
      ‖(D (EuclideanSpace.single i 1)) i‖ ≤ ‖D (EuclideanSpace.single i 1)‖ :=
        PiLp.norm_apply_le _ _
      _ ≤ ‖D‖ * ‖(EuclideanSpace.single i 1 : Vec3)‖ := D.le_opNorm _
      _ = ‖D‖ := by simp [EuclideanSpace.single]
  simp only [pressureTraceCLM, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  calc
    ‖∑ i : Fin 3, (D (EuclideanSpace.single i 1)) i‖ ≤
        ∑ i : Fin 3, ‖(D (EuclideanSpace.single i 1)) i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖D‖ := Finset.sum_le_sum fun i _ => h i
    _ = 3 * ‖D‖ := by simp [nsmul_eq_mul]

variable {X : Type*} [MetricSpace X]

/-- The pointwise product of two matrix fields `U`, `V` of class `C^{0,1/2}` on a metric space is
bounded by `2 ‖U‖ ‖V‖`, and its increment between two points is at most `2 ‖U‖ ‖V‖` times the square
root of their distance. -/
theorem gradientProduct_bounds (U V : HalfHolder X VelocityGradient) :
    (∀ x, ‖HalfHolder.eval x U * HalfHolder.eval x V‖ ≤ 2 * ‖U‖ * ‖V‖) ∧
    ∀ x y, ‖HalfHolder.eval x U * HalfHolder.eval x V -
        HalfHolder.eval y U * HalfHolder.eval y V‖ ≤
      (2 * ‖U‖ * ‖V‖) * Real.sqrt (dist x y) := by
  obtain ⟨hU, hUh⟩ := (HalfHolder.norm_le_iff (norm_nonneg U)).mp (le_refl _)
  obtain ⟨hV, hVh⟩ := (HalfHolder.norm_le_iff (norm_nonneg V)).mp (le_refl _)
  change (∀ x, ‖HalfHolder.eval x U‖ ≤ ‖U‖) at hU
  change (∀ x, ‖HalfHolder.eval x V‖ ≤ ‖V‖) at hV
  change (∀ x y, ‖HalfHolder.eval x U - HalfHolder.eval y U‖ ≤
    ‖U‖ * Real.sqrt (dist x y)) at hUh
  change (∀ x y, ‖HalfHolder.eval x V - HalfHolder.eval y V‖ ≤
    ‖V‖ * Real.sqrt (dist x y)) at hVh
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · calc
      ‖HalfHolder.eval x U * HalfHolder.eval x V‖ ≤ ‖U‖ * ‖V‖ :=
        (norm_mul_le _ _).trans
          (mul_le_mul (hU x) (hV x) (norm_nonneg _) (norm_nonneg _))
      _ ≤ _ := by
        nlinarith [mul_nonneg (norm_nonneg U) (norm_nonneg V)]
  · let u := HalfHolder.eval x U
    let u' := HalfHolder.eval y U
    let v := HalfHolder.eval x V
    let v' := HalfHolder.eval y V
    let δ := Real.sqrt (dist x y)
    change ‖u * v - u' * v'‖ ≤ (2 * ‖U‖ * ‖V‖) * δ
    have hsplit : u * v - u' * v' = (u - u') * v + u' * (v - v') := by
      rw [sub_mul, mul_sub]
      abel
    rw [hsplit]
    calc
      ‖(u - u') * v + u' * (v - v')‖ ≤ ‖(u - u') * v‖ + ‖u' * (v - v')‖ := norm_add_le _ _
      _ ≤ (‖U‖ * δ) * ‖V‖ + ‖U‖ * (‖V‖ * δ) := add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul (hUh x y) (hV x)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))))
        ((norm_mul_le _ _).trans (mul_le_mul (hU y) (hVh x y)
          (norm_nonneg _) (norm_nonneg _)))
      _ = _ := by ring

/-- The pointwise product of two matrix fields of class `C^{0,1/2}`, as a field of that class. Its
norm is at most `2 ‖U‖ ‖V‖`. -/
def halfHolderGradientProduct (U V : HalfHolder X VelocityGradient) :
    HalfHolder X VelocityGradient :=
  HalfHolder.ofBound
    ⟨fun x => HalfHolder.eval x U * HalfHolder.eval x V,
      U.val.1.continuous.mul V.val.1.continuous⟩
    (gradientProduct_bounds U V).1 (gradientProduct_bounds U V).2

/-- The value at a point of the product of two matrix fields of class `C^{0,1/2}` is the product of
their values. -/
@[simp] theorem eval_halfHolderGradientProduct (U V : HalfHolder X VelocityGradient)
    (x : X) : HalfHolder.eval x (halfHolderGradientProduct U V) =
      HalfHolder.eval x U * HalfHolder.eval x V := rfl

/-- The product of two matrix fields of class `C^{0,1/2}` has norm at most `2 ‖U‖ ‖V‖`. -/
theorem norm_halfHolderGradientProduct_le (U V : HalfHolder X VelocityGradient) :
    ‖halfHolderGradientProduct U V‖ ≤ 2 * ‖U‖ * ‖V‖ := by
  apply (HalfHolder.norm_le_iff (by positivity)).mpr
  exact gradientProduct_bounds U V

/-- The pressure-source trace difference formed from the two cutoff gradients. -/
def pressureTraceSquareDifference (U V : HalfHolder X VelocityGradient) : HalfHolder X ℝ :=
  HalfHolder.map pressureTraceCLM (halfHolderGradientProduct U U - halfHolderGradientProduct V V)

/-- At each point the trace difference is `tr(U²) - tr(V²)`. -/
theorem pressureTraceSquareDifference_eval (U V : HalfHolder X VelocityGradient) (x : X) :
    HalfHolder.eval x (pressureTraceSquareDifference U V) =
      LinearMap.trace ℝ Vec3 (HalfHolder.eval x U * HalfHolder.eval x U).toLinearMap -
        LinearMap.trace ℝ Vec3 (HalfHolder.eval x V * HalfHolder.eval x V).toLinearMap := by
  simp only [pressureTraceSquareDifference, HalfHolder.eval_map, map_sub,
    eval_halfHolderGradientProduct, pressureTraceCLM_apply]

/-- The exact trace-square comparison for the cutoff error D = U - V. -/
theorem pressureTraceSquareDifference_eq (U V : HalfHolder X VelocityGradient)
    (D : HalfHolder X VelocityGradient) (hD : D = U - V) :
    pressureTraceSquareDifference U V =
      HalfHolder.map pressureTraceCLM
        (halfHolderGradientProduct D V + halfHolderGradientProduct U D) := by
  subst D
  apply HalfHolder.ext
  intro x
  simp only [pressureTraceSquareDifference, HalfHolder.eval_map, map_sub, map_add,
    eval_halfHolderGradientProduct, sub_mul, mul_sub]
  abel

/-- The pressure-source error is controlled in the same half-Hölder norm
by the cutoff gradient error and the two parent gradient bounds. -/
theorem norm_pressureTraceSquareDifference_le (U V D : HalfHolder X VelocityGradient)
    (hD : D = U - V) :
    ‖pressureTraceSquareDifference U V‖ ≤ 6 * ‖D‖ * (‖U‖ + ‖V‖) := by
  rw [pressureTraceSquareDifference_eq U V D hD]
  let W := halfHolderGradientProduct D V + halfHolderGradientProduct U D
  have hW : ‖W‖ ≤ 2 * ‖D‖ * ‖V‖ + 2 * ‖U‖ * ‖D‖ :=
    (norm_add_le _ _).trans (add_le_add
      (norm_halfHolderGradientProduct_le D V) (norm_halfHolderGradientProduct_le U D))
  change ‖(HalfHolder.map pressureTraceCLM) W‖ ≤ _
  calc
    _ ≤ 3 * ‖W‖ := (HalfHolder.map pressureTraceCLM).le_of_opNorm_le
      ((HalfHolder.norm_map_le pressureTraceCLM).trans norm_pressureTraceCLM_le) W
    _ ≤ 3 * (2 * ‖D‖ * ‖V‖ + 2 * ‖U‖ * ‖D‖) := mul_le_mul_of_nonneg_left hW (by norm_num)
    _ = _ := by ring

end CutoffSource

/-- The source of the pressure difference in Proposition 5.11. The real
operator fields are the two velocity gradients and the residual gradient. -/
def cutoffPressureDifferenceSource (U V DR : HalfHolder Labels RealOp) : HalfHolder Labels ℝ :=
  -pressureTraceSquareDifference U V - HalfHolder.map pressureTraceCLM DR

/-- At each point the source of the pressure difference is `-(tr(U²) - tr(V²)) - tr(DR)`. -/
theorem cutoffPressureDifferenceSource_eval (U V DR : HalfHolder Labels RealOp) (a : Labels) :
    HalfHolder.eval a (cutoffPressureDifferenceSource U V DR) =
      -(LinearMap.trace ℝ Vec3 (HalfHolder.eval a U * HalfHolder.eval a U).toLinearMap -
        LinearMap.trace ℝ Vec3 (HalfHolder.eval a V * HalfHolder.eval a V).toLinearMap) -
        LinearMap.trace ℝ Vec3 (HalfHolder.eval a DR).toLinearMap := by
  simp only [cutoffPressureDifferenceSource, map_sub, map_neg, HalfHolder.eval_map,
    pressureTraceCLM_apply, pressureTraceSquareDifference_eval]

/-- The pressure Hessian contribution to (5.57), with the actual order-zero multiplier
and the half-Hölder source comparison. -/
theorem norm_cutoffPressureHessian_le (U V D DR : HalfHolder Labels RealOp) (hD : D = U - V) :
    ‖pressureHessianMultiplier (cutoffPressureDifferenceSource U V DR)‖ ≤
      ‖pressureHessianMultiplier‖ * (6 * ‖D‖ * (‖U‖ + ‖V‖) + 3 * ‖DR‖) := by
  apply (pressureHessianMultiplier.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hR : ‖HalfHolder.map pressureTraceCLM DR‖ ≤ 3 * ‖DR‖ :=
    (HalfHolder.map pressureTraceCLM).le_of_opNorm_le
      ((HalfHolder.norm_map_le pressureTraceCLM).trans norm_pressureTraceCLM_le) DR
  exact (norm_sub_le _ _).trans
    (add_le_add ((norm_neg _).trans_le (norm_pressureTraceSquareDifference_le U V D hD)) hR)

section PressurePoisson

private theorem integral_real_coordinate_deriv_centeredCell_eq_zero
    {f : Vec3 → ℝ} (hf : ContDiff ℝ 1 f) (hper : SpatiallyPeriodic f) (i : Fin 3) :
    (∫ x in centeredCell, fderiv ℝ f x (EuclideanSpace.single i 1)) = 0 := by
  let e : Vec3 := EuclideanSpace.single i 1
  have hdiv (x : Vec3) : divergence (fun y => f y • e) x = fderiv ℝ f x e := by
    unfold divergence
    rw [((hf.differentiable (by simp) x).hasFDerivAt.smul_const e).fderiv]
    simp only [ContinuousLinearMap.smulRight_apply]
    rw [Finset.sum_eq_single i]
    · simp [e, PiLp.smul_apply]
    · intro j _ hji
      simp [e, PiLp.smul_apply, hji]
    · simp
  have hp : SpatiallyPeriodic (fun y => f y • e) := by
    intro n x
    change f (x + latticeVector n) • e = f x • e
    rw [hper n x]
  have h := integral_divergence_centeredCell_eq_zero (hf.smul contDiff_const) hp
  change (∫ x in centeredCell, divergence (fun y => f y • e) x) = 0 at h
  simpa only [hdiv, e] using h

private theorem integral_complex_coordinate_deriv_centeredCell_eq_zero
    {f : Vec3 → ℂ} (hf : ContDiff ℝ 1 f) (hper : SpatiallyPeriodic f) (i : Fin 3) :
    (∫ x in centeredCell, fderiv ℝ f x (EuclideanSpace.single i 1)) = 0 := by
  let e : Vec3 := EuclideanSpace.single i 1
  have hd : Continuous (fun x => fderiv ℝ f x e) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI : IntegrableOn (fun x => fderiv ℝ f x e) centeredCell :=
    hd.continuousOn.integrableOn_compact isCompact_centeredCell
  have hproj (L : ℂ →L[ℝ] ℝ) :
      L (∫ x in centeredCell, fderiv ℝ f x e) = 0 := by
    have hdL (x : Vec3) :
        fderiv ℝ (L ∘ f) x e = L (fderiv ℝ f x e) := by
      rw [fderiv_comp x L.differentiableAt (hf.differentiable (by simp) x),
        ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
    have hpL : SpatiallyPeriodic (L ∘ f) := by
      intro n x
      exact congrArg L (hper n x)
    rw [← L.integral_comp_comm hI]
    simp_rw [← hdL]
    exact integral_real_coordinate_deriv_centeredCell_eq_zero (L.contDiff.comp hf) hpL i
  apply Complex.ext
  · exact hproj Complex.reCLM
  · exact hproj Complex.imCLM

private theorem fourierDerivativeSymbol_neg (k : Fin 3 → ℤ) (i : Fin 3) :
    fourierDerivativeSymbol (-k) i = -fourierDerivativeSymbol k i := by
  simp [fourierDerivativeSymbol]

private theorem periodicCoordinateDeriv
    {f : Vec3 → ℂ} (hf : Differentiable ℝ f) (hper : SpatiallyPeriodic f) (i : Fin 3) :
    SpatiallyPeriodic (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) :=
  fun n x => congrArg (fun D : Vec3 →L[ℝ] ℂ => D (EuclideanSpace.single i 1)) (hper.fderiv hf n x)

/-- Periodic integration by parts transfers a spatial derivative to its Fourier symbol: for a
periodic complex function `f` of class `C¹` on `ℝ³`, every `k ∈ ℤ³` and every coordinate `i`,
`∫ e^{-2πi k·x} ∂ᵢf(x) dx = (2πi kᵢ) ∫ e^{-2πi k·x} f(x) dx` over the centered cell. It computes the
Fourier coefficients of derivatives of fields that are not trigonometric polynomials, here for the
Hessian of a pressure and in `Euler.Torus.Fourier.TruncationFourierCommutation` for a divergence.
The integral over the cell of a derivative of a periodic function vanishes, and the derivative of
the mode gives the symbol. -/
theorem centeredCell_fourier_coordinate_deriv {f : Vec3 → ℂ}
    (hf : ContDiff ℝ 1 f) (hper : SpatiallyPeriodic f) (k : Fin 3 → ℤ) (i : Fin 3) :
    (∫ x in centeredCell, fourierMode (-k) x * fderiv ℝ f x (EuclideanSpace.single i 1)) =
      fourierDerivativeSymbol k i * (∫ x in centeredCell, fourierMode (-k) x * f x) := by
  let e : Vec3 := EuclideanSpace.single i 1
  let a : ℂ := fourierDerivativeSymbol k i
  let w := fourierMode (-k)
  have hw : ContDiff ℝ 1 w := (contDiff_fourierMode (-k)).of_le (by simp)
  have hperw : SpatiallyPeriodic w := spatiallyPeriodic_fourierMode _
  have hperprod : SpatiallyPeriodic (fun x => w x * f x) := by
    intro n x
    change w (x + latticeVector n) * f (x + latticeVector n) = w x * f x
    rw [hperw n x, hper n x]
  -- the derivative of `e^{-2πi k·x} f` is `e^{-2πi k·x} ∂ᵢf - (2πi kᵢ) e^{-2πi k·x} f`
  have hderiv (x : Vec3) :
      fderiv ℝ (fun y => w y * f y) x e =
        w x * fderiv ℝ f x e - a * (w x * f x) := by
    have hp := ((hw.differentiable (by simp) x).hasFDerivAt.mul
      (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => w y * f y) x = _ at hp
    rw [hp]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    have hmode : fderiv ℝ w x e = -a * w x := by
      exact (fderiv_fourierMode_single (-k) x i).trans
        (congrArg (fun b : ℂ => b * fourierMode (-k) x) (fourierDerivativeSymbol_neg k i))
    rw [hmode]
    ring
  have hI1 : IntegrableOn (fun x => w x * fderiv ℝ f x e) centeredCell :=
    (hw.continuous.mul ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)).continuousOn.integrableOn_compact
      isCompact_centeredCell
  have hI2 : IntegrableOn (fun x => a * (w x * f x)) centeredCell :=
    (continuous_const.mul (hw.continuous.mul hf.continuous)).continuousOn.integrableOn_compact
      isCompact_centeredCell
  -- the integral over the cell of a derivative of a periodic function vanishes
  have h := integral_complex_coordinate_deriv_centeredCell_eq_zero (hw.mul hf) hperprod i
  change (∫ x in centeredCell, fderiv ℝ (fun y => w y * f y) x e) = 0 at h
  simp_rw [hderiv] at h
  rw [integral_sub hI1 hI2, integral_const_mul] at h
  exact sub_eq_zero.mp h

/-- The second spatial derivative of a smooth periodic scalar has two Fourier factors. -/
theorem centeredCell_fourier_coordinate_hessian {f : Vec3 → ℂ}
    (hf : ContDiff ℝ 2 f) (hper : SpatiallyPeriodic f) (k : Fin 3 → ℤ) (i j : Fin 3) :
    (∫ x in centeredCell, fourierMode (-k) x *
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)) =
      fourierDerivativeSymbol k i * fourierDerivativeSymbol k j *
        (∫ x in centeredCell, fourierMode (-k) x * f x) := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf₂ : ContDiff ℝ 1 (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [centeredCell_fourier_coordinate_deriv hf₂ (periodicCoordinateDeriv
      (hf₁.differentiable (by simp)) hper j),
    centeredCell_fourier_coordinate_deriv hf₁ hper, mul_assoc]

/-- The trace of the coordinate Hessian has the Laplacian Fourier symbol. -/
theorem centeredCell_fourier_laplacian {f : Vec3 → ℂ}
    (hf : ContDiff ℝ 2 f) (hper : SpatiallyPeriodic f) (k : Fin 3 → ℤ) :
    (∫ x in centeredCell, fourierMode (-k) x *
      (∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1))
        x (EuclideanSpace.single i 1))) =
      laplacianMode k * (∫ x in centeredCell, fourierMode (-k) x * f x) := by
  have hInt (i : Fin 3) : IntegrableOn
      (fun x => fourierMode (-k) x * fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1))
        x (EuclideanSpace.single i 1)) centeredCell := by
    have hc : ContDiff ℝ 1 (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact (((contDiff_fourierMode (-k)).continuous.mul
      ((hc.continuous_fderiv (by simp)).clm_apply continuous_const)).continuousOn).integrableOn_compact
      isCompact_centeredCell
  have hs : (∑ i : Fin 3, fourierDerivativeSymbol k i * fourierDerivativeSymbol k i) =
      laplacianMode k := by
    simpa only [divergenceMode, gradientMode, mul_one] using divergenceMode_gradientMode k 1
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  simp_rw [centeredCell_fourier_coordinate_hessian hf hper, ← Finset.sum_mul, hs]

/-- The derivative of the complex coercion of a real function is the coercion of its derivative. -/
theorem fderiv_ofReal_comp_apply {f : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (e : Vec3) :
    fderiv ℝ (fun y => (f y : ℂ)) x e = (fderiv ℝ f x e : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => (f y : ℂ)) x = _ at h
  rw [h]
  rfl

/-- The coordinate second derivatives of the complex coercion of a `C²` real function are the
coercions of its coordinate second derivatives. -/
theorem coordinate_hessian_ofReal {f : Vec3 → ℝ}
    (hf : ContDiff ℝ 2 f) (x : Vec3) (i j : Fin 3) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => (f z : ℂ)) y (EuclideanSpace.single j 1))
        x (EuclideanSpace.single i 1) =
      (fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1))
        x (EuclideanSpace.single i 1) : ℂ) := by
  have hj : (fun y => fderiv ℝ (fun z => (f z : ℂ)) y (EuclideanSpace.single j 1)) =
      fun y => (fderiv ℝ f y (EuclideanSpace.single j 1) : ℂ) := by
    funext y
    exact fderiv_ofReal_comp_apply (hf.differentiable (by norm_num) y) _
  have hc : ContDiff ℝ 1 (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [hj, fderiv_ofReal_comp_apply (hc.differentiable (by simp) x)]

/-- Fourier coefficients of a real coordinate Hessian after complexification. -/
theorem mFourierCoeff_real_coordinate_hessian {f : Vec3 → ℝ}
    (hf : ContDiff ℝ 2 f) (hper : SpatiallyPeriodic f)
    (g h : C(UnitAddTorus (Fin 3), ℝ)) (i j : Fin 3)
    (hg : ∀ x, g (toUnitTorus x) = f x)
    (hh : ∀ x, h (toUnitTorus x) =
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1))
    (k : Fin 3 → ℤ) :
    mFourierCoeff (fun a => (h a : ℂ)) k =
      fourierDerivativeSymbol k i * fourierDerivativeSymbol k j *
        mFourierCoeff (fun a => (g a : ℂ)) k := by
  have hper' : SpatiallyPeriodic (fun z => (f z : ℂ)) := by
    intro n x
    exact congrArg Complex.ofReal (hper n x)
  have hc : ContDiff ℝ 2 (fun z => (f z : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hfourier := centeredCell_fourier_coordinate_hessian hc hper' k i j
  simp_rw [fourierCoeff_eq_centeredCell, hg, hh, smul_eq_mul]
  simpa only [coordinate_hessian_ofReal hf] using hfourier

/-- Fourier coefficients of a real Laplacian after complexification. -/
theorem mFourierCoeff_real_laplacian {f : Vec3 → ℝ}
    (hf : ContDiff ℝ 2 f) (hper : SpatiallyPeriodic f)
    (g q : C(UnitAddTorus (Fin 3), ℝ))
    (hg : ∀ x, g (toUnitTorus x) = f x)
    (hq : ∀ x, q (toUnitTorus x) =
      ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1))
        x (EuclideanSpace.single i 1))
    (k : Fin 3 → ℤ) :
    mFourierCoeff (fun a => (q a : ℂ)) k =
      laplacianMode k * mFourierCoeff (fun a => (g a : ℂ)) k := by
  have hper' : SpatiallyPeriodic (fun z => (f z : ℂ)) := by
    intro n x
    exact congrArg Complex.ofReal (hper n x)
  have hc : ContDiff ℝ 2 (fun z => (f z : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hfourier := centeredCell_fourier_laplacian hc hper' k
  simp_rw [fourierCoeff_eq_centeredCell, hg, hq, smul_eq_mul, Complex.ofReal_sum]
  simpa only [coordinate_hessian_ofReal hf] using hfourier

/-- The coordinate of the derivative of the gradient is the corresponding mixed derivative. -/
theorem fderiv_gradient_single_coord {f : Vec3 → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Vec3) (i j : Fin 3) :
    (fderiv ℝ (gradient f) x (EuclideanSpace.single i 1)) j =
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) := by
  let P : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj j
  have hd : DifferentiableAt ℝ (gradient f) x :=
    (((InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp
      (hf.fderiv_right (m := 1) (by norm_num))).differentiable (by simp)) x
  have hfun : P ∘ gradient f = fun y => fderiv ℝ f y (EuclideanSpace.single j 1) := by
    funext y
    change (gradient f y) j = _
    calc
      (gradient f y) j = ⟪gradient f y, EuclideanSpace.single j 1⟫_ℝ := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = _ := inner_gradient_left
  rw [← hfun, fderiv_comp x P.differentiableAt hd,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  rfl

/-- Fourier characterization of a real pressure Hessian from its Laplacian
source, including the zero mode. -/
theorem mFourierCoeff_real_hessian_eq_inverseLaplacian {f : Vec3 → ℝ}
    (hf : ContDiff ℝ 2 f) (hper : SpatiallyPeriodic f)
    (p h q : C(UnitAddTorus (Fin 3), ℝ)) (i j : Fin 3)
    (hp : ∀ x, p (toUnitTorus x) = f x)
    (hh : ∀ x, h (toUnitTorus x) =
      (fderiv ℝ (gradient f) x (EuclideanSpace.single i 1)) j)
    (hq : ∀ x, q (toUnitTorus x) = divergence (gradient f) x)
    (k : Fin 3 → ℤ) :
    mFourierCoeff (fun a => (h a : ℂ)) k =
      fourierDerivativeSymbol k i * fourierDerivativeSymbol k j * inverseLaplacianMode k *
        mFourierCoeff (fun a => (q a : ℂ)) k := by
  have hh' (x : Vec3) : h (toUnitTorus x) =
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) :=
    (hh x).trans (fderiv_gradient_single_coord hf x i j)
  have hq' (x : Vec3) : q (toUnitTorus x) =
      ∑ l : Fin 3, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single l 1))
        x (EuclideanSpace.single l 1) := by
    rw [hq, divergence]
    exact Finset.sum_congr rfl fun l _ => fderiv_gradient_single_coord hf x l l
  rw [mFourierCoeff_real_coordinate_hessian hf hper p h i j hp hh',
    mFourierCoeff_real_laplacian hf hper p q hp hq']
  by_cases hk : k = 0
  · subst k
    simp [fourierDerivativeSymbol]
  · rw [inverseLaplacianMode]
    rw [← mul_assoc, mul_assoc
      (fourierDerivativeSymbol k i * fourierDerivativeSymbol k j),
      inv_mul_cancel₀ (laplacianMode_ne_zero hk), mul_one]


private def realHessianEntry (i j : Fin 3) : RealOp →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ Vec3 (EuclideanSpace.single i 1))

private def complexHessianEntry (i j : Fin 3) : ComplexOp →L[ℂ] ℂ :=
  (EuclideanSpace.proj j).comp
    (ContinuousLinearMap.apply ℂ ComplexEuclideanVec3 (EuclideanSpace.single i 1))

private theorem mFourierCoeff_complexHessianEntry (F : C(Labels, ComplexOp))
    (k : Fin 3 → ℤ) (i j : Fin 3) :
    mFourierCoeff (fun a => complexHessianEntry i j (F a)) k =
      complexHessianEntry i j (mFourierCoeff F k) := by
  have h : Integrable (fun a => mFourier (-k) a • F a) unitTorusMeasure :=
    ((mFourier (-k)).continuous.smul F.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ a, mFourier (-k) a • complexHessianEntry i j (F a) ∂unitTorusMeasure) =
    complexHessianEntry i j (∫ a, mFourier (-k) a • F a ∂unitTorusMeasure)
  rw [← (complexHessianEntry i j).integral_comp_comm h]
  simp only [map_smul]

private theorem mFourierCoeff_realInput (f : HalfHolder Labels ℝ) (k : Fin 3 → ℤ) :
    mFourierCoeff (continuousHalfHolder (HalfHolder.map Complex.ofRealCLM f)) k =
      mFourierCoeff (fun b => Complex.ofReal (HalfHolder.eval b f)) k := by
  apply congrArg (fun F : Labels → ℂ => mFourierCoeff F k)
  funext b
  change HalfHolder.eval b (HalfHolder.map Complex.ofRealCLM f) = _
  rw [HalfHolder.eval_map]
  rfl

/-- The entry `(i, j)` of `D²Δ⁻¹ f` has the Fourier coefficients `(2πi kᵢ)(2πi kⱼ) Δ⁻¹(k) f̂(k)`.
Here `f` is a real function of class `C^{0,1/2}` on the torus, `D²Δ⁻¹ f` is
`complexPressureHessianMultiplier` applied to the complexified `f`, and `Δ⁻¹(k)` is
`inverseLaplacianMode k`, which is zero at `k = 0`. The proof takes the entry of
`mFourierCoeff_complexPressureHessianMultiplier` and evaluates the symbol at `k` with
`pressureHessianSymbol_lattice_apply`. -/
private theorem mFourierCoeff_complexPressureHessianEntry (f : HalfHolder Labels ℝ)
    (k : Fin 3 → ℤ) (i j : Fin 3) :
    mFourierCoeff (fun b => complexHessianEntry i j
      (continuousHalfHolder (complexPressureHessianMultiplier (HalfHolder.map Complex.ofRealCLM f)) b)) k =
      fourierDerivativeSymbol k i * fourierDerivativeSymbol k j * inverseLaplacianMode k *
        mFourierCoeff (fun b => Complex.ofReal (HalfHolder.eval b f)) k := by
  rw [mFourierCoeff_complexHessianEntry, mFourierCoeff_complexPressureHessianMultiplier]
  change (pressureHessianSymbol (latticeVector k)
    (mFourierCoeff (continuousHalfHolder (HalfHolder.map Complex.ofRealCLM f)) k)
      (EuclideanSpace.single i 1)) j = _
  rw [pressureHessianSymbol_lattice_apply, mul_comm (fourierDerivativeSymbol k j),
    mFourierCoeff_realInput]

private def complexPressureHessianLift (f : HalfHolder Labels ℝ) : C(Labels, ComplexOp) :=
  continuousHalfHolder (complexPressureHessianMultiplier (HalfHolder.map Complex.ofRealCLM f))

private def realHessianEntryLift (H : HalfHolder Labels RealOp) (i j : Fin 3) : C(Labels, ℝ) := by
  have hH : Continuous (fun b : Labels => HalfHolder.eval b H) := H.val.1.continuous
  exact ⟨fun a => realHessianEntry i j (HalfHolder.eval a H),
    (realHessianEntry i j).continuous.comp hH⟩

set_option maxHeartbeats 750000 in
/-- Each entry of `D²Δ⁻¹ f` is the same entry of the Hessian of a periodic `C²` function with
Laplacian `f`. If `pLift` is periodic of class `C²` on `ℝ³`, `f` of class `C^{0,1/2}` on the torus
equals its Laplacian and the continuous function `h` on the torus equals the entry `(i, j)` of its
Hessian, then the entry `(i, j)` of `complexPressureHessianLift f` is `h` at every point. The proof
shows that the two continuous functions have the same Fourier coefficients, by
`mFourierCoeff_complexPressureHessianEntry` and `mFourierCoeff_real_hessian_eq_inverseLaplacian`,
and concludes with `eq_of_mFourierCoeff_eq`. -/
private theorem complexPressureHessianEntry_eq_of_periodicPoisson (f : HalfHolder Labels ℝ)
    {pLift : Vec3 → ℝ} (hp : ContDiff ℝ 2 pLift) (hper : SpatiallyPeriodic pLift)
    (p h : C(Labels, ℝ)) (i j : Fin 3)
    (hpRep : ∀ x, p (toUnitTorus x) = pLift x)
    (hh : ∀ x, h (toUnitTorus x) =
      (fderiv ℝ (gradient pLift) x (EuclideanSpace.single i 1)) j)
    (hpoisson : ∀ x, HalfHolder.eval (toUnitTorus x) f = divergence (gradient pLift) x)
    (a : Labels) :
    complexHessianEntry i j (complexPressureHessianLift f a) = Complex.ofReal (h a) := by
  let z := complexPressureHessianLift f
  let L := complexHessianEntry i j
  let g : C(Labels, ℂ) := ⟨fun b => L (z b), L.continuous.comp z.continuous⟩
  let h' : C(Labels, ℂ) := ⟨fun b => Complex.ofReal (h b),
    Complex.continuous_ofReal.comp h.continuous⟩
  let q : C(Labels, ℝ) := f.val.1.toContinuousMap
  have hq (x : Vec3) : q (toUnitTorus x) = divergence (gradient pLift) x := hpoisson x
  have heq : g = h' := by
    apply eq_of_mFourierCoeff_eq
    intro k
    change mFourierCoeff (fun b => L (z b)) k = mFourierCoeff (fun b => Complex.ofReal (h b)) k
    calc
      _ = fourierDerivativeSymbol k i * fourierDerivativeSymbol k j * inverseLaplacianMode k *
          mFourierCoeff (fun b => Complex.ofReal (HalfHolder.eval b f)) k :=
        mFourierCoeff_complexPressureHessianEntry f k i j
      _ = _ := (mFourierCoeff_real_hessian_eq_inverseLaplacian hp hper p h
        q i j hpRep hh hq k).symm
  exact DFunLike.congr_fun heq a

private theorem eval_pressureHessianMultiplier_entry (f : HalfHolder Labels ℝ)
    (a : Labels) (i j : Fin 3) :
    (HalfHolder.eval a (pressureHessianMultiplier f) (EuclideanSpace.single i 1)) j =
      (complexHessianEntry i j (complexPressureHessianLift f a)).re := by
  change (HalfHolder.eval a (HalfHolder.map realSpatialOperatorPart
      (complexPressureHessianMultiplier (HalfHolder.map Complex.ofRealCLM f)))
        (EuclideanSpace.single i 1)) j = _
  rw [HalfHolder.eval_map, realSpatialOperatorPart_apply, periodicComplexifyVector_single_one,
    periodicRealPartVector_apply]
  rfl

/-- If a periodic pressure solves the Poisson equation, the actual Hessian equals the real
half-Hölder pressure multiplier of its scalar Laplacian source. Let `pLift` be periodic of class
`C²` on `ℝ³`, let `f` be a real function of class `C^{0,1/2}` on the torus that equals the Laplacian
of `pLift`, and let `H` be a matrix field of class `C^{0,1/2}` on the torus that equals the Hessian
of `pLift`. Then `pressureHessianMultiplier f = H`. So a bound for the multiplier is a bound for the
Hessian of an actual pressure. `Euler.Torus.Endpoint.MeanPressureHessian` uses this for the mean
pressures, and `norm_cutoffPressureHessian_of_periodicPoisson_le` for the pressure of the truncated
velocity. The proof compares, entry by entry, the Fourier coefficients of two continuous functions
on the torus. -/
theorem pressureHessianMultiplier_eq_of_periodicPoisson
    (f : HalfHolder Labels ℝ) (H : HalfHolder Labels RealOp) {pLift : Vec3 → ℝ}
    (hp : ContDiff ℝ 2 pLift) (hper : SpatiallyPeriodic pLift) (p : C(Labels, ℝ))
    (hpRep : ∀ x, p (toUnitTorus x) = pLift x)
    (hH : ∀ x, HalfHolder.eval (toUnitTorus x) H = fderiv ℝ (gradient pLift) x)
    (hpoisson : ∀ x, HalfHolder.eval (toUnitTorus x) f = divergence (gradient pLift) x) :
    pressureHessianMultiplier f = H := by
  apply HalfHolder.ext
  intro a
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
  intro i
  apply PiLp.ext
  intro j
  let h := realHessianEntryLift H i j
  have hh (x : Vec3) : h (toUnitTorus x) =
      (fderiv ℝ (gradient pLift) x (EuclideanSpace.single i 1)) j := by
    change realHessianEntry i j (HalfHolder.eval (toUnitTorus x) H) = _
    rw [hH]
    rfl
  -- the entry `(i, j)` of the multiplier and of the Hessian are continuous on the torus and have
  -- the same Fourier coefficients
  have heq := complexPressureHessianEntry_eq_of_periodicPoisson
    f hp hper p h i j hpRep hh hpoisson a
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change (HalfHolder.eval a (pressureHessianMultiplier f) (EuclideanSpace.single i 1)) j =
    (HalfHolder.eval a H (EuclideanSpace.single i 1)) j
  rw [eval_pressureHessianMultiplier_entry, heq, Complex.ofReal_re]
  rfl

/-- The pressure estimate of Proposition 5.11 on a periodic slice, for the actual Hessian of the
pressure difference with the cutoff source. Let `U`, `V`, `DR`, `H` be matrix fields of class
`C^{0,1/2}` on the torus and `D = U - V`. If `H` is the Hessian of a periodic function of class `C²`
whose Laplacian is the source `cutoffPressureDifferenceSource U V DR`, then
`‖H‖ ≤ ‖pressureHessianMultiplier‖ (6 ‖D‖ (‖U‖ + ‖V‖) + 3 ‖DR‖)`. With `U = ∇u`, `V = ∇V` and
`DR = ∇R_V` this is the bound for `D²(p - Π)` in (5.56) of the paper. It follows from
`pressureHessianMultiplier_eq_of_periodicPoisson` and `norm_cutoffPressureHessian_le`. -/
theorem norm_cutoffPressureHessian_of_periodicPoisson_le
    (U V D DR H : HalfHolder Labels RealOp) (hD : D = U - V)
    {pLift : Vec3 → ℝ} (hp : ContDiff ℝ 2 pLift) (hper : SpatiallyPeriodic pLift)
    (p : C(Labels, ℝ)) (hpRep : ∀ x, p (toUnitTorus x) = pLift x)
    (hH : ∀ x, HalfHolder.eval (toUnitTorus x) H = fderiv ℝ (gradient pLift) x)
    (hpoisson : ∀ x, HalfHolder.eval (toUnitTorus x) (cutoffPressureDifferenceSource U V DR) =
      divergence (gradient pLift) x) :
    ‖H‖ ≤ ‖pressureHessianMultiplier‖ * (6 * ‖D‖ * (‖U‖ + ‖V‖) + 3 * ‖DR‖) := by
  rw [← pressureHessianMultiplier_eq_of_periodicPoisson _ H hp hper p hpRep hH hpoisson]
  exact norm_cutoffPressureHessian_le U V D DR hD

private theorem divergence_fun_add_pressureSlice {F G : Vec3 → Vec3} {x : Vec3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y => F y + G y) x = divergence F x + divergence G x := by
  simp only [divergence, fderiv_fun_add hF hG, _root_.add_apply, PiLp.add_apply,
    Finset.sum_add_distrib]

private theorem divergence_fun_sub_pressureSlice {F G : Vec3 → Vec3} {x : Vec3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y => F y - G y) x = divergence F x - divergence G x := by
  simp only [divergence, fderiv_fun_sub hF hG, _root_.sub_apply, PiLp.sub_apply,
    Finset.sum_sub_distrib]

/-- Subtracting the pressure Poisson equations on one spatial slice gives the scalar source for the
cutoff pressure difference. Let `V` be divergence free of class `C²`, let `p` and `π` be of class
`C²` with `Δp = -tr((∇u)²)`, and let `W + (V·∇)V + ∇π = R` hold everywhere, with `W` differentiable
at `x` and `div W(x) = 0`. Then `Δ(p - π)(x) = -(tr((∇u)²) - tr((∇V)²))(x) - div R(x)`. Here `W`
stands for the time derivative of `V`, `π` for the pressure of the expansion and `R` for its
residual: this is the equation for `Δ(p - Π)` in the proof of Proposition 5.11 of the paper. The
proof takes the divergence of the momentum identity and uses
`divergence_advection_eq_trace_square`. -/
theorem divergence_gradient_cutoffPressureDifference
    {u V W R : Vec3 → Vec3} {p pi : Vec3 → ℝ}
    (hV : ContDiff ℝ 2 V) (hp : ContDiff ℝ 2 p) (hpi : ContDiff ℝ 2 pi)
    (hdivV : ∀ x, divergence V x = 0)
    (hP : ∀ x, divergence (gradient p) x =
      -LinearMap.trace ℝ Vec3 ((fderiv ℝ u x).comp (fderiv ℝ u x)).toLinearMap)
    (hR : ∀ x, W x + fderiv ℝ V x (V x) + gradient pi x = R x)
    (x : Vec3) (hW : DifferentiableAt ℝ W x) (hdivW : divergence W x = 0) :
    divergence (gradient (fun y => p y - pi y)) x =
      -(LinearMap.trace ℝ Vec3 ((fderiv ℝ u x).comp (fderiv ℝ u x)).toLinearMap -
        LinearMap.trace ℝ Vec3 ((fderiv ℝ V x).comp (fderiv ℝ V x)).toLinearMap) -
      divergence R x := by
  let adv (y : Vec3) := fderiv ℝ V y (V y)
  have hA : DifferentiableAt ℝ adv x :=
    ((hV.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).clm_apply
      (hV.differentiable (by norm_num) x)
  have hdiffGrad (f : Vec3 → ℝ) (hf : ContDiff ℝ 2 f) :
      DifferentiableAt ℝ (gradient f) x :=
    (((InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp
      (hf.fderiv_right (m := 1) (by norm_num))).differentiable (by norm_num) x)
  have hGradSub : gradient (fun y => p y - pi y) =
      (fun y => gradient p y - gradient pi y) := by
    funext y
    unfold gradient
    rw [fderiv_fun_sub (hp.differentiable (by norm_num) y)
      (hpi.differentiable (by norm_num) y), map_sub]
  have hMomentum : (fun y => W y + adv y + gradient pi y) = R := funext hR
  -- the divergence of the momentum identity: `div R = tr((∇V)²) + Δπ`, because `div W = 0`
  have hDiv : divergence R x =
      LinearMap.trace ℝ Vec3 ((fderiv ℝ V x).comp (fderiv ℝ V x)).toLinearMap +
        divergence (gradient pi) x := by
    have hWA : DifferentiableAt ℝ (fun y => W y + adv y) x := hW.add hA
    rw [← hMomentum, divergence_fun_add_pressureSlice hWA (hdiffGrad pi hpi),
      divergence_fun_add_pressureSlice hW hA, hdivW, zero_add]
    exact congrArg (fun y => y + divergence (gradient pi) x)
      (divergence_advection_eq_trace_square hV hdivV x)
  rw [hGradSub, divergence_fun_sub_pressureSlice (hdiffGrad p hp) (hdiffGrad pi hpi), hP]
  linarith

/-- The cutoff pressure estimate with the scalar source obtained from the divergence-free momentum
slice and pressure equation. Let `v` be divergence free of class `C²`, let `w` be differentiable and
divergence free with `w + (v·∇)v + ∇π = R`, and let `p` satisfy `Δp = -tr((∇u)²)`, with `p` and `π`
of class `C²` and `p - π` periodic. Let `U`, `V`, `DR`, `H` be matrix fields of class `C^{0,1/2}` on
the torus that represent `∇u`, `∇v`, `∇R` and the Hessian of `p - π`. Then
`‖H‖ ≤ ‖pressureHessianMultiplier‖ (6 ‖U - V‖ (‖U‖ + ‖V‖) + 3 ‖DR‖)`.

This is the bound for `‖D²(p - Π)‖` in (5.56) of the paper on one time slice, with `u` the truncated
velocity, `v` the approximate solution and `w` its time derivative.
`Euler.Torus.Induction.TruncatedChildStage` applies it to the truncated stage. The proof combines
`divergence_gradient_cutoffPressureDifference` with
`norm_cutoffPressureHessian_of_periodicPoisson_le`. -/
theorem norm_cutoffPressureHessian_of_residual_le
    (U V DR H : HalfHolder Labels RealOp)
    {u v w R : Vec3 → Vec3} {p pi : Vec3 → ℝ}
    (hv : ContDiff ℝ 2 v) (hp : ContDiff ℝ 2 p) (hpi : ContDiff ℝ 2 pi)
    (hper : SpatiallyPeriodic (fun x => p x - pi x))
    (pDiff : C(Labels, ℝ)) (hpDiff : ∀ x, pDiff (toUnitTorus x) = p x - pi x)
    (huRep : ∀ x, HalfHolder.eval (toUnitTorus x) U = fderiv ℝ u x)
    (hvRep : ∀ x, HalfHolder.eval (toUnitTorus x) V = fderiv ℝ v x)
    (hDR : ∀ x, HalfHolder.eval (toUnitTorus x) DR = fderiv ℝ R x)
    (hH : ∀ x, HalfHolder.eval (toUnitTorus x) H =
      fderiv ℝ (gradient (fun y => p y - pi y)) x)
    (hdivV : ∀ x, divergence v x = 0) (hw : Differentiable ℝ w)
    (hdivW : ∀ x, divergence w x = 0)
    (hP : ∀ x, divergence (gradient p) x =
      -LinearMap.trace ℝ Vec3 ((fderiv ℝ u x).comp (fderiv ℝ u x)).toLinearMap)
    (hR : ∀ x, w x + fderiv ℝ v x (v x) + gradient pi x = R x) :
    ‖H‖ ≤ ‖pressureHessianMultiplier‖ * (6 * ‖U - V‖ * (‖U‖ + ‖V‖) + 3 * ‖DR‖) := by
  apply norm_cutoffPressureHessian_of_periodicPoisson_le U V (U - V) DR H rfl
    (hp.sub hpi) hper pDiff hpDiff hH
  intro x
  rw [cutoffPressureDifferenceSource_eval, huRep, hvRep, hDR, ← divergence_eq_trace_fderiv]
  exact (divergence_gradient_cutoffPressureDifference hv hp hpi hdivV hP hR x
    (hw x) (hdivW x)).symm

end PressurePoisson

end

end TorusEuler
