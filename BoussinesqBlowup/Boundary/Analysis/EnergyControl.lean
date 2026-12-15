/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Certificates
import BoussinesqBlowup.Boundary.Analysis.EnergyBootstrap
import BoussinesqBlowup.Boundary.Analysis.HolderGap

/-!
# Pointwise bounds and the velocity control by the energy `E₁`

## Motivation

What does a bound of the energy `E₁` give at one point of the quadrant, and how does `E₁` bound
the quantity by which the velocity tables control the velocity? How does `E₃` bound the
functionals of the velocity approximation? (step 4 of the outline, the bootstrap; question
`bb-steps`)

## The idea

The energy `E₁(W₁) = max(maxᵢ ‖W₁ᵢ φᵢ‖, τ₁⁻¹ max([ω₁ ψ₁]_{g₁}, √2 ‖ω₁ φ₄‖))` of Chen and Hou,
Part I (5.25), controls the weighted components pointwise and, through the conversion (5.26) of
its Hölder part, the control
`max(‖ω₁ φ₁‖, s max_j γ_j [ω₁ ψ₁]_{C^{1/2}_{x_j}(ℝ²₊)})` of the velocity tables of Part II,
Lemma 2.3. These are the inputs of the weighted estimates of Part I, Section 5.3 ((5.17), (5.18),
(5.27)-(5.29)) and of their analogues for the growing weights and the Hölder seminorms.

The pointwise bounds are the definition of a supremum, read at one point. For the control, the
conversion (5.26) gives `[ω₁ ψ₁]_{C_x^{1/2}(ℝ²₊)} ≤ τ₁ E₁` and
`[ω₁ ψ₁]_{C_y^{1/2}(ℝ²₊)} ≤ τ₁ g₁(0, 1)⁻¹ E₁` for a vorticity odd in `x₁`, so the Hölder part of
the control is at most `max(γ₁ τ₁, γ₂ τ₁ / g₁(0, 1)) E₁`. The values of `ω₁` below the boundary
play no role: the conversion is applied to the odd function equal to `ω₁` on the open upper
half-plane and to zero elsewhere, which has the same energy and the same seminorms there.

## Main results

* `decayWeight_pos`, `axisWeight_pos`: the weights `φᵢ` and `φ₄` are positive on the quadrant;
  `velocityWeight_pos`, `velocityHolderWeight_pos`, `VelocityComponent.supWeight_pos`,
  `VelocityComponent.seminormWeight_pos`: the weights of the velocity are positive off the origin
  (all points, all components). `VelocityComponent.holderSwitch_le_one`: the switch `s_f` of
  Part II, Lemma 2.3 is at most one.
* `enorm_le_weightedNorm`, `weightedNorm_decayWeight_le_energy₁`,
  `abs_component_mul_decayWeight_le`, `abs_omega_mul_axisWeight_le`: `|W₁ᵢ φᵢ| ≤ E₁` and
  `|ω₁ φ₄| ≤ (τ₁/√2) E₁` at every point of the quadrant (all states with `E₁(W₁) ≤ E`).
* `energy₁_congr`: `E₁` depends only on the state on the quadrant (all pairs of states).
* `controlFactor`: `controlFactor γ = max(1, γ₁ τ₁, γ₂ τ₁ / g₁(0, 1))` (definition);
  `controlFactor_eq_one`: the factor is `1` for `γ ≤ (1/τ₁, g₁(0, 1)/τ₁)`.
* `velocityControl_le_max_energy₁`: with any weight `φ` the control is at most
  `max(‖ω₁ φ‖, controlFactor γ · E₁)` (all weights `φ`, all `γ`, all `s ≤ 1`, all `ω₁` odd in `x₁`
  on the closed upper half-plane).
* `functionalWeight_pos`, `abs_mul_functionalWeight_le`: the weight `φ_{M,1}` is positive on the
  quadrant, and `|ω| φ_{M,1} ≤ E` there if `E₃(ω, 0, 0) ≤ E`, Part I (5.65).
* `ofReal_abs_setIntegral_mul_le_energy₃`: `|∫_{ℝ²₊₊} ω p| ≤ c E₃(ω, 0, 0)` if
  `∫_{ℝ²₊₊} φ_{M,1}⁻¹ |p| ≤ c`, Part I (5.66) (all kernels `p`, all `ω` of finite `E₃`).
* `VelocityCertificates.functional_le`: `|aᵢ(ω)| ≤ cᵢ E₃(ω, 0, 0)` for the functionals of the
  velocity approximation (all `ω` odd in `x₁` of finite `E₃`).

## Relations

The control `velocityControl` and the weights of the velocity components are defined in
`Interfaces/Certificates.lean`, the energy in `Interfaces/Energy.lean`. The conversion (5.26) for
`E₁` is `directionalSeminorm_zero_le_energy₁` and `ofReal_mul_directionalSeminorm_one_le_energy₁`
of `Analysis/HolderGap.lean`; `holderWeight_pos` is from `Analysis/EnergyBootstrap.lean`.

The positivity lemmas are used by most modules of `Stability/` (`Stability/BudgetNonneg.lean`,
`Stability/NonlinearTables.lean`, `Stability/RelaxedTables.lean`, ...) and by
`EulerBlowup/Boundary/Stability/OnePointBounds.lean`. `Stability/DecayingWeights.lean` and
`Stability/HolderLinear.lean` use the pointwise bounds. `Stability/HolderLinear.lean` and
`Stability/RemainderTables.lean` use `velocityControl_le_max_energy₁` with
`controlFactor_eq_one` to bound the control of the velocity tables by the energy.

`VelocityCertificates.functional_le` is proved from the fields `functional_eq` and `kernel_le` of
`VelocityCertificates`, with the weight `functionalWeight` of `Interfaces/Weights.lean`;
`FiniteRank/CoefficientBounds.lean`, `Stability/VelocityFunctionals.lean` and
`EulerBlowup/Boundary/Stability/FiniteRankBounds.lean` use it.

## What stays open

Nothing in this module.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (5.25)-(5.29), (5.65)-(5.66).
-/

@[expose] public section

noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE.Common
open PDE (partialDerivWithin)
open scoped ENNReal NNReal

/-! ### Positivity of the weights -/

private theorem norm_pos_of_mem_quadrant {x : ℝ^2} (hx : x ∈ quadrant) : 0 < ‖x‖ :=
  norm_pos_iff.2 fun h ↦ by simp [h, quadrant] at hx

/-- The decaying weights `φᵢ` are positive on the quadrant. The estimates of the energy divide by
them. Proof: `φᵢ` is a sum of powers of `|x|` and of `|x₁|^{-1/2}` times such powers, with
nonnegative coefficients and a positive first coefficient. -/
theorem decayWeight_pos {x : ℝ^2} (i : Fin 3) (hx : x ∈ quadrant) : 0 < decayWeight i x := by
  have hnorm : 0 < ‖x‖ := norm_pos_of_mem_quadrant hx
  have hc : ∀ k, 0 ≤ (decayCoeff i k : ℝ) := by
    intro k; fin_cases i <;> fin_cases k <;> norm_num [decayCoeff]
  have hc0 : 0 < (decayCoeff i 0 : ℝ) := by fin_cases i <;> norm_num [decayCoeff]
  unfold decayWeight
  refine add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos (abs_pos.2 hx.1.ne') _)
    (Finset.sum_pos' (fun k _ ↦ mul_nonneg (hc _) (Real.rpow_nonneg hnorm.le _))
      ⟨0, Finset.mem_univ _, mul_pos (by simpa using hc0) (Real.rpow_pos_of_pos hnorm _)⟩))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc _) (Real.rpow_nonneg hnorm.le _))

/-- The weight `ρ₁₀ = |x|⁻³ + |x|^(-7/6)` is positive away from the origin. Proof: both powers of
`|x| > 0` are positive. -/
theorem velocityWeight_pos {x : ℝ^2} (hx : x ≠ 0) : 0 < velocityWeight x := by
  have h := norm_pos_iff.mpr hx
  unfold velocityWeight
  positivity

/-- The Hölder weight `ψ_u` of the velocity is positive away from the origin. Proof: both powers of
`|x| > 0` are positive. -/
theorem velocityHolderWeight_pos {x : ℝ^2} (hx : x ≠ 0) : 0 < velocityHolderWeight x := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.2 hx
  unfold velocityHolderWeight
  have := Real.rpow_pos_of_pos hnorm (-(5 / 2) : ℝ)
  have := Real.rpow_pos_of_pos hnorm (-(7 / 6) : ℝ)
  positivity

namespace VelocityComponent

/-- The sup weights `ρ_f` of the velocity remainders are positive away from the origin. Proof: by
cases, the weight is `ρ₁₀` or `ψ₁`. -/
theorem supWeight_pos {x : ℝ^2} (f : VelocityComponent) (hx : x ≠ 0) : 0 < f.supWeight x := by
  cases f
  · exact velocityWeight_pos hx
  · exact velocityWeight_pos hx
  all_goals exact holderWeight_pos 0 hx

/-- The Hölder weights `ψ_f` of the velocity quantities are positive away from the origin. Proof: by
cases, the weight is `ψ_u` or `ψ₁`. -/
theorem seminormWeight_pos {x : ℝ^2} (f : VelocityComponent) (hx : x ≠ 0) :
    0 < f.seminormWeight x := by
  cases f
  · exact velocityHolderWeight_pos hx
  · exact velocityHolderWeight_pos hx
  all_goals exact holderWeight_pos 0 hx

/-- The switch `s_f` of Part II, Lemma 2.3 is at most one. Proof: by cases, it is `0` or `1`. -/
theorem holderSwitch_le_one (f : VelocityComponent) : f.holderSwitch ≤ 1 := by
  cases f <;> simp [holderSwitch]

end VelocityComponent

/-- The axis weight `φ₄ = ψ₁ |x₁|^{-1/2}` is positive on the quadrant. Proof: both factors are
positive on the quadrant. -/
theorem axisWeight_pos {x : ℝ^2} (hx : x ∈ quadrant) : 0 < axisWeight x :=
  mul_pos (holderWeight_pos 0 (norm_pos_iff.1 (norm_pos_of_mem_quadrant hx)))
    (Real.rpow_pos_of_pos (abs_pos.2 hx.1.ne') _)

/-! ### Pointwise bounds from the energy `E₁` -/

variable {W₁ : PerturbationState} {E : ℝ}

/-- The weighted norms of `E₁` bound the weighted values on the quadrant. Proof: a value is at most
the supremum. -/
theorem enorm_le_weightedNorm {f ρ : ℝ^2 → ℝ} {x : ℝ^2} (hx : x ∈ quadrant) :
    ‖f x * ρ x‖ₑ ≤ weightedNorm f ρ :=
  le_iSup₂ (f := fun y (_ : y ∈ quadrant) ↦ ‖f y * ρ y‖ₑ) x hx

/-- `‖W₁ᵢ φᵢ‖ ≤ E₁`. Proof: this norm is one of the terms of the maximum that defines `E₁`. -/
theorem weightedNorm_decayWeight_le_energy₁ (W₁ : PerturbationState) (i : Fin 3) :
    weightedNorm (W₁.component i) (decayWeight i) ≤ energy₁ W₁ :=
  (le_iSup (fun i ↦ weightedNorm (W₁.component i) (decayWeight i)) i).trans (le_max_left _ _)

/-- **`|W₁ᵢ φᵢ| ≤ E₁` pointwise.** If `E₁(W₁) ≤ E`, then `|W₁ᵢ(x) φᵢ(x)| ≤ E` on the quadrant.
The weighted estimates of Part I, Section 5.3 start from it. Proof: a value is at most the
supremum `‖W₁ᵢ φᵢ‖`, which is one of the terms of `E₁`. -/
theorem abs_component_mul_decayWeight_le (hE : energy₁ W₁ ≤ ENNReal.ofReal E) (hE0 : 0 ≤ E)
    {x : ℝ^2} (hx : x ∈ quadrant) (i : Fin 3) : |W₁.component i x * decayWeight i x| ≤ E := by
  have h := (enorm_le_weightedNorm hx).trans
    ((weightedNorm_decayWeight_le_energy₁ W₁ i).trans hE)
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hE0] at h

/-- **`|ω₁ φ₄| ≤ (τ₁/√2) E₁` pointwise.** The axis term of `E₁` is `τ₁⁻¹ √2 ‖ω₁ φ₄‖`, Part I
(5.25). Proof: a value is at most the supremum, and the axis term is one of the terms of `E₁`. -/
theorem abs_omega_mul_axisWeight_le (hE : energy₁ W₁ ≤ ENNReal.ofReal E) (hE0 : 0 ≤ E)
    {x : ℝ^2} (hx : x ∈ quadrant) :
    |W₁.omega x * axisWeight x| ≤ holderCoupling / √2 * E := by
  have hτ : (0 : ℝ) < holderCoupling := by norm_num [holderCoupling]
  have hs : (0 : ℝ) < √2 := by positivity
  have h : ENNReal.ofReal (1 / holderCoupling * √2 * |W₁.omega x * axisWeight x|) ≤
      ENNReal.ofReal E := by
    refine le_trans ?_ ((le_max_right _ _).trans hE)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine mul_le_mul' le_rfl ?_
    refine le_trans ?_ (le_max_right _ _)
    refine mul_le_mul' le_rfl ?_
    rw [← Real.eNorm_eq_ofReal_abs]
    exact enorm_le_weightedNorm hx
  rw [ENNReal.ofReal_le_ofReal_iff hE0] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  have : |W₁.omega x * axisWeight x| * √2 = holderCoupling * (1 / holderCoupling * √2 *
      |W₁.omega x * axisWeight x|) := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left h hτ.le

/-! ### The control of the velocity tables -/

/-- The sup norm on a set depends only on the values on the set. -/
theorem supNormOn_congr {D : Set (ℝ^2)} {f g : ℝ^2 → ℝ} (h : EqOn f g D) :
    supNormOn D f = supNormOn D g := by
  unfold supNormOn
  exact iSup_congr fun x ↦ iSup_congr fun hx ↦ by rw [h hx]

/-- `E₁` depends only on the values of the state on the quadrant. It lets a state be changed
outside the quadrant. Proof: every term of `E₁` is a supremum over points of the quadrant. -/
theorem energy₁_congr {W W' : PerturbationState}
    (h : ∀ i, EqOn (W.component i) (W'.component i) quadrant) : energy₁ W = energy₁ W' := by
  have hn : ∀ (i : Fin 3) (ρ : ℝ^2 → ℝ),
      weightedNorm (W.component i) ρ = weightedNorm (W'.component i) ρ := fun i ρ ↦
    supNormOn_congr fun x hx ↦ by simp only [h i hx]
  have hω : weightedHolder 0 W.omega = weightedHolder 0 W'.omega :=
    HolderSpace.weightedSeminorm_congr fun x hx ↦ by
      simp only [show W.omega x = W'.omega x from h 0 hx]
  have hω' : weightedNorm W.omega axisWeight = weightedNorm W'.omega axisWeight := hn 0 _
  unfold energy₁
  rw [hω, hω']
  simp only [hn]

/-- The factor `max(1, γ₁ τ₁, γ₂ τ₁ / g₁(0, 1))` by which the control
`max(‖ω₁ φ₁‖, max_j γ_j [ω₁ ψ₁]_{C^{1/2}_{x_j}(ℝ²₊)})` of Part II, Lemma 2.3 is bounded by `E₁`,
through `[ω₁ ψ₁]_{C_x^{1/2}(ℝ²₊)} ≤ τ₁ E₁` and `[ω₁ ψ₁]_{C_y^{1/2}(ℝ²₊)} ≤ τ₁ g₁(0, 1)⁻¹ E₁`
(Part I (5.26)). -/
def controlFactor (γ : Fin 2 → ℝ) : ℝ :=
  max 1 (max (γ 0 * holderCoupling)
    (γ 1 * holderCoupling / holderGap 0 (EuclideanSpace.single 1 1)))

private theorem ofReal_mul_ofReal_le {p q : ℝ} :
    ENNReal.ofReal p * ENNReal.ofReal q ≤ ENNReal.ofReal (p * q) := by
  rcases le_or_gt 0 p with hp | hp
  · rw [ENNReal.ofReal_mul hp]
  · simp [ENNReal.ofReal_of_nonpos hp.le]

/-- With `γ₁ ≤ 1/τ₁` and `γ₂ ≤ g₁(0, 1)/τ₁` the control factor is one. Then the control of the
velocity tables is at most `max(‖ω₁ φ‖, E₁)`. Proof: both products in the maximum are at most
`1`. -/
theorem controlFactor_eq_one {γ : Fin 2 → ℝ}
    (hγ : γ 0 ≤ 1 / holderCoupling ∧
      γ 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling) :
    controlFactor γ = 1 := by
  have hτ : (0 : ℝ) < holderCoupling := by norm_num [holderCoupling]
  have hg : 0 < holderGap 0 (EuclideanSpace.single 1 1) :=
    anisotropicWeight_pos (fun j ↦ holderGapCoeff_pos 0 j) (by simp)
  have h0 : γ 0 * holderCoupling ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hγ.1 hτ.le
    rwa [one_div_mul_cancel hτ.ne'] at this
  have h1 : γ 1 * holderCoupling / holderGap 0 (EuclideanSpace.single 1 1) ≤ 1 := by
    rw [div_le_one hg]
    have := mul_le_mul_of_nonneg_right hγ.2 hτ.le
    rwa [div_mul_cancel₀ _ hτ.ne'] at this
  exact max_eq_left (max_le h0 h1)

/-- **The control of the velocity tables by the energy**, Part I (5.26) and (5.28). For a weight
`φ`, parameters `γ`, `s ≤ 1` and `ω₁` odd in `x₁` on the closed upper half-plane,
`max(‖ω₁ φ‖, s max_j γ_j [ω₁ ψ₁]_{C^{1/2}_{x_j}(ℝ²₊)}) ≤ max(‖ω₁ φ‖, controlFactor γ · E₁)`, so the
control is at most `max(‖ω₁ φ‖, E₁)` for `γ ≤ (1/τ₁, g₁(0, 1)/τ₁)` (`controlFactor_eq_one`) and at
most `controlFactor γ · E₁` for `φ = φ₁`. The values of `ω₁` below the boundary are irrelevant;
the conversion (5.26) is applied to the odd function equal to `ω₁` on the open upper half-plane
and to zero elsewhere. The bounds of the velocity by the tables are stated with this control, so
this theorem turns them into bounds by the energy. -/
theorem velocityControl_le_max_energy₁ (φ : ℝ^2 → ℝ) (hω : IsTangentiallyOdd W₁.omega)
    (γ : Fin 2 → ℝ) {s : ℝ≥0∞} (hs : s ≤ 1) :
    velocityControl γ s φ W₁.omega quadrant upperHalfPlane ≤
      max (weightedNorm W₁.omega φ) (ENNReal.ofReal (controlFactor γ) * energy₁ W₁) := by
  -- the function equal to `ω₁` on the open upper half-plane and to zero elsewhere is odd in `x₁`
  set ω' : ℝ^2 → ℝ := fun y ↦ if 0 < y 1 then W₁.omega y else 0 with hω'
  have hodd : IsOddUnderCoordinateReflection 0 ω' := by
    intro y
    have hy : (coordinateReflection (0 : Fin 2) y) 1 = y 1 :=
      coordinateReflection_apply_of_ne 0 1 (by decide) y
    simp only [hω', hy]
    split_ifs with h
    · exact hω y h.le
    · simp
  set W' : PerturbationState := ⟨ω', W₁.eta, W₁.xi⟩
  have hEq : ∀ y ∈ upperHalfPlane, ω' y = W₁.omega y := fun y hy ↦ by
    have hy' : 0 < y 1 := hy
    simp [hω', hy']
  -- it has the same energy `E₁` and the same seminorms on the upper half-plane
  have hE' : energy₁ W' = energy₁ W₁ := by
    refine energy₁_congr fun i y hy ↦ ?_
    fin_cases i
    · exact hEq y hy.2
    · rfl
    · rfl
  have hD : ∀ j : Fin 2,
      HolderSpace.directionalSeminorm j (1 / 2) upperHalfPlane
          (fun y ↦ W₁.omega y * holderWeight 0 y) =
        HolderSpace.directionalSeminorm j (1 / 2) upperHalfPlane
          (fun y ↦ W'.omega y * holderWeight 0 y) := fun j ↦
    HolderSpace.directionalSeminorm_congr fun y hy ↦ by simp only [W', hEq y hy]
  -- the conversion (5.26) for the odd function
  have h0 := directionalSeminorm_zero_le_energy₁ (W₁ := W') hodd
  have h1 := ofReal_mul_directionalSeminorm_one_le_energy₁ (W₁ := W') hodd
  rw [hE', ← hD] at h0 h1
  have hτ : (0 : ℝ) ≤ holderCoupling := by norm_num [holderCoupling]
  have hg : 0 < holderGap 0 (EuclideanSpace.single 1 1) :=
    anisotropicWeight_pos (fun j ↦ holderGapCoeff_pos 0 j) (by simp)
  -- each of the two directional terms is at most `controlFactor γ · E₁`
  have hj : ∀ j : Fin 2, ENNReal.ofReal (γ j) * HolderSpace.directionalSeminorm j (1 / 2)
      upperHalfPlane (fun y ↦ W₁.omega y * holderWeight 0 y) ≤
      ENNReal.ofReal (controlFactor γ) * energy₁ W₁ := by
    intro j
    fin_cases j
    · calc ENNReal.ofReal (γ 0) * HolderSpace.directionalSeminorm 0 (1 / 2) upperHalfPlane
            (fun y ↦ W₁.omega y * holderWeight 0 y)
          ≤ ENNReal.ofReal (γ 0) * (ENNReal.ofReal holderCoupling * energy₁ W₁) :=
            mul_le_mul' le_rfl h0
        _ = ENNReal.ofReal (γ 0) * ENNReal.ofReal holderCoupling * energy₁ W₁ := by ring
        _ ≤ ENNReal.ofReal (γ 0 * holderCoupling) * energy₁ W₁ :=
            mul_le_mul' (ofReal_mul_ofReal_le) le_rfl
        _ ≤ ENNReal.ofReal (controlFactor γ) * energy₁ W₁ :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal
              ((le_max_left _ _).trans (le_max_right _ _))) le_rfl
    · have h1' : HolderSpace.directionalSeminorm 1 (1 / 2) upperHalfPlane
            (fun y ↦ W₁.omega y * holderWeight 0 y) ≤
          ENNReal.ofReal (holderCoupling / holderGap 0 (EuclideanSpace.single 1 1)) *
            energy₁ W₁ := by
        have hinv : ENNReal.ofReal (1 / holderGap 0 (EuclideanSpace.single 1 1)) *
            ENNReal.ofReal (holderGap 0 (EuclideanSpace.single 1 1)) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hg.ne', ENNReal.ofReal_one]
        calc HolderSpace.directionalSeminorm 1 (1 / 2) upperHalfPlane
              (fun y ↦ W₁.omega y * holderWeight 0 y)
            = ENNReal.ofReal (1 / holderGap 0 (EuclideanSpace.single 1 1)) *
                (ENNReal.ofReal (holderGap 0 (EuclideanSpace.single 1 1)) *
                  HolderSpace.directionalSeminorm 1 (1 / 2) upperHalfPlane
                    (fun y ↦ W₁.omega y * holderWeight 0 y)) := by
              rw [← mul_assoc, hinv, one_mul]
          _ ≤ ENNReal.ofReal (1 / holderGap 0 (EuclideanSpace.single 1 1)) *
                (ENNReal.ofReal holderCoupling * energy₁ W₁) := mul_le_mul' le_rfl h1
          _ = ENNReal.ofReal (holderCoupling / holderGap 0 (EuclideanSpace.single 1 1)) *
                energy₁ W₁ := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              ring
      calc ENNReal.ofReal (γ 1) * HolderSpace.directionalSeminorm 1 (1 / 2) upperHalfPlane
            (fun y ↦ W₁.omega y * holderWeight 0 y)
          ≤ ENNReal.ofReal (γ 1) * (ENNReal.ofReal
              (holderCoupling / holderGap 0 (EuclideanSpace.single 1 1)) * energy₁ W₁) :=
            mul_le_mul' le_rfl h1'
        _ = ENNReal.ofReal (γ 1) * ENNReal.ofReal
              (holderCoupling / holderGap 0 (EuclideanSpace.single 1 1)) * energy₁ W₁ := by ring
        _ ≤ ENNReal.ofReal (γ 1 * (holderCoupling / holderGap 0 (EuclideanSpace.single 1 1))) *
              energy₁ W₁ := mul_le_mul' (ofReal_mul_ofReal_le) le_rfl
        _ ≤ ENNReal.ofReal (controlFactor γ) * energy₁ W₁ := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            rw [← mul_div_assoc]
            exact (le_max_right _ _).trans (le_max_right _ _)
  -- the switch `s ≤ 1` only decreases the Hölder part
  refine max_le_max le_rfl ?_
  calc s * ⨆ j : Fin 2, ENNReal.ofReal (γ j) * HolderSpace.directionalSeminorm j (1 / 2)
        upperHalfPlane (fun y ↦ W₁.omega y * holderWeight 0 y)
      ≤ 1 * ⨆ j : Fin 2, ENNReal.ofReal (γ j) * HolderSpace.directionalSeminorm j (1 / 2)
        upperHalfPlane (fun y ↦ W₁.omega y * holderWeight 0 y) := mul_le_mul' hs le_rfl
    _ ≤ ENNReal.ofReal (controlFactor γ) * energy₁ W₁ := by
        rw [one_mul]
        exact iSup_le hj

/-! ### The functionals of the velocity approximation -/

/-- The weight `φ_{M,1}` of (5.65) is positive on the quadrant. -/
theorem functionalWeight_pos {x : ℝ^2} (hx : x ∈ quadrant) : 0 < functionalWeight x :=
  lt_max_of_lt_left (decayWeight_pos 0 hx)

/-- **The pointwise control (5.65)** of the vorticity by `E₃`: if `E₃(ω, 0, 0) ≤ E`, then
`|ω| φ_{M,1} ≤ E` on the quadrant. Proof: `‖ω φ₁‖` and `τ₂ μ₄ ‖ω φ_{g,1}‖` are terms of `E₃`, and
a value is at most the supremum. -/
theorem abs_mul_functionalWeight_le {ω : ℝ^2 → ℝ} (hE : energy₃ ⟨ω, 0, 0⟩ ≤ ENNReal.ofReal E)
    (hE0 : 0 ≤ E) {x : ℝ^2} (hx : x ∈ quadrant) : |ω x| * functionalWeight x ≤ E := by
  have hμ : (0 : ℝ) ≤ growScale 0 := by norm_num [growScale]
  have h1 := (abs_component_mul_decayWeight_le
    (((le_max_left _ _).trans (le_max_left _ _)).trans hE) hE0 hx 0)
  have h2 : ENNReal.ofReal (growScale 0) * ‖ω x * growWeight 0 x‖ₑ ≤ ENNReal.ofReal E :=
    ((mul_le_mul' le_rfl (enorm_le_weightedNorm hx)).trans ((le_iSup (fun j : Fin 3 ↦
      ENNReal.ofReal (growScale j) * weightedNorm ((⟨ω, 0, 0⟩ : PerturbationState).component j)
        (growWeight j)) 0).trans (le_max_right _ _))).trans hE
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hμ, ENNReal.ofReal_le_ofReal_iff hE0,
    abs_mul] at h2
  simp only [PerturbationState.component, Matrix.cons_val_zero, abs_mul] at h1
  rw [functionalWeight, mul_max_of_nonneg _ _ (abs_nonneg _)]
  refine max_le ((mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans h1) ?_
  calc |ω x| * (growScale 0 * growWeight 0 x) ≤ growScale 0 * (|ω x| * |growWeight 0 x|) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)) hμ
    _ ≤ E := h2

/-- **Part I (5.66)**: a functional that is the integral against a kernel `p` over the quadrant is
bounded by `E₃`: if `∫_{ℝ²₊₊} φ_{M,1}⁻¹ |p| ≤ c`, then `|∫_{ℝ²₊₊} ω p| ≤ c E₃(ω, 0, 0)` for every
`ω` of finite energy. Proof: by (5.65), `|ω p| ≤ E₃ φ_{M,1}⁻¹ |p|` on the quadrant. -/
theorem ofReal_abs_setIntegral_mul_le_energy₃ {ω p : ℝ^2 → ℝ} {c : ℝ}
    (hc : ∫⁻ y in quadrant, ENNReal.ofReal (|p y| / functionalWeight y) ≤ ENNReal.ofReal c)
    (hfin : energy₃ ⟨ω, 0, 0⟩ < ⊤) :
    ENNReal.ofReal |∫ y in quadrant, ω y * p y| ≤ ENNReal.ofReal c * energy₃ ⟨ω, 0, 0⟩ := by
  set e := energy₃ ⟨ω, 0, 0⟩
  have hE : e ≤ ENNReal.ofReal e.toReal := (ENNReal.ofReal_toReal hfin.ne).ge
  have hE0 : 0 ≤ e.toReal := ENNReal.toReal_nonneg
  have hq : MeasurableSet quadrant :=
    (measurableSet_lt measurable_const (EuclideanSpace.proj 0).continuous.measurable).inter
      (measurableSet_lt measurable_const (EuclideanSpace.proj 1).continuous.measurable)
  have hpt : ∀ᵐ y ∂(MeasureTheory.volume.restrict quadrant), ‖ω y * p y‖ₑ ≤
      ENNReal.ofReal e.toReal * ENNReal.ofReal (|p y| / functionalWeight y) := by
    refine (MeasureTheory.ae_restrict_iff' hq).2 (Filter.Eventually.of_forall fun y hy ↦ ?_)
    rw [← ENNReal.ofReal_mul hE0, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, mul_div_assoc', le_div_iff₀ (functionalWeight_pos hy)]
    calc |ω y| * |p y| * functionalWeight y = |ω y| * functionalWeight y * |p y| := by ring
      _ ≤ e.toReal * |p y| := mul_le_mul_of_nonneg_right
          (abs_mul_functionalWeight_le hE hE0 hy) (abs_nonneg _)
  calc ENNReal.ofReal |∫ y in quadrant, ω y * p y| = ‖∫ y in quadrant, ω y * p y‖ₑ :=
        (Real.eNorm_eq_ofReal_abs _).symm
    _ ≤ ∫⁻ y in quadrant, ‖ω y * p y‖ₑ := MeasureTheory.eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y in quadrant, ENNReal.ofReal e.toReal *
          ENNReal.ofReal (|p y| / functionalWeight y) := MeasureTheory.lintegral_mono_ae hpt
    _ = ENNReal.ofReal e.toReal *
          ∫⁻ y in quadrant, ENNReal.ofReal (|p y| / functionalWeight y) :=
        MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal e.toReal * ENNReal.ofReal c := by gcongr
    _ = ENNReal.ofReal c * e := by rw [mul_comm, ENNReal.ofReal_toReal hfin.ne]

/-- **The bound of the functionals by the energy**, Part I (5.65)-(5.66):
`|aᵢ(ω)| ≤ cᵢ E₃(ω, 0, 0)` for every `ω` odd in `x₁` of finite energy. In particular it depends
only on the values of `ω` on the quadrant; (4.65) is the qualitative form. Proof: `aᵢ(ω)` is the
integral against the kernel `pᵢ` (`VelocityCertificates.functional_eq`), and
`∫ φ_{M,1}⁻¹ |pᵢ| ≤ cᵢ` (`VelocityCertificates.kernel_le`), so
`ofReal_abs_setIntegral_mul_le_energy₃` applies. -/
theorem VelocityCertificates.functional_le {A : VelocityApproximation} {b : VelocityBudget A}
    (h : VelocityCertificates A b) (i : Fin A.rank) (ω : ℝ^2 → ℝ) (hω : IsTangentiallyOdd ω)
    (hfin : energy₃ ⟨ω, 0, 0⟩ < ⊤) :
    ENNReal.ofReal |A.functional i ω| ≤ ENNReal.ofReal (b.functional i) * energy₃ ⟨ω, 0, 0⟩ := by
  rw [h.functional_eq i ω hω hfin]
  exact ofReal_abs_setIntegral_mul_le_energy₃ (h.kernel_le i) hfin

/-- Without normalizing the directional parameters, the decaying control costs at most
`controlFactor γ` times the energy. -/
theorem velocityControl_decayWeight_le_controlFactor_mul {γ : Fin 2 → ℝ}
    (hω : IsTangentiallyOdd W₁.omega) (hE : energy₃ W₁ ≤ ENNReal.ofReal E)
    (f : VelocityComponent) :
    velocityControl γ f.holderSwitch (velocityNormWeight 0) W₁.omega quadrant upperHalfPlane ≤
      ENNReal.ofReal (controlFactor γ * E) := by
  have hE₁ : energy₁ W₁ ≤ ENNReal.ofReal E :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hE
  have hfac : 1 ≤ controlFactor γ := le_max_left ..
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (controlFactor γ) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hfac
  rw [ENNReal.ofReal_mul (zero_le_one.trans hfac)]
  refine (velocityControl_le_max_energy₁ (velocityNormWeight 0) hω γ f.holderSwitch_le_one).trans
    (max_le ?_ (mul_le_mul' le_rfl hE₁))
  refine ((weightedNorm_decayWeight_le_energy₁ W₁ 0).trans hE₁).trans ?_
  simpa only [one_mul] using mul_le_mul' hone (le_refl (ENNReal.ofReal E))

/-- From `ofReal |a| ≤ ofReal C * N` and `N ≤ ofReal B` with `B ≥ 0`, `|a| ≤ max C 0 * B`. -/
private theorem abs_le_max_mul_of_ofReal_le {a C B : ℝ} {N : ℝ≥0∞} (hB : 0 ≤ B)
    (h : ENNReal.ofReal |a| ≤ ENNReal.ofReal C * N) (hN : N ≤ ENNReal.ofReal B) :
    |a| ≤ max C 0 * B := by
  have h' := h.trans (mul_le_mul' le_rfl hN)
  rcases le_total 0 C with hC | hC
  · rw [max_eq_left hC]
    rwa [← ENNReal.ofReal_mul hC, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hB)] at h'
  · rw [max_eq_right hC, zero_mul]
    rw [ENNReal.ofReal_of_nonpos hC, zero_mul] at h'
    exact ENNReal.ofReal_eq_zero.1 (le_antisymm h' zero_le)

/-- A finite real upper bound for the directional control turns the weighted supremum estimate
of Part II, Lemma 2.3 into a real inequality. The stored table need not be nonnegative. -/
theorem VelocityCertificates.sup_le_of_control {A : VelocityApproximation}
    {budget : VelocityBudget A}
    (cert : VelocityCertificates A budget) (f : VelocityComponent) (k : Fin 3)
    {ω ψ : ℝ^2 → ℝ} {x : ℝ^2} {cap : ℝ} (odd : IsTangentiallyOdd ω)
    (stream : IsHalfPlaneStream ω ψ) (point : x ∈ quadrant) (nonneg : 0 ≤ cap)
    (bound : velocityControl (budget.supGamma k) f.holderSwitch (velocityNormWeight k) ω
      quadrant upperHalfPlane ≤ ENNReal.ofReal cap) :
    |f.supWeight x * A.remainder ω ψ f x| ≤ max (budget.sup f k x) 0 * cap :=
  abs_le_max_mul_of_ofReal_le nonneg
    (cert.sup f k ω ψ odd stream (bound.trans_lt ENNReal.ofReal_lt_top) x point) bound

end Boussinesq.BoundaryBlowup
