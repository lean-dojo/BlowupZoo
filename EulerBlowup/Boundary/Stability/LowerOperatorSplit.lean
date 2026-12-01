/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.LowerOperatorTerms
public import EulerBlowup.Boundary.Velocity.HessianHolder
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The corrected-Hessian split of the lower order operator

## Motivation

The cylinder adds to the Boussinesq linear operator a lower order operator `𝓛_R`, made of the
remainder `u_R` of the 3D velocity (Part I (6.77)). Its `η` and `ξ` components are
`-∂ₖ(u_R·∇θ̄₀)`, `k = x, y`, and they contain second derivatives of the stream function. Which
of their terms need the Hölder estimate of the Hessian, and how small is the rest? (step 4 of
the Euler outline, the comparison of Part I, Section 6.4.4; question `bb-euler`)

## The idea

The remainder is `u_R = -(Ψ_y - a x₀) e + B₀`, `v_R = (Ψ_x - a x₁) e + B₁` with the main stream
`Ψ`, `a = Ψ_xy(0)`, `e = r^{-1/2} - 1` and regular parts `B₀`, `B₁` (Part I (6.46), (6.49)). The
only second derivatives of `Ψ` in `∂ₖ(u_R·∇θ̄₀)` come from `∂ₖ(Ψ_y - a x₀)` and `∂ₖ(Ψ_x - a x₁)`
against `e ∂ⱼθ̄₀`. With the corrected Hessian `H` of Part I, Lemma 6.12 (`correctedHessian`,
`∂ₖ∂ₗΨ = Hₗₖ + a mₗₖ + χ₀ b ∂ₖ∂ₗG`) the product rule gives

`∂ₖ(u_R·∇θ̄₀) = -H₁ₖ e ∂ₓθ̄₀ + H₀ₖ e ∂ᵧθ̄₀ + Tₖ`,

where the regular part `Tₖ` contains only first derivatives of `Ψ` (and the bounded quartic
jet). `Tₖ` is a sum of six products. Each factor has two-scale power bounds
`|f| ≤ C min(|x|, 1)^p max(|x|, 1)^q` (`IsPowerBoundOn`), and the exponents add in a product. On
`quadrantDisc ρ` the regular part has the exponents `(3, 1/3)` with the constant `K C_l M`: the
vanishing order of Part I, Section 6.4.4 near the origin and a growth below `|x|^{1/3}` far from
it.

## Main results

* `exists_lowerOperator_split`: there is `K ≥ 0` such that for `ν ≥ 2`, an `X₁` main source with
  `‖Ω‖_{X₁} ≤ M`, `ρ ≥ 1` and `C_l ρ ≤ 1/256`, the split holds on `quadrantDisc ρ` with `Tₖ` of
  exponents `(3, 1/3)` and constant `K C_l M` (all profiles with `P.Spec`, all truncation
  cutoffs, all supported rescaled streams).
* `partialDeriv_advectiveDerivative_eq`: the split at one point of `factorDomain C_l`, with the
  six terms of `Tₖ` written out (all decompositions of `u_R` with `B₀`, `B₁` differentiable at
  the point).
* `partialDeriv_mainStream_sub_eq`: `∂ₖ(Ψ_y - a x₀) = H₁ₖ + χ₀ b ∂ₖ∂_yG` and
  `∂ₖ(Ψ_x - a x₁) = H₀ₖ + χ₀ b ∂ₖ∂ₓG` on the open upper half-plane (all supported rescaled
  streams).

## Relations

The decomposition of `u_R` with the bounds of `B₀`, `B₁` is
`exists_velocityRemainder_decomposition` (`Velocity/RemainderDecomposition.lean`). The power
bounds of the factors are `exists_isPowerBoundOn_mainStream`,
`exists_isPowerBoundOn_cutoffQuarticHessian` and `isPowerBoundOn_inverseFactor_sub_one`
(`Velocity/RemainderPowerBounds.lean`) and `exists_isPowerBoundOn_truncatedProfile`
(`ProfileDerivatives.lean`); the coefficient `b` is bounded by `abs_coefficients_le`. The
formula `u_R·∇θ̄₀ = u_R ∂ₓθ̄₀ + v_R ∂ᵧθ̄₀` and the regularity of the truncated profile are in
`LowerOperatorTerms.lean`.

`exists_holder_partialDeriv_advectiveDerivative` and
`exists_abs_partialDeriv_advectiveDerivative_le` (`LowerOperatorHolder.lean`) use the split for
the Hölder and the pointwise bounds of the `η` and `ξ` components of `lowerOperator`. No other
module uses it.

## What stays open

The two products with the corrected Hessian are not estimated here; their Hölder bound is in
`LowerOperatorHolder.lean`. The constant `K` is not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Lemma 6.12, (6.46)-(6.49), (6.77),
  Section 6.4.4.
-/

@[expose] public section

noncomputable section

open Set Filter Metric Boussinesq.BoundaryBlowup PDE.Analysis PDE.Common
open SobolevSpace.Approximation (radialCutoff)
open scoped Topology

open PDE (contDiffAt_partialDeriv partialDeriv_add partialDeriv_sub)

open PDE (partialDeriv_const_smul partialDeriv_neg)

open PDE (partialDeriv_coord partialDeriv_mul)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

variable {c S M : ℝ} {ω φ : ℝ^2 → ℝ} {P : FrozenProfile} {χ : ℝ → ℝ} {ν : ℝ}

/-- `∂ₖ(Ψ_y - a x₀) = H₁ₖ + χ₀ b ∂ₖ∂_yG` and `∂ₖ(Ψ_x - a x₁) = H₀ₖ + χ₀ b ∂ₖ∂ₓG` on the open
upper half-plane. -/
theorem partialDeriv_mainStream_sub_eq (hS : IsSupportedRescaledStream c S ω φ) {x : ℝ^2}
    (hx : 0 < x 1) (j k : Fin 2) :
    (∂[k] (fun y ↦ (∂[1 - j] (mainStream c φ)) y -
        IncompressibleFlow.mixedCoefficient (mainSource c ω φ) * y j)) x =
      correctedHessian (radialCutoff 1) (mainSource c ω φ) (1 - j) k x +
        radialCutoff 1 x * IncompressibleFlow.quarticCoefficient (mainSource c ω φ) *
          GreenFunction.quarticHessian (1 - j) k x := by
  have hc := hS.scale_pos
  have hΨ2 := contDiff_mainStream hc hS.stream.contDiff
  have d1 : DifferentiableAt ℝ (∂[1 - j] (mainStream c φ)) x :=
    (hΨ2.partialDeriv (1 - j) (k := 1)).differentiable one_ne_zero x
  have dl : DifferentiableAt ℝ (fun y : ℝ^2 ↦
      IncompressibleFlow.mixedCoefficient (mainSource c ω φ) * y j) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x j).differentiableAt.const_mul _
  rw [partialDeriv_sub d1 dl, show (fun y : ℝ^2 ↦
      IncompressibleFlow.mixedCoefficient (mainSource c ω φ) * y j) =
      fun y ↦ IncompressibleFlow.mixedCoefficient (mainSource c ω φ) • y j from rfl,
    partialDeriv_const_smul, partialDeriv_coord,
    secondPartialDeriv_congr (mainStream_eventuallyEq hS hx) k (1 - j)]
  unfold correctedHessian
  fin_cases j <;> fin_cases k <;> simp

/-- **The split of `∂ₖ(u_R·∇θ̄₀)`** at a point of the domain, for a decomposition
`u_R = -(Ψ_y - a x₀) e + B₀`, `v_R = (Ψ_x - a x₁) e + B₁` with `B₀`, `B₁` differentiable there,
`e = w - 1`, `Eⱼ = e ∂ⱼθ̄₀`. -/
theorem partialDeriv_advectiveDerivative_eq (hS : IsSupportedRescaledStream c S ω φ)
    (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 1 ≤ ν) {B₀ B₁ : ℝ^2 → ℝ}
    (e0 : ∀ x, velocityRemainder c φ x 0 = -(((∂[1] (mainStream c φ)) x -
      IncompressibleFlow.mixedCoefficient (mainSource c ω φ) * x 0) *
        (inverseFactor c x - 1)) + B₀ x)
    (e1 : ∀ x, velocityRemainder c φ x 1 = ((∂[0] (mainStream c φ)) x -
      IncompressibleFlow.mixedCoefficient (mainSource c ω φ) * x 1) *
        (inverseFactor c x - 1) + B₁ x)
    {x : ℝ^2} (hx : x ∈ factorDomain c) (dB₀ : DifferentiableAt ℝ B₀ x)
    (dB₁ : DifferentiableAt ℝ B₁ x) (k : Fin 2) :
    (∂[k] (PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).2)) x =
      -(correctedHessian (radialCutoff 1) (mainSource c ω φ) 1 k x *
          ((inverseFactor c x - 1) * (∂[0] (truncatedProfile P χ ν).2) x)) +
        correctedHessian (radialCutoff 1) (mainSource c ω φ) 0 k x *
          ((inverseFactor c x - 1) * (∂[1] (truncatedProfile P χ ν).2) x) +
        (-(radialCutoff 1 x * IncompressibleFlow.quarticCoefficient (mainSource c ω φ) *
            GreenFunction.quarticHessian 1 k x *
              ((inverseFactor c x - 1) * (∂[0] (truncatedProfile P χ ν).2) x)) +
          radialCutoff 1 x * IncompressibleFlow.quarticCoefficient (mainSource c ω φ) *
            GreenFunction.quarticHessian 0 k x *
              ((inverseFactor c x - 1) * (∂[1] (truncatedProfile P χ ν).2) x) -
          ((∂[1] (mainStream c φ)) x -
            IncompressibleFlow.mixedCoefficient (mainSource c ω φ) * x 0) *
            (∂[k] (fun y ↦ (inverseFactor c y - 1) * (∂[0] (truncatedProfile P χ ν).2) y)) x +
          ((∂[0] (mainStream c φ)) x -
            IncompressibleFlow.mixedCoefficient (mainSource c ω φ) * x 1) *
            (∂[k] (fun y ↦ (inverseFactor c y - 1) * (∂[1] (truncatedProfile P χ ν).2) y)) x +
          (∂[k] (fun y ↦ B₀ y * (∂[0] (truncatedProfile P χ ν).2) y)) x +
          (∂[k] (fun y ↦ B₁ y * (∂[1] (truncatedProfile P χ ν).2) y)) x) := by
  have hc := hS.scale_pos
  set a := IncompressibleFlow.mixedCoefficient (mainSource c ω φ) with ha
  set Q₂ := (truncatedProfile P χ ν).2 with hQ₂
  have hΨ2 := contDiff_mainStream hc hS.stream.contDiff
  have dΨ' : ∀ j : Fin 2, DifferentiableAt ℝ (∂[j] (mainStream c φ)) x := fun j ↦
    (hΨ2.partialDeriv j (k := 1)).differentiable one_ne_zero x
  have dA : ∀ j : Fin 2, DifferentiableAt ℝ (fun y ↦ (∂[1 - j] (mainStream c φ)) y - a * y j) x :=
    fun j ↦ (dΨ' (1 - j)).sub ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x j).differentiableAt.const_mul a)
  have hreg := (contDiffAt_truncatedProfile_of_mem (c := c) hP hχ hν x hx).2
  have dq : ∀ j : Fin 2, DifferentiableAt ℝ (∂[j] Q₂) x := fun j ↦
    ((contDiffAt_partialDeriv 3 hreg j).differentiableAt (by norm_num))
  have de : DifferentiableAt ℝ (fun y ↦ inverseFactor c y - 1) x :=
    (differentiableAt_inverseFactor_of_mem hx).sub_const 1
  have dE : ∀ j : Fin 2, DifferentiableAt ℝ (fun y ↦ (inverseFactor c y - 1) * (∂[j] Q₂) y) x :=
    fun j ↦ de.fun_mul (dq j)
  have hV : PDE.advectiveDerivative (velocityRemainder c φ) Q₂ = fun y ↦
      -(((∂[1 - 0] (mainStream c φ)) y - a * y 0) * ((inverseFactor c y - 1) * (∂[0] Q₂) y)) +
        ((∂[1 - 1] (mainStream c φ)) y - a * y 1) * ((inverseFactor c y - 1) * (∂[1] Q₂) y) +
        B₀ y * (∂[0] Q₂) y + B₁ y * (∂[1] Q₂) y := by
    rw [advectiveDerivative_velocityRemainder_eq]
    funext y
    rw [e0, e1]
    simp only [show (1 : Fin 2) - 0 = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl]
    ring
  have d1 := ((dA 0).fun_mul (dE 0)).fun_neg
  have d2 := (dA 1).fun_mul (dE 1)
  have d3 := dB₀.fun_mul (dq 0)
  have d4 := dB₁.fun_mul (dq 1)
  rw [hV, partialDeriv_add ((d1.fun_add d2).fun_add d3) d4, partialDeriv_add (d1.fun_add d2) d3,
    partialDeriv_add d1 d2, show (fun y ↦ -(((∂[1 - 0] (mainStream c φ)) y - a * y 0) *
      ((inverseFactor c y - 1) * (∂[0] Q₂) y))) = -(fun y ↦ ((∂[1 - 0] (mainStream c φ)) y -
        a * y 0) * ((inverseFactor c y - 1) * (∂[0] Q₂) y)) from rfl, partialDeriv_neg,
    partialDeriv_mul (dA 0) (dE 0), partialDeriv_mul (dA 1) (dE 1),
    partialDeriv_mainStream_sub_eq hS hx.1 0 k, partialDeriv_mainStream_sub_eq hS hx.1 1 k]
  simp only [show (1 : Fin 2) - 0 = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl]
  ring

/-- **The corrected-Hessian split with the bounds of the regular part**: for `ν ≥ 2`, an `X₁`
main source with `‖Ω‖_{X₁} ≤ M`, `ρ ≥ 1` and `C_l ρ ≤ 1/256`, on `quadrantDisc ρ`
`∂ₖ(u_R·∇θ̄₀) = -H₁ₖ e ∂ₓθ̄₀ + H₀ₖ e ∂ᵧθ̄₀ + Tₖ` with `Tₖ` of exponents `(3, 1/3)` and constant
`K C_l M`, `K` independent of the data. It matters because the two products with the corrected
Hessian are the only terms of the `η` and `ξ` components of the lower order operator that need
the Hölder estimate of Part I, Lemma 6.12; the rest is small pointwise. Proof: the split at a
point (`partialDeriv_advectiveDerivative_eq`) for the decomposition of
`exists_velocityRemainder_decomposition`; each of the six terms of `Tₖ` is a product of
power-bounded factors. -/
theorem exists_lowerOperator_split (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃ν c S M ρ : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, 2 ≤ ν →
      IsSupportedRescaledStream c S ω φ → IsSource (mainSource c ω φ) M → 1 ≤ ρ →
      c * ρ ≤ 1 / 256 → ∀ k : Fin 2, ∃ T : ℝ^2 → ℝ,
        IsPowerBoundOn (quadrantDisc ρ) T 3 (1 / 3) (K * c * M) ∧
        ∀ x ∈ quadrantDisc ρ,
          (∂[k] (PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).2)) x =
            -(correctedHessian (radialCutoff 1) (mainSource c ω φ) 1 k x *
                ((inverseFactor c x - 1) * (∂[0] (truncatedProfile P χ ν).2) x)) +
              correctedHessian (radialCutoff 1) (mainSource c ω φ) 0 k x *
                ((inverseFactor c x - 1) * (∂[1] (truncatedProfile P χ ν).2) x) + T x := by
  obtain ⟨Kd, hKd, hD⟩ := exists_velocityRemainder_decomposition
  obtain ⟨CΨ, hCΨ, hΨ⟩ := exists_isPowerBoundOn_mainStream
  obtain ⟨KQ, hKQ, hQ⟩ := exists_isPowerBoundOn_truncatedProfile hP hχ
  obtain ⟨KG, hKG, hG⟩ := exists_isPowerBoundOn_cutoffQuarticHessian
  set Λ := (1 + KG) * (1 + KQ) * (1 + CΨ) * (1 + Kd) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    have h1 : 1 ≤ (1 + KG) * (1 + KQ) := by nlinarith
    have h2 : 1 ≤ (1 + KG) * (1 + KQ) * (1 + CΨ) := by nlinarith
    nlinarith
  have hGQ : KG * KQ ≤ Λ := by
    have h1 : KG * KQ ≤ (1 + KG) * (1 + KQ) := by nlinarith
    have h2 : (1 + KG) * (1 + KQ) ≤ (1 + KG) * (1 + KQ) * (1 + CΨ) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + KG) (by linarith : (0 : ℝ) ≤ 1 + KQ)]
    have h3 : (1 + KG) * (1 + KQ) * (1 + CΨ) ≤ Λ := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + KG)
        (by linarith : (0 : ℝ) ≤ 1 + KQ)) (by linarith : (0 : ℝ) ≤ 1 + CΨ)]
    linarith
  have hΨQ : CΨ * KQ ≤ Λ := by
    have h1 : CΨ * KQ ≤ (1 + KQ) * (1 + CΨ) := by nlinarith
    have h2 : (1 + KQ) * (1 + CΨ) ≤ Λ := by
      have : 0 ≤ (1 + KQ) * (1 + CΨ) := by positivity
      have e : Λ = (1 + KQ) * (1 + CΨ) * ((1 + KG) * (1 + Kd)) := by rw [hΛ]; ring
      have hf : 1 ≤ (1 + KG) * (1 + Kd) := by nlinarith
      rw [e]; exact le_mul_of_one_le_right this hf
    linarith
  have hdQ : Kd * KQ ≤ Λ := by
    have h1 : Kd * KQ ≤ (1 + KQ) * (1 + Kd) := by nlinarith
    have h2 : (1 + KQ) * (1 + Kd) ≤ Λ := by
      have : 0 ≤ (1 + KQ) * (1 + Kd) := by positivity
      have e : Λ = (1 + KQ) * (1 + Kd) * ((1 + KG) * (1 + CΨ)) := by rw [hΛ]; ring
      have hf : 1 ≤ (1 + KG) * (1 + CΨ) := by nlinarith
      rw [e]; exact le_mul_of_one_le_right this hf
    linarith
  refine ⟨10000 * Λ, by positivity, fun ν c S M ρ ω φ hν hS hΩ hρ hcρ k ↦ ?_⟩
  have hν1 : 1 ≤ ν := by linarith
  have hc := hS.scale_pos
  have hM := hΩ.nonneg
  have hcM : 0 ≤ c * M := mul_nonneg hc.le hM
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  have hU := quadrantDisc_subset_factorDomain hc hcρ
  have hUo := isOpen_factorDomain c
  obtain ⟨B₀, B₁, e0, e1, dB, hB₀, hB₁, hdB₀, hdB₁⟩ := hD hS hΩ hρ hcρ
  obtain ⟨-, hA0, hA1⟩ := hΨ hS hΩ (quadrantDisc ρ) fun x hx ↦ hx.2.1
  obtain ⟨-, -, hq0, hq1, hq00, hq10, hq01, hq11⟩ := hQ ν hν (quadrantDisc ρ)
    fun x hx ↦ ⟨hx.1, hx.2.1⟩
  have he := isPowerBoundOn_inverseFactor_sub_one hc hcρ
  have hde := isPowerBoundOn_partialDeriv_inverseFactor_sub_one hc hρ hcρ k
  -- the coefficient of the quartic term
  set b := IncompressibleFlow.quarticCoefficient (mainSource c ω φ) with hbdef
  have hagrow : weightedNorm (mainSource c ω φ) (growWeight 0) ≤ ENNReal.ofReal M :=
    (le_max_right _ _ |>.trans (le_max_left _ _)).trans hΩ.norm_le
  have hb : |b| ≤ 77 * M := (abs_coefficients_le hM hΩ.continuousOn hΩ.odd hagrow).2
  -- differentiability on the domain
  set Q₂ := (truncatedProfile P χ ν).2 with hQ₂
  have hreg := contDiffAt_truncatedProfile_of_mem (c := c) hP hχ hν1
  have dq : ∀ j : Fin 2, ∀ y ∈ factorDomain c, DifferentiableAt ℝ (∂[j] Q₂) y := fun j y hy ↦
    ((contDiffAt_partialDeriv 3 (hreg y hy).2 j).differentiableAt (by norm_num))
  have de : ∀ y ∈ factorDomain c, DifferentiableAt ℝ (fun y ↦ inverseFactor c y - 1) y :=
    fun y hy ↦ (differentiableAt_inverseFactor_of_mem hy).sub_const 1
  -- the classes of the factors
  have hqk0 : IsPowerBoundOn (quadrantDisc ρ) (∂[k] (∂[0] Q₂)) 0 (-(5 / 3)) KQ := by
    fin_cases k
    · exact hq00
    · exact hq10.mono hs (by norm_num) le_rfl le_rfl
  have hqk1 : IsPowerBoundOn (quadrantDisc ρ) (∂[k] (∂[1] Q₂)) 1 (-(5 / 3)) KQ := by
    fin_cases k
    · exact hq01
    · exact hq11
  have hE0 : IsPowerBoundOn (quadrantDisc ρ) (fun y ↦ (inverseFactor c y - 1) * (∂[0] Q₂) y) 2
      (1 / 3) (16 * c * KQ) :=
    (he.mul hq0 hs).of_eq (fun _ ↦ rfl) (by norm_num) (by norm_num) (by ring)
  have hE1 : IsPowerBoundOn (quadrantDisc ρ) (fun y ↦ (inverseFactor c y - 1) * (∂[1] Q₂) y) 3
      (1 / 3) (16 * c * KQ) :=
    (he.mul hq1 hs).of_eq (fun _ ↦ rfl) (by norm_num) (by norm_num) (by ring)
  have hdE0 := IsPowerBoundOn.partialDeriv_mul hUo hU hs de (dq 0) k hde hq0 he hqk0
    (p := 1) (q := -(2 / 3)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdE1 := IsPowerBoundOn.partialDeriv_mul hUo hU hs de (dq 1) k hde hq1 he hqk1
    (p := 2) (q := -(2 / 3)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hGk : ∀ j : Fin 2, IsPowerBoundOn (quadrantDisc ρ)
      (fun x ↦ radialCutoff 1 x * GreenFunction.quarticHessian j k x) 2 0 KG :=
    fun j ↦ hG (quadrantDisc ρ) hs j k
  -- the six terms
  have t1 : IsPowerBoundOn (quadrantDisc ρ) (fun x ↦ radialCutoff 1 x * b *
      GreenFunction.quarticHessian 1 k x * ((inverseFactor c x - 1) * (∂[0] Q₂) x)) 3 (1 / 3)
      (3000 * Λ * c * M) :=
    (((hGk 1).mul hE0 hs).const_mul b).of_eq (fun x ↦ by ring) rfl rfl rfl |>.mono hs
      (by norm_num) (by norm_num) (by
        calc |b| * (2 * KG * (16 * c * KQ)) = 32 * c * (|b| * (KG * KQ)) := by ring
          _ ≤ 32 * c * (77 * M * Λ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hb hGQ (by positivity) (by positivity))
                (by positivity)
          _ ≤ 3000 * Λ * c * M := by nlinarith only [mul_nonneg hcM (by linarith : (0 : ℝ) ≤ Λ)])
  have t2 : IsPowerBoundOn (quadrantDisc ρ) (fun x ↦ radialCutoff 1 x * b *
      GreenFunction.quarticHessian 0 k x * ((inverseFactor c x - 1) * (∂[1] Q₂) x)) 3 (1 / 3)
      (3000 * Λ * c * M) :=
    (((hGk 0).mul hE1 hs).const_mul b).of_eq (fun x ↦ by ring) rfl rfl rfl |>.mono hs
      (by norm_num) (by norm_num) (by
        calc |b| * (2 * KG * (16 * c * KQ)) = 32 * c * (|b| * (KG * KQ)) := by ring
          _ ≤ 32 * c * (77 * M * Λ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hb hGQ (by positivity) (by positivity))
                (by positivity)
          _ ≤ 3000 * Λ * c * M := by nlinarith only [mul_nonneg hcM (by linarith : (0 : ℝ) ≤ Λ)])
  have t3 := (hA0.mul hdE0 hs).mono hs (by norm_num : (3 : ℝ) ≤ 3 + 1)
    (by norm_num : (1 + -(2 / 3) : ℝ) ≤ 1 / 3) (C' := 1000 * Λ * c * M) (by
      calc 2 * (CΨ * M) * (2 * (54 * c) * KQ + 2 * (8 * c) * KQ) = 248 * (c * M) * (CΨ * KQ) := by
            ring
        _ ≤ 248 * (c * M) * Λ := mul_le_mul_of_nonneg_left hΨQ (by positivity)
        _ ≤ 1000 * Λ * c * M := by nlinarith only [mul_nonneg hcM (by linarith : (0 : ℝ) ≤ Λ)])
  have t4 := (hA1.mul hdE1 hs).mono hs (by norm_num : (3 : ℝ) ≤ 3 + 2)
    (by norm_num : (1 + -(2 / 3) : ℝ) ≤ 1 / 3) (C' := 1000 * Λ * c * M) (by
      calc 2 * (CΨ * M) * (2 * (54 * c) * KQ + 2 * (8 * c) * KQ) = 248 * (c * M) * (CΨ * KQ) := by
            ring
        _ ≤ 248 * (c * M) * Λ := mul_le_mul_of_nonneg_left hΨQ (by positivity)
        _ ≤ 1000 * Λ * c * M := by nlinarith only [mul_nonneg hcM (by linarith : (0 : ℝ) ≤ Λ)])
  have t5 := (IsPowerBoundOn.partialDeriv_mul hUo hU hs (fun y hy ↦ (dB y hy).1) (dq 0) k
    (hdB₀ k) hq0 hB₀ hqk0 (p := 3) (q := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mono hs le_rfl le_rfl (C' := 1000 * Λ * c * M) (by
      calc 2 * (Kd * c * M) * KQ + 2 * (Kd * c * M) * KQ = 4 * (c * M) * (Kd * KQ) := by ring
        _ ≤ 4 * (c * M) * Λ := mul_le_mul_of_nonneg_left hdQ (by positivity)
        _ ≤ 1000 * Λ * c * M := by nlinarith only [mul_nonneg hcM (by linarith : (0 : ℝ) ≤ Λ)])
  have t6 := (IsPowerBoundOn.partialDeriv_mul hUo hU hs (fun y hy ↦ (dB y hy).2) (dq 1) k
    (hdB₁ k) hq1 hB₁ hqk1 (p := 3) (q := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mono hs le_rfl le_rfl (C' := 1000 * Λ * c * M) (by
      calc 2 * (Kd * c * M) * KQ + 2 * (Kd * c * M) * KQ = 4 * (c * M) * (Kd * KQ) := by ring
        _ ≤ 4 * (c * M) * Λ := mul_le_mul_of_nonneg_left hdQ (by positivity)
        _ ≤ 1000 * Λ * c * M := by nlinarith only [mul_nonneg hcM (by linarith : (0 : ℝ) ≤ Λ)])
  refine ⟨_, (((((t1.neg.add t2).sub t3).add t4).add t5).add t6).mono hs le_rfl le_rfl
    (le_of_eq (by ring)), fun x hx ↦ ?_⟩
  exact partialDeriv_advectiveDerivative_eq hS hP hχ hν1 e0 e1 (hU hx) (dB x (hU hx)).1
    (dB x (hU hx)).2 k

end Euler.BoundaryBlowup
