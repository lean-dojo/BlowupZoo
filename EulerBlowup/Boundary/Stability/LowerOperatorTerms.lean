/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.RemainderDecomposition
public import EulerBlowup.Boundary.Stability.ProfileDerivatives
public import PDE.FDeriv.Reflection.Arithmetic

/-!
# The parity of the lower order operator

## Motivation

The weights of the energy carry the factor `|x₀|^{-1/2}`, which is singular on the axis
`x₀ = 0`. Do the terms of the lower order operator `𝓛_R`, which the cylinder adds to the
Boussinesq linear operator, vanish on the axis, as these weights need? (step 4 of the Euler
outline, the comparison of Part I, Section 6.4.4; question `bb-euler`)

## The idea

The terms of the lower order operator `𝓛_R` of Part I (6.77) are products of the velocity
remainder `(u_R, v_R)` and derivatives of the truncated profile `Q = (ω̄₀, θ̄₀)`. The argument is
a count of parities under the reflection `x₀ ↦ -x₀`. On the open set `factorDomain C_l`
(invariant under the reflection) the main stream and the correction profile are odd in `x₀`,
the integrating factor is even, `ω̄₀` is odd and `θ̄₀` even. A derivative in `x₀` changes the
parity, a derivative in `x₁` keeps it, and the parities multiply in a product. Hence `u_R` is
odd, `v_R` even, `u_R·∇ω̄₀` odd and `u_R·∇θ̄₀` even. An odd function vanishes on the axis, and
so does the `x₀`-derivative of an even one. On the axis this gives `u_R·∇ω̄₀ = 0` and
`∂ₓ(u_R·∇θ̄₀) = 0` everywhere, and `∂ᵧ(u_R·∇θ̄₀) = 0` below `ν`, where `∇θ̄₀ = 0` on the axis
(`θ̄(0, y) = 0`), so that `u_R·∇θ̄₀` vanishes along the axis. This is the vanishing of the
components of `𝓛_R` on the axis that the singular weights `|x₀|^{-1/2}` need.

## Main results

* `advectiveDerivative_velocityRemainder_axis`: at a point of the axis in `factorDomain C_l`,
  `u_R·∇ω̄₀ = 0` and `∂ₓ(u_R·∇θ̄₀) = 0`, and `∂ᵧ(u_R·∇θ̄₀) = 0` if `|x| < ν` (all profiles with
  `P.Spec`, all truncation cutoffs, all `ν ≥ 1`, all supported rescaled streams).
* `advectiveDerivative_velocityRemainder_parity`: on the domain `u_R·∇θ̄₀` is even and `u_R·∇ω̄₀`
  odd in `x₀` (the same scope).
* `velocityRemainder_parity`: on the domain `u_R` is odd and `v_R` even in `x₀` (all supported
  rescaled streams).
* `mainStream_parity`, `inverseFactor_parity`, `correctionProfile_parity`: the parities of the
  factors; `coordinateReflection_mem_factorDomain`: the domain is invariant.
* `advectiveDerivative_velocityRemainder_eq`: `u_R·∇f = u_R ∂ₓf + v_R ∂ᵧf` for every `f`.
* `contDiffAt_truncatedProfile_of_mem` and `differentiableAt_velocityRemainder`: the truncated
  profile is `C⁴` and the components of `u_R` are differentiable at the points of the domain.

## Relations

The parity of the main stream comes from `mainStream_eqOn_quadrantPotential`
(`Velocity/MainTerms.lean`) and the oddness of the quadrant potential. The parities of the
truncated profile are `isTangentiallyOdd_truncatedProfile_fst` and
`isTangentiallyEven_truncatedProfile_snd` (`TruncatedProfile.lean`); its regularity and
`∂ᵧθ̄₀ = 0` on the axis below `ν` are `exists_norm_iteratedFDeriv_truncatedProfile_le` and
`partialDeriv_one_truncatedProfile_snd_eq_zero` (`ProfileDerivatives.lean`). The rules for the
parity of sums, products and derivatives are those of `IsReflectionEigenfunctionOn` in PDEAtlas.

`LowerComparison.lean` uses the vanishing on the axis for the weighted sup norms of `𝓛_R` near
the axis. `LowerOperatorSplit.lean` and `LowerOperatorHolder.lean` use
`advectiveDerivative_velocityRemainder_eq` and `contDiffAt_truncatedProfile_of_mem`.

## What stays open

Nothing in this module beyond the hypothesis `P.Spec`. The vanishing of `∂ᵧ(u_R·∇θ̄₀)` on the
axis is proved only below `ν`: beyond `ν` the function `θ̄₀(0, y) = m_ν χ̃(y/ν)²` need not be
constant.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.46)-(6.49), (6.77),
  Section 6.4.4.
-/

@[expose] public section

noncomputable section

open Set Filter Metric Boussinesq.BoundaryBlowup PDE.Analysis PDE.Common
open scoped Topology

local notation "𝐑" => PDE.Common.coordinateReflection

open PDE (advectiveDerivative_eq_sum_mul_partialDeriv contDiffAt_partialDeriv)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

variable {c S : ℝ} {ω φ : ℝ^2 → ℝ}

/-- The domain is invariant under the reflection `x₀ ↦ -x₀`. -/
theorem coordinateReflection_mem_factorDomain {y : ℝ^2} (hy : y ∈ factorDomain c) :
    𝐑 0 y ∈ factorDomain c := by
  have e : (𝐑 0 y) 1 = y 1 := coordinateReflection_zero_apply_one y
  have er : radius c (𝐑 0 y) = radius c y := by simp only [radius, e]
  exact ⟨by rw [e]; exact hy.1, by rw [er]; exact hy.2⟩

/-- The main stream is odd in `x₀` on the domain. -/
theorem mainStream_parity (hS : IsSupportedRescaledStream c S ω φ) :
    IsReflectionEigenfunctionOn (factorDomain c) 0 (-1) (mainStream c φ) := fun y hy ↦ by
  have h1 := mainStream_eqOn_quadrantPotential hS (show 0 ≤ (𝐑 0 y) 1 from
    (coordinateReflection_mem_factorDomain hy).1.le)
  have h2 := mainStream_eqOn_quadrantPotential hS (show 0 ≤ y 1 from hy.1.le)
  rw [h1, h2, GreenFunction.quadrantPotential_coordinateReflection_zero]
  ring

/-- The integrating factor is even in `x₀`. -/
theorem inverseFactor_parity :
    IsReflectionEigenfunctionOn (factorDomain c) 0 1 (inverseFactor c) := fun y _ ↦ by
  have e : (𝐑 0 y) 1 = y 1 := coordinateReflection_zero_apply_one y
  simp only [inverseFactor, integratingFactor, radius, e, one_mul]

/-- The correction profile is odd in `x₀`. -/
theorem correctionProfile_parity {U : Set (ℝ^2)} :
    IsReflectionEigenfunctionOn U 0 (-1) correctionProfile := fun y _ ↦ by
  have e1 : (𝐑 0 y) 1 = y 1 := coordinateReflection_zero_apply_one y
  have e0 : (𝐑 0 y) 0 = -y 0 := coordinateReflection_apply_same 0 y
  have hr : SobolevSpace.Approximation.radialCutoff 1 (𝐑 0 y) =
      SobolevSpace.Approximation.radialCutoff 1 y :=
    SobolevSpace.Approximation.radialCutoff_even 1 0 y
  simp only [correctionProfile, e0, e1, hr]
  ring

/-- A tangentially odd or even function has the parity `∓1` on the domain. -/
private theorem parity_of_isTangentiallyOdd {f : ℝ^2 → ℝ} (hf : IsTangentiallyOdd f) :
    IsReflectionEigenfunctionOn (factorDomain c) 0 (-1) f := fun y hy ↦ by
  rw [hf y hy.1.le]; ring

private theorem parity_of_isTangentiallyEven {f : ℝ^2 → ℝ} (hf : IsTangentiallyEven f) :
    IsReflectionEigenfunctionOn (factorDomain c) 0 1 f := fun y hy ↦ by
  rw [hf y hy.1.le]; ring

private theorem mul_eps {f : ℝ^2 → ℝ} {U : Set (ℝ^2)} {ε ε' : ℝ}
    (h : IsReflectionEigenfunctionOn U 0 ε f) (hε : ε = ε') :
    IsReflectionEigenfunctionOn U 0 ε' f :=
  hε ▸ h

/-- **The parity of the velocity remainder**: on the domain `u_R` is odd and `v_R` even in
`x₀`. The parities of the transport terms of the lower order operator follow from it. Proof:
`u_R` and `v_R` are sums of products of the main stream, the stream correction, their first
derivatives and powers of the integrating factor; the parities of the factors multiply. -/
theorem velocityRemainder_parity (hS : IsSupportedRescaledStream c S ω φ) :
    IsReflectionEigenfunctionOn (factorDomain c) 0 (-1) (fun y ↦ velocityRemainder c φ y 0) ∧
      IsReflectionEigenfunctionOn (factorDomain c) 0 1 (fun y ↦ velocityRemainder c φ y 1) := by
  have hc := hS.scale_pos
  have hUo := isOpen_factorDomain c
  have hσ : ∀ y ∈ factorDomain c, 𝐑 0 y ∈ factorDomain c := fun _ hy ↦
    coordinateReflection_mem_factorDomain hy
  have hΨ := mainStream_parity hS
  have dΨ : DifferentiableOn ℝ (mainStream c φ) (factorDomain c) :=
    ((contDiff_mainStream hc hS.stream.contDiff).differentiable two_ne_zero).differentiableOn
  have hw := inverseFactor_parity (c := c)
  set k₂ := -(3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0)
  have hΨ₂ : IsReflectionEigenfunctionOn (factorDomain c) 0 (-1) (streamCorrection c φ) :=
    (correctionProfile_parity.const_mul k₂).congr fun _ ↦ rfl
  have dΨ₂ : DifferentiableOn ℝ (streamCorrection c φ) (factorDomain c) :=
    ((contDiff_streamCorrection c φ 1).differentiable one_ne_zero).differentiableOn
  have hΨ1 := hΨ.partialDeriv_of_ne hUo hσ dΨ (j := 1) (by decide)
  have hΨ0 := mul_eps (ε' := 1) (hΨ.partialDeriv_same hUo hσ dΨ) (by norm_num)
  have hΨ₂1 := hΨ₂.partialDeriv_of_ne hUo hσ dΨ₂ (j := 1) (by decide)
  have hΨ₂0 := mul_eps (ε' := 1) (hΨ₂.partialDeriv_same hUo hσ dΨ₂) (by norm_num)
  have he : IsReflectionEigenfunctionOn (factorDomain c) 0 1 (fun y ↦ inverseFactor c y - 1) :=
    hw.sub (IsReflectionEigenfunctionOn.const 1)
  have hw3 : IsReflectionEigenfunctionOn (factorDomain c) 0 1 (fun y ↦ inverseFactor c y ^ 3) :=
    mul_eps (ε' := 1) ((hw.mul hw).mul hw |>.congr fun y ↦ by ring) (by norm_num)
  refine ⟨?_, ?_⟩
  · have h := ((((hΨ1.mul he).neg).add ((hΨ.mul hw3).const_mul (c / 2))).sub
      (hΨ₂1.mul hw)).add ((hΨ₂.mul hw3).const_mul (c / 2))
    exact mul_eps (ε' := -1) (h.congr fun y ↦ by
      rw [show velocityRemainder c φ y 0 = -(∂[1] (mainStream c φ)) y * (inverseFactor c y - 1) +
        c / 2 * mainStream c φ y * inverseFactor c y ^ 3 -
        (∂[1] (streamCorrection c φ)) y * inverseFactor c y +
        c / 2 * streamCorrection c φ y * inverseFactor c y ^ 3 from rfl]
      ring) (by norm_num)
  · have h := (he.mul hΨ0).add (hΨ₂0.mul hw)
    exact mul_eps (ε' := 1) (h.congr fun y ↦ rfl) (by norm_num)

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν : ℝ}

/-- The truncated profile is `C⁴` at the points of the domain. -/
theorem contDiffAt_truncatedProfile_of_mem (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 1 ≤ ν) : ∀ y ∈ factorDomain c,
      ContDiffAt ℝ 4 (truncatedProfile P χ ν).1 y ∧
        ContDiffAt ℝ 4 (truncatedProfile P χ ν).2 y := by
  obtain ⟨K, -, hK⟩ := exists_norm_iteratedFDeriv_truncatedProfile_le hP hχ
  exact fun y hy ↦ ⟨(hK ν hν y hy.1).1, (hK ν hν y hy.1).2.1⟩

/-- **The parity of the transport terms**: on the domain `u_R·∇θ̄₀` is even and `u_R·∇ω̄₀` odd in
`x₀`. Proof: `u_R` is odd and `v_R` even (`velocityRemainder_parity`), `ω̄₀` is odd and `θ̄₀`
even, and a derivative in `x₀` changes the parity. -/
theorem advectiveDerivative_velocityRemainder_parity (hS : IsSupportedRescaledStream c S ω φ)
    (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 1 ≤ ν) :
    IsReflectionEigenfunctionOn (factorDomain c) 0 1
        (PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).2) ∧
      IsReflectionEigenfunctionOn (factorDomain c) 0 (-1)
        (PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).1) := by
  have hUo := isOpen_factorDomain c
  have hσ : ∀ y ∈ factorDomain c, 𝐑 0 y ∈ factorDomain c := fun _ hy ↦
    coordinateReflection_mem_factorDomain hy
  obtain ⟨hu0, hu1⟩ := velocityRemainder_parity hS
  have hreg := contDiffAt_truncatedProfile_of_mem (c := c) hP hχ hν
  have dQ1 : DifferentiableOn ℝ (truncatedProfile P χ ν).1 (factorDomain c) := fun y hy ↦
    ((hreg y hy).1.differentiableAt (by norm_num)).differentiableWithinAt
  have dQ2 : DifferentiableOn ℝ (truncatedProfile P χ ν).2 (factorDomain c) := fun y hy ↦
    ((hreg y hy).2.differentiableAt (by norm_num)).differentiableWithinAt
  have hQ1 : IsReflectionEigenfunctionOn (factorDomain c) 0 (-1) (truncatedProfile P χ ν).1 :=
    parity_of_isTangentiallyOdd (isTangentiallyOdd_truncatedProfile_fst hP)
  have hQ2 : IsReflectionEigenfunctionOn (factorDomain c) 0 1 (truncatedProfile P χ ν).2 :=
    parity_of_isTangentiallyEven (isTangentiallyEven_truncatedProfile_snd hP)
  have hQ10 := mul_eps (ε' := 1) (hQ1.partialDeriv_same hUo hσ dQ1) (by norm_num)
  have hQ11 := hQ1.partialDeriv_of_ne hUo hσ dQ1 (j := 1) (by decide)
  have hQ20 := hQ2.partialDeriv_same hUo hσ dQ2
  have hQ21 := hQ2.partialDeriv_of_ne hUo hσ dQ2 (j := 1) (by decide)
  have hadv : ∀ f : ℝ^2 → ℝ, PDE.advectiveDerivative (velocityRemainder c φ) f =
      fun y ↦ velocityRemainder c φ y 0 * (∂[0] f) y + velocityRemainder c φ y 1 * (∂[1] f) y :=
    fun f ↦ funext fun y ↦ by
      rw [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · rw [hadv]
    exact mul_eps (ε' := 1) ((hu0.mul hQ20).add (mul_eps (ε' := -1 * -1) (hu1.mul hQ21)
      (by norm_num))) (by norm_num)
  · rw [hadv]
    exact mul_eps (ε' := -1) ((hu0.mul hQ10).add (mul_eps (ε' := -1 * 1) (hu1.mul hQ11)
      (by norm_num))) (by norm_num)

/-- The components of the velocity remainder are differentiable on the domain. -/
theorem differentiableAt_velocityRemainder (hS : IsSupportedRescaledStream c S ω φ) {y : ℝ^2}
    (hy : y ∈ factorDomain c) (j : Fin 2) :
    DifferentiableAt ℝ (fun y ↦ velocityRemainder c φ y j) y := by
  have hc := hS.scale_pos
  have hΨ2 := contDiff_mainStream hc hS.stream.contDiff
  have dΨ := hΨ2.differentiable two_ne_zero y
  have dΨ' : ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] (mainStream c φ)) y := fun k ↦
    (hΨ2.partialDeriv k (k := 1)).differentiable one_ne_zero y
  have h2 := contDiff_streamCorrection c φ 2
  have d2 := (h2.differentiable two_ne_zero) y
  have d2' : ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] (streamCorrection c φ)) y := fun k ↦
    (h2.partialDeriv k (k := 1)).differentiable one_ne_zero y
  have dw := differentiableAt_inverseFactor_of_mem hy
  fin_cases j
  · change DifferentiableAt ℝ (fun y ↦ -(∂[1] (mainStream c φ)) y * (inverseFactor c y - 1) +
      c / 2 * mainStream c φ y * inverseFactor c y ^ 3 -
      (∂[1] (streamCorrection c φ)) y * inverseFactor c y +
      c / 2 * streamCorrection c φ y * inverseFactor c y ^ 3) y
    exact (((((dΨ' 1).fun_neg).fun_mul (dw.sub_const 1)).fun_add
      ((dΨ.const_mul _).fun_mul (dw.pow 3))).fun_sub ((d2' 1).fun_mul dw)).fun_add
      ((d2.const_mul _).fun_mul (dw.pow 3))
  · change DifferentiableAt ℝ (fun y ↦ (inverseFactor c y - 1) * (∂[0] (mainStream c φ)) y +
      (∂[0] (streamCorrection c φ)) y * inverseFactor c y) y
    exact ((dw.sub_const 1).fun_mul (dΨ' 0)).fun_add ((d2' 0).fun_mul dw)

/-- `u_R·∇f = u_R ∂ₓ f + v_R ∂ᵧ f`. -/
theorem advectiveDerivative_velocityRemainder_eq (f : ℝ^2 → ℝ) :
    PDE.advectiveDerivative (velocityRemainder c φ) f =
      fun y ↦ velocityRemainder c φ y 0 * (∂[0] f) y + velocityRemainder c φ y 1 * (∂[1] f) y :=
  funext fun y ↦ by rw [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two]

/-- **On the axis** `u_R·∇ω̄₀ = 0`, `∂ₓ(u_R·∇θ̄₀) = 0`, and `∂ᵧ(u_R·∇θ̄₀) = 0` below `ν`. These
are the terms of the lower order operator that carry the profile, and the weights of the energy
with the factor `|x₀|^{-1/2}` need their vanishing on the axis. Proof: an odd function and the
`x₀`-derivative of an even function vanish on the axis; below `ν` both `∂ₓθ̄₀` and `∂ᵧθ̄₀` vanish
on the axis, so `u_R·∇θ̄₀` is zero along it and its derivative along the axis is zero. -/
theorem advectiveDerivative_velocityRemainder_axis (hS : IsSupportedRescaledStream c S ω φ)
    (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 1 ≤ ν) {x : ℝ^2}
    (hx : x ∈ factorDomain c) (hx0 : x 0 = 0) :
    PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).1 x = 0 ∧
      (∂[0] (PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).2)) x = 0 ∧
      (‖x‖ < ν →
        (∂[1] (PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).2)) x =
          0) := by
  have hUo := isOpen_factorDomain c
  have hσ : ∀ y ∈ factorDomain c, 𝐑 0 y ∈ factorDomain c := fun _ hy ↦
    coordinateReflection_mem_factorDomain hy
  obtain ⟨hV, hV₀⟩ := advectiveDerivative_velocityRemainder_parity hS hP hχ hν
  have hreg := contDiffAt_truncatedProfile_of_mem (c := c) hP hχ hν
  have dq : ∀ y ∈ factorDomain c, ∀ j : Fin 2,
      DifferentiableAt ℝ (∂[j] (truncatedProfile P χ ν).2) y := fun y hy j ↦
    ((contDiffAt_partialDeriv 3 (hreg y hy).2 j).differentiableAt (by norm_num))
  have dV : ∀ y ∈ factorDomain c, DifferentiableAt ℝ
      (PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).2) y := by
    intro y hy
    rw [advectiveDerivative_velocityRemainder_eq]
    exact ((differentiableAt_velocityRemainder hS hy 0).fun_mul (dq y hy 0)).fun_add
      ((differentiableAt_velocityRemainder hS hy 1).fun_mul (dq y hy 1))
  refine ⟨hV₀.eq_zero_of_apply_eq_zero hx hx0,
    (mul_eps (ε' := -1) (hV.partialDeriv_same hUo hσ fun y hy ↦ (dV y hy).differentiableWithinAt)
      (by norm_num)).eq_zero_of_apply_eq_zero hx hx0, fun hxν ↦ ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν
  have dQ2 : DifferentiableOn ℝ (truncatedProfile P χ ν).2 (factorDomain c) := fun y hy ↦
    ((hreg y hy).2.differentiableAt (by norm_num)).differentiableWithinAt
  have hQ20 : IsReflectionEigenfunctionOn (factorDomain c) 0 (-1)
      (∂[0] (truncatedProfile P χ ν).2) :=
    mul_eps ((parity_of_isTangentiallyEven (isTangentiallyEven_truncatedProfile_snd hP)
      (c := c)).partialDeriv_same hUo hσ dQ2) (by norm_num)
  refine partialDeriv_eq_zero_of_eqOn_hyperplane (U := factorDomain c ∩ ball 0 ν)
    (by decide) (hUo.inter isOpen_ball) (fun y hy hy0 ↦ ?_) ⟨hx, mem_ball_zero_iff.2 hxν⟩ hx0
    (dV x hx)
  rw [advectiveDerivative_velocityRemainder_eq]
  dsimp only
  rw [hQ20.eq_zero_of_apply_eq_zero hy.1 hy0,
    partialDeriv_one_truncatedProfile_snd_eq_zero hP hχ hν0 hy0 hy.1.1
      (mem_ball_zero_iff.1 hy.2)]
  ring

end Euler.BoundaryBlowup
