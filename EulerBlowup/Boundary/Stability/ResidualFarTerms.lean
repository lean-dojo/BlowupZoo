/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ResidualFarCriteria
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets

/-!
# The terms of the jet-corrected lower order part away from the origin

## Motivation

The criteria for the norms `Xᵢ` away from the origin take point bounds of the factors of a
term. What are the bounds of the factors of the lower order part of the residual difference:
the derivatives of the truncated profile, the ranges of the nonlinear modes, the velocity
difference of the two profiles and the geometric factor of the cylinder? (step 4 of the Euler
outline, the comparison of Part I, Sections 6.4.5 and 6.4.9; question `bb-euler`)

## The idea

The factors of the far part `(1 - ζ) R'` of the jet-corrected lower order part
`R' = F̄_R - Σₖ jₖ F̄_{χ,k}` of the residual difference (`residualLowerCorrected`):

* the point bounds of the truncated profile, its vanishing beyond `2ν` and on the axis
  (`exists_hasPointBounds_truncatedProfile`, `truncatedProfile_derivatives_eq_zero`,
  `truncatedProfile_axis`), and the point bounds of the ranges `F̄_{χ,k}`
  (`exists_hasPointBounds_nonlinearRange`);
* the profile velocity comparisons inside `|x| ≤ 2ν + 1` (`IsProfileVelocityComparison`) and the
  axis bound of `∂ₓ(δū)₁` from its oddness (`IsProfileVelocityComparison.abs_le_of_foot`);
* the forms of the components of `R'` on the open upper half-plane
  (`residualLowerCorrected_omega_eq`, `partialDeriv_temperatureResidualLower_eq`) and the bound of
  the jets (`abs_residualDifferenceJet_le`).

## Main results

* `IsProfileVelocityComparison P ν c ε Ψ` (definition): the profile velocity comparisons at the
  scale `c` inside `|x| ≤ 2ν + 1` with the error `ε`.
* `SplitHistory.exists_isProfileVelocityComparison`: for `γ ≤ 1/32` there are `K` and `ν₁` such
  that at every comparison time of a bootstrap history with `ν ≥ ν₁` and `δ ≤ ν₁⁻¹` the
  predicate holds with the error `K (δ + ν^{-γ})` (all profiles with `P.Spec`, all data,
  budgets, `χ` and `ν₂`).
* `IsProfileVelocityComparison.hasPointBounds_velocity`,
  `IsProfileVelocityComparison.hasPointBounds_wallFactor`,
  `IsProfileVelocityComparison.abs_le_of_foot`: the point bounds `(2 ε ⟨x⟩, 2 ε)` of `δūₖ`, the
  bounds `(V₀, V₀ ⟨x⟩^{-1})` of `r⁻⁴ - 1` with `V₀ = 256 c (ν + 1)`, and
  `|∂ₓ(δū)₁(x)| ≤ 5 ε x₀^{1/2} ⟨x⟩^{1/6}` (all streams with the predicate).
* `exists_hasPointBounds_truncatedProfile`: uniformly in `ν ≥ 1`, on the open upper half-plane,
  `ω̄₀ ∈ (⟨x⟩^{-1/3}, ⟨x⟩^{-4/3})`, `∂ᵢω̄₀ ∈ (⟨x⟩^{-4/3}, ⟨x⟩^{-7/3})`,
  `∂ᵢθ̄₀ ∈ (⟨x⟩^{-2/3}, ⟨x⟩^{-5/3})`, `∂ⱼ∂ᵢθ̄₀ ∈ (⟨x⟩^{-5/3}, ⟨x⟩^{-8/3})`, up to one constant
  (all profiles with `P.Spec`, all truncation cutoffs); `truncatedProfile_derivatives_eq_zero`
  and `truncatedProfile_axis`: the vanishing beyond `2ν` and on the axis.
* `exists_hasPointBounds_nonlinearRange`: each range `F̄_{χ,k}` is smooth, vanishes beyond
  `|x| = 15`, has the point bounds `(C ⟨x⟩^{-2/3}, C ⟨x⟩^{-5/3})` and vanishes on the axis
  (three functions).
* `residualLowerCorrected_omega_eq`, `partialDeriv_temperatureResidualLower_eq`,
  `abs_residualDifferenceJet_le`: the expanded components of `R'` and `|jₖ| ≤ J ε`.
* `IsTangentiallyOdd.partialDeriv_zero_zero_axis`, `partialDeriv_eq_zero_of_forall_eq_zero`:
  two calculus lemmas.

## Relations

The two comparisons of the profile velocities are `exists_profileVelocityComparison`
(`InnerComparisons.lean`) and `exists_profileVelocityHolderComparison`
(`ProfileVelocityHolder.lean`). The decay of the profile comes from `P.Spec`, and the tails
from `ResidualTail.lean`. The lower order part and its jets are defined in
`ResidualComparison.lean`.

`ResidualFar.lean`, `FiniteRankLocalFar.lean` and `CouplingCross.lean` use
`IsProfileVelocityComparison` and its consequences. The bounds of the truncated profile and of
the ranges are used in the far and near parts of the residual, of the coupling source and of
the finite-rank comparison (`CouplingSource.lean`, `FiniteRankNonlocalFar.lean`,
`FiniteRankLocalNear.lean`, `ResidualNear.lean`).

## What stays open

Nothing in this module beyond the hypothesis `P.Spec`. The constants are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.81), (6.82), (6.87),
  Sections 6.4.5 and 6.4.9.
-/

@[expose] public noncomputable section

open PDE (advectiveDerivative_eq_sum_mul_partialDeriv contDiff_partialDeriv_of_succ
  partialDeriv_add partialDeriv_comp_coord partialDeriv_congr_nhds partialDeriv_mul
  partialDeriv_neg partialDeriv_sub)

open PDE (norm_fderiv_le_sum_norm_partialDeriv partialDeriv_const)

open EuclideanSpace (abs_apply_le_norm)
open Boussinesq (coordinateReflection_mem_upperHalfPlane)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open PDE (advectiveDerivative)
open SobolevSpace.Approximation (radialCutoff)
open scoped Topology ContDiff

set_option linter.missingDocs true

/-! ### The profile factors -/

section Profile

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- A function vanishing on an open set has vanishing partial derivatives there. -/
theorem partialDeriv_eq_zero_of_forall_eq_zero {f : ℝ^2 → ℝ} {U : Set (ℝ^2)}
    (hU : IsOpen U) (h : ∀ y ∈ U, f y = 0) (i : Fin 2) : ∀ y ∈ U, (∂[i] f) y = 0 := by
  intro y hy
  have hev : f =ᶠ[𝓝 y] fun _ ↦ 0 := Filter.eventuallyEq_of_mem (hU.mem_nhds hy) h
  rw [partialDeriv_congr_nhds i hev, partialDeriv_const]

/-- **The truncated profile vanishes near the points beyond `2ν`**, with its first and second
derivatives. -/
theorem truncatedProfile_derivatives_eq_zero (hχ : IsTruncationCutoff χ) {ν : ℝ} (hν : 0 < ν) :
    ∀ x : ℝ^2, 2 * ν < ‖x‖ →
      (truncatedProfile P χ ν).1 =ᶠ[𝓝 x] (fun _ ↦ 0) ∧
      (∀ i : Fin 2, ∂[i] (truncatedProfile P χ ν).1 =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      (∀ i : Fin 2, ∂[i] (truncatedProfile P χ ν).2 =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      ∀ i j : Fin 2, ∂[j] (∂[i] (truncatedProfile P χ ν).2) =ᶠ[𝓝 x] fun _ ↦ 0 := by
  intro x hx
  set U : Set (ℝ^2) := {y | 2 * ν < ‖y‖} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hxU : x ∈ U := hx
  have h1 : ∀ y ∈ U, (truncatedProfile P χ ν).1 y = 0 := fun y hy ↦
    (truncatedProfile_eq_zero hχ hν (le_of_lt hy)).1
  have h2 : ∀ y ∈ U, (truncatedProfile P χ ν).2 y = 0 := fun y hy ↦
    (truncatedProfile_eq_zero hχ hν (le_of_lt hy)).2
  have hd1 := partialDeriv_eq_zero_of_forall_eq_zero hUo h1
  have hd2 := partialDeriv_eq_zero_of_forall_eq_zero hUo h2
  refine ⟨Filter.eventuallyEq_of_mem (hUo.mem_nhds hxU) h1,
    fun i ↦ Filter.eventuallyEq_of_mem (hUo.mem_nhds hxU) (hd1 i),
    fun i ↦ Filter.eventuallyEq_of_mem (hUo.mem_nhds hxU) (hd2 i),
    fun i j ↦ Filter.eventuallyEq_of_mem (hUo.mem_nhds hxU)
      (partialDeriv_eq_zero_of_forall_eq_zero hUo (hd2 i) j)⟩

/-- `1 + 2 ᾱ₁ ≤ 1/3` and `ᾱ₁ ≤ -1/3`. -/
private theorem farFieldExponent_le (hP : P.Spec) : P.farFieldExponent ≤ -(1 / 3) :=
  hP.farFieldExponent_mem.2.le

/-- **Point bounds of the truncated profile**, uniform in `ν ≥ 1`, on the open upper half-plane:
`ω̄₀ ∈ (⟨x⟩^{-1/3}, ⟨x⟩^{-4/3})`, `∂ᵢω̄₀ ∈ (⟨x⟩^{-4/3}, ⟨x⟩^{-7/3})`,
`∂ᵢθ̄₀ ∈ (⟨x⟩^{-2/3}, ⟨x⟩^{-5/3})`, `∂ⱼ∂ᵢθ̄₀ ∈ (⟨x⟩^{-5/3}, ⟨x⟩^{-8/3})`, up to one constant:
the profile decay of `P.Spec` and the tails `ω̄₀ - ω̄`, `θ̄₀ - m_ν - θ̄`. -/
theorem exists_hasPointBounds_truncatedProfile (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ C, 0 ≤ C ∧ ∀ ν, 1 ≤ ν → ∀ x ∈ upperHalfPlane,
      PDE.HasPointBounds (truncatedProfile P χ ν).1 x (C * (1 + ‖x‖) ^ (-(1 / 3) : ℝ))
          (C * (1 + ‖x‖) ^ (-(4 / 3) : ℝ)) ∧
      (∀ i : Fin 2, PDE.HasPointBounds (∂[i] (truncatedProfile P χ ν).1) x
          (C * (1 + ‖x‖) ^ (-(4 / 3) : ℝ)) (C * (1 + ‖x‖) ^ (-(7 / 3) : ℝ))) ∧
      (∀ i : Fin 2, PDE.HasPointBounds (∂[i] (truncatedProfile P χ ν).2) x
          (C * (1 + ‖x‖) ^ (-(2 / 3) : ℝ)) (C * (1 + ‖x‖) ^ (-(5 / 3) : ℝ))) ∧
      ∀ i j : Fin 2, PDE.HasPointBounds (∂[j] (∂[i] (truncatedProfile P χ ν).2)) x
          (C * (1 + ‖x‖) ^ (-(5 / 3) : ℝ)) (C * (1 + ‖x‖) ^ (-(8 / 3) : ℝ)) := by
  obtain ⟨Ct, hCt, ht⟩ := exists_hasPointBounds_tails hP hχ
  obtain ⟨Cω, hω⟩ := hP.vorticity_decay
  obtain ⟨Cθ, hθ⟩ := hP.temperature_decay
  have hα := farFieldExponent_le hP
  set α := P.farFieldExponent
  refine ⟨max Cω 0 + max Cθ 0 + Ct, by positivity, fun ν hν x hx ↦ ?_⟩
  set C := max Cω 0 + max Cθ 0 + Ct with hC
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν
  have hn : {y : ℝ^2 | 0 ≤ y 1} ∈ 𝓝 x :=
    Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hx) fun y (hy : 0 < y 1) ↦ hy.le
  have hωc : ContDiffAt ℝ 4 P.vorticity x := hP.vorticity_regular.contDiffOn.contDiffAt hn
  have hθc : ContDiffAt ℝ 4 P.temperature x := hP.temperature_regular.contDiffOn.contDiffAt hn
  obtain ⟨hT1, hT1', hT2, hT2'⟩ := ht ν hν x hx
  have t0 := (show (0 : ℝ) < 1 + ‖x‖ by positivity)
  have t1 := (show (1 : ℝ) ≤ 1 + ‖x‖ by linarith [norm_nonneg x])
  set t := 1 + ‖x‖ with htdef
  -- powers of `t`
  have pw : ∀ a b : ℝ, a ≤ b → t ^ a ≤ t ^ b := fun a b h ↦ Real.rpow_le_rpow_of_exponent_le t1 h
  have hpos : ∀ a : ℝ, 0 ≤ t ^ a := fun a ↦ Real.rpow_nonneg t0.le a
  -- the decay bounds with nonnegative constants
  have dω : ∀ k : ℕ, k ≤ 3 → ‖iteratedFDeriv ℝ k P.vorticity x‖ ≤ max Cω 0 * t ^ (α - k) :=
    fun k hk ↦ (hω k hk x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos _))
  have dθ : ∀ k : ℕ, k ≤ 3 → ‖iteratedFDeriv ℝ k P.temperature x‖ ≤
      max Cθ 0 * t ^ (1 + 2 * α - k) :=
    fun k hk ↦ (hθ k hk x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos _))
  have hCω : max Cω 0 ≤ C := by rw [hC]; linarith [le_max_right Cθ 0]
  have hCθ : max Cθ 0 ≤ C := by rw [hC]; linarith [le_max_right Cω 0]
  have hCt' : Ct ≤ C := by rw [hC]; linarith [le_max_right Cθ 0, le_max_right Cω 0]
  -- the functions as profile plus tail
  have eQ₁ : (truncatedProfile P χ ν).1 = fun y ↦ P.vorticity y + vorticityTail P χ ν y := by
    funext y; rw [vorticityTail_eq]; ring
  have eQ₂ : (truncatedProfile P χ ν).2 = fun y ↦ temperatureTail P χ ν y +
      (truncationLevel P ν + P.temperature y) := by
    funext y; rw [temperatureTail_eq]; ring
  have hdiffω : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 4 P.vorticity y := fun y hy ↦
    hP.vorticity_regular.contDiffOn.contDiffAt
      (Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hy) fun z (hz : 0 < z 1) ↦ hz.le)
  have hdiffθ : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 4 P.temperature y := fun y hy ↦
    hP.temperature_regular.contDiffOn.contDiffAt
      (Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hy) fun z (hz : 0 < z 1) ↦ hz.le)
  have e1 : ∀ i : Fin 2, EqOn (∂[i] (truncatedProfile P χ ν).1)
      (fun y ↦ (∂[i] P.vorticity) y + (∂[i] (vorticityTail P χ ν)) y) upperHalfPlane := by
    intro i y hy
    rw [eQ₁, partialDeriv_add ((hdiffω y hy).differentiableAt (by norm_num))
      ((contDiffAt_tails hP hχ hν0 hy).1.differentiableAt (by norm_num))]
  have e2 : ∀ i : Fin 2, EqOn (∂[i] (truncatedProfile P χ ν).2)
      (fun y ↦ (∂[i] (temperatureTail P χ ν)) y + (∂[i] P.temperature) y) upperHalfPlane := by
    intro i y hy
    have h2 : DifferentiableAt ℝ (fun z ↦ truncationLevel P ν + P.temperature z) y :=
      (differentiableAt_const _).add ((hdiffθ y hy).differentiableAt (by norm_num))
    rw [eQ₂, partialDeriv_add ((contDiffAt_tails hP hχ hν0 hy).2.differentiableAt (by norm_num))
      h2, partialDeriv_add (differentiableAt_const _)
        ((hdiffθ y hy).differentiableAt (by norm_num)), partialDeriv_const, zero_add]
  have e3 : ∀ i j : Fin 2, EqOn (∂[j] (∂[i] (truncatedProfile P χ ν).2))
      (fun y ↦ (∂[j] (∂[i] (temperatureTail P χ ν))) y + (∂[j] (∂[i] P.temperature)) y)
      upperHalfPlane := by
    intro i j y hy
    rw [PDE.eqOn_partialDeriv isOpen_upperHalfPlane (e2 i) j hy,
      partialDeriv_add (((contDiffAt_tails hP hχ hν0 hy).2.partialDeriv i (k := 3)
        (by norm_num)).differentiableAt (by norm_num))
        (((hdiffθ y hy).partialDeriv i (k := 3) (by norm_num)).differentiableAt (by norm_num))]
  have ev : ∀ {f g : ℝ^2 → ℝ}, EqOn f g upperHalfPlane → g =ᶠ[𝓝 x] f := fun h ↦
    Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) fun y hy ↦ (h hy).symm
  have dω0 : ‖iteratedFDeriv ℝ 0 P.vorticity x‖ ≤ max Cω 0 * t ^ α :=
    (dω 0 (by norm_num)).trans_eq (by congr 2; norm_num)
  have dω1 : ‖iteratedFDeriv ℝ 1 P.vorticity x‖ ≤ max Cω 0 * t ^ (α - 1) :=
    (dω 1 (by norm_num)).trans_eq (by congr 2; norm_num)
  have dω2 : ‖iteratedFDeriv ℝ 2 P.vorticity x‖ ≤ max Cω 0 * t ^ (α - 2) :=
    (dω 2 (by norm_num)).trans_eq (by congr 2)
  have dθ1 : ‖iteratedFDeriv ℝ 1 P.temperature x‖ ≤ max Cθ 0 * t ^ (2 * α) :=
    (dθ 1 (by norm_num)).trans_eq (by congr 2; norm_num)
  have dθ2 : ‖iteratedFDeriv ℝ 2 P.temperature x‖ ≤ max Cθ 0 * t ^ (2 * α - 1) :=
    (dθ 2 (by norm_num)).trans_eq (by congr 2; norm_num; ring)
  have dθ3 : ‖iteratedFDeriv ℝ 3 P.temperature x‖ ≤ max Cθ 0 * t ^ (2 * α - 2) :=
    (dθ 3 (by norm_num)).trans_eq (by congr 2; norm_num; ring)
  have hMω := le_max_right Cω 0
  have hMθ := le_max_right Cθ 0
  -- `a M t^e + b N t^f ≤ C t^g` from `e, f ≤ g` and `M + N ≤ C`
  have comb : ∀ {M N e f g : ℝ}, 0 ≤ M → 0 ≤ N → M + N ≤ C → e ≤ g → f ≤ g →
      M * t ^ e + N * t ^ f ≤ C * t ^ g := by
    intro M N e f g hM hN hMN he hf
    have h1 := mul_le_mul_of_nonneg_left (pw _ _ he) hM
    have h2 := mul_le_mul_of_nonneg_left (pw _ _ hf) hN
    nlinarith [hpos g]
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · -- `ω̄₀`
    have hω0 := (hasPointBounds_of_contDiffAt (hωc.of_le (by norm_num))).mono dω0 dω1
    rw [eQ₁]
    exact (hω0.add hT1).mono (comb hMω hCt (by linarith) hα hα)
      (comb hMω hCt (by linarith) (by linarith) (by linarith))
  · -- `∂ᵢω̄₀`
    have hω1 := (hasPointBounds_partialDeriv (hωc.of_le (by norm_num)) i).mono dω1 dω2
    exact ((hω1.add (hT1' i)).congr (ev (e1 i))).mono
      (comb hMω hCt (by linarith) (by linarith) (by linarith))
      (comb hMω hCt (by linarith) (by linarith) (by linarith))
  · -- `∂ᵢθ̄₀`
    have hθ1 := (hasPointBounds_partialDeriv (hθc.of_le (by norm_num)) i).mono dθ1 dθ2
    exact (((hT2 i).add hθ1).congr (ev (e2 i))).mono
      (comb hCt hMθ (by linarith) le_rfl (by linarith))
      (comb hCt hMθ (by linarith) le_rfl (by linarith))
  · -- `∂ⱼ∂ᵢθ̄₀`
    have hθ2 := (hasPointBounds_partialDeriv_partialDeriv (hθc.of_le (by norm_num)) i j).mono
      dθ2 dθ3
    exact (((hT2' i j).add hθ2).congr (ev (e3 i j))).mono
      (comb hCt hMθ (by linarith) le_rfl (by linarith))
      (comb hCt hMθ (by linarith) le_rfl (by linarith))

end Profile

/-! ### The axis and the ranges of the nonlinear modes -/

section Axis

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- **The truncated profile at the axis**: at a point `p` of the axis in the open upper
half-plane, `ω̄₀`, `∂ᵧω̄₀`, `∂ₓθ̄₀` and `∂ₓ∂ᵧθ̄₀` vanish by parity, and for `p₁ < ν`, where
`θ̄₀ = m_ν + θ̄` and `θ̄` vanishes on the axis, also `∂ᵧθ̄₀` and `∂ᵧ∂ᵧθ̄₀`. -/
theorem truncatedProfile_axis (hP : P.Spec) (hχ : IsTruncationCutoff χ) {ν : ℝ} (hν : 0 < ν)
    {p : ℝ^2} (hp0 : p 0 = 0) (hp1 : 0 < p 1) :
    (truncatedProfile P χ ν).1 p = 0 ∧ (∂[1] (truncatedProfile P χ ν).1) p = 0 ∧
      (∂[0] (truncatedProfile P χ ν).2) p = 0 ∧
      (∂[0] (∂[1] (truncatedProfile P χ ν).2)) p = 0 ∧
      (p 1 < ν → (∂[1] (truncatedProfile P χ ν).2) p = 0 ∧
        (∂[1] (∂[1] (truncatedProfile P χ ν).2)) p = 0) := by
  have hodd := isTangentiallyOdd_truncatedProfile_fst (χ := χ) (ν := ν) hP
  have heven := isTangentiallyEven_truncatedProfile_snd (χ := χ) (ν := ν) hP
  have hc : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 4 (truncatedProfile P χ ν).1 y ∧
      ContDiffAt ℝ 4 (truncatedProfile P χ ν).2 y := fun y hy ↦ by
    have hn : {z : ℝ^2 | 0 ≤ z 1} ∈ 𝓝 y :=
      Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hy) fun z (hz : 0 < z 1) ↦ hz.le
    exact ⟨(contDiffOn_truncatedProfile_fst hP hχ hν).contDiffAt hn,
      (contDiffOn_truncatedProfile_snd hP hχ hν).contDiffAt hn⟩
  have hp : p ∈ upperHalfPlane := hp1
  have hd2 : DifferentiableOn ℝ (truncatedProfile P χ ν).2 upperHalfPlane := fun y hy ↦
    ((hc y hy).2.differentiableAt (by norm_num)).differentiableWithinAt
  have hd2' : DifferentiableOn ℝ (∂[1] (truncatedProfile P χ ν).2) upperHalfPlane := fun y hy ↦
    (((hc y hy).2.partialDeriv 1 (k := 3) (by norm_num)).differentiableAt
      (by norm_num)).differentiableWithinAt
  have hpar :
      PDE.Common.IsReflectionEigenfunctionOn upperHalfPlane 0 1 (truncatedProfile P χ ν).2 :=
    fun y hy ↦ by rw [one_mul]; exact heven y (le_of_lt hy)
  have hpar1 := hpar.partialDeriv_of_ne isOpen_upperHalfPlane
    (fun y hy ↦ coordinateReflection_mem_upperHalfPlane hy) hd2 (j := 1) (by decide)
  have hpar01 := hpar1.partialDeriv_same isOpen_upperHalfPlane
    (fun y hy ↦ coordinateReflection_mem_upperHalfPlane hy) hd2'
  refine ⟨IsTangentiallyOdd.apply_eq_zero hodd hp0 hp1.le,
    IsTangentiallyOdd.partialDeriv_one_eq_zero hodd hp0 hp1.le
      ((hc p hp).1.differentiableAt (by norm_num)),
    IsTangentiallyEven.partialDeriv_zero_eq_zero heven hp0 hp1.le
      ((hc p hp).2.differentiableAt (by norm_num)),
    (show PDE.Common.IsReflectionEigenfunctionOn upperHalfPlane 0 (-1)
      (∂[0] (∂[1] (truncatedProfile P χ ν).2)) from hpar01).eq_zero_of_apply_eq_zero hp hp0,
    fun hpν ↦ ?_⟩
  -- the axis inside the disc of radius `ν`
  set U : Set (ℝ^2) := upperHalfPlane ∩ Metric.ball 0 ν with hU
  have hUo : IsOpen U := isOpen_upperHalfPlane.inter Metric.isOpen_ball
  have hnorm : ∀ y : ℝ^2, y 0 = 0 → ‖y‖ = |y 1| := fun y hy0 ↦ by
    have h := EuclideanSpace.norm_sq_fin_two y
    rw [hy0] at h
    rw [← Real.sqrt_sq (norm_nonneg y), h, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  have hpU : p ∈ U := ⟨hp, by
    rw [Metric.mem_ball, dist_zero_right, hnorm p hp0, abs_of_pos hp1]; exact hpν⟩
  have hval : ∀ y ∈ U, y 0 = 0 →
      (fun z ↦ (truncatedProfile P χ ν).2 z - truncationLevel P ν) y = 0 := by
    intro y hy hy0
    have hyν : ‖y‖ ≤ ν := (mem_ball_zero_iff.1 hy.2).le
    simp only
    rw [truncatedProfile_snd_eq hχ hν hyν,
      hP.symmetric.temperature_axis y hy0 (le_of_lt hy.1)]
    ring
  have hfirst : ∀ y ∈ U, y 0 = 0 → (∂[1] (truncatedProfile P χ ν).2) y = 0 := by
    intro y hy hy0
    have hdy : DifferentiableAt ℝ (truncatedProfile P χ ν).2 y :=
      (hc y hy.1).2.differentiableAt (by norm_num)
    have h := PDE.Common.partialDeriv_eq_zero_of_eqOn_hyperplane (i := 0) (j := 1) (by decide)
      hUo hval hy hy0 (hdy.sub (differentiableAt_const _))
    rwa [partialDeriv_sub hdy (differentiableAt_const _), partialDeriv_const, sub_zero] at h
  refine ⟨hfirst p hpU hp0, ?_⟩
  exact PDE.Common.partialDeriv_eq_zero_of_eqOn_hyperplane (i := 0) (j := 1) (by decide) hUo
    hfirst hpU hp0 (hd2' p hp |>.differentiableAt (isOpen_upperHalfPlane.mem_nhds hp))

end Axis

section Ranges

/-- The cutoff of the nonlinear modes vanishes beyond `|x| = 15`. -/
private theorem nonlinearCutoff_eq_zero_of_lt {y : ℝ^2} (hy : 15 < ‖y‖) :
    nonlinearCutoff y = 0 := by
  have h10 : ((nonlinearCutoffScale 1 : ℚ) : ℝ) = 10 := by norm_num [nonlinearCutoffScale]
  have hsq := EuclideanSpace.norm_sq_fin_two y
  unfold nonlinearCutoff
  rw [h10]
  by_cases h0 : 10 ≤ |y 0|
  · rw [nearCutoff_eq_zero (by norm_num) h0, zero_mul]
  · by_cases h1 : 10 ≤ |y 1|
    · rw [nearCutoff_eq_zero (by norm_num) h1, mul_zero]
    · push Not at h0 h1
      have a0 : y 0 ^ 2 < 100 := by nlinarith [abs_nonneg (y 0), sq_abs (y 0)]
      have a1 : y 1 ^ 2 < 100 := by nlinarith [abs_nonneg (y 1), sq_abs (y 1)]
      nlinarith

/-- **A smooth function vanishing beyond `|x| = 15`** has the point bounds
`(C ⟨x⟩^{-2/3}, C ⟨x⟩^{-5/3})` everywhere. -/
private theorem exists_hasPointBounds_of_vanishing {f : ℝ^2 → ℝ} (hf : ContDiff ℝ 1 f)
    (h0 : ∀ y : ℝ^2, 15 < ‖y‖ → f y = 0) :
    ∃ C, 0 ≤ C ∧ ∀ x : ℝ^2, PDE.HasPointBounds f x (C * (1 + ‖x‖) ^ (-(2 / 3) : ℝ))
      (C * (1 + ‖x‖) ^ (-(5 / 3) : ℝ)) := by
  have hcs : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) 15)
    fun y hy ↦ h0 y (by simpa using hy)
  obtain ⟨C₁, hC₁⟩ := hf.continuous.bounded_above_of_compact_support hcs
  obtain ⟨C₂, hC₂⟩ := (hf.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hcs.fderiv (𝕜 := ℝ))
  set C := 256 * (max C₁ 0 + max C₂ 0) with hC
  refine ⟨C, by positivity, fun x ↦ ?_⟩
  set U : Set (ℝ^2) := {y | 15 < ‖y‖}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_norm
  by_cases hx : 15 < ‖x‖
  · have hz : f =ᶠ[𝓝 x] fun _ ↦ 0 := Filter.eventuallyEq_of_mem (hUo.mem_nhds hx) h0
    exact (PDE.HasPointBounds.of_eventuallyEq_zero hz).mono (by positivity) (by positivity)
  push Not at hx
  have ht1 := (show (1 : ℝ) ≤ 1 + ‖x‖ by linarith [norm_nonneg x])
  have ht0 := (show (0 : ℝ) < 1 + ‖x‖ by positivity)
  have ht16 : 1 + ‖x‖ ≤ 16 := by linarith
  have hlow : 1 / 256 ≤ (1 + ‖x‖) ^ (-(5 / 3) : ℝ) := by
    have e1 : (1 + ‖x‖) ^ (-2 : ℝ) ≤ (1 + ‖x‖) ^ (-(5 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    have e2 : (1 + ‖x‖) ^ (-2 : ℝ) = ((1 + ‖x‖) ^ 2)⁻¹ := by
      rw [Real.rpow_neg ht0.le]; norm_cast
    have e3 : 1 / 256 ≤ ((1 + ‖x‖) ^ 2)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (by nlinarith)
    linarith
  have hlow' : 1 / 256 ≤ (1 + ‖x‖) ^ (-(2 / 3) : ℝ) :=
    hlow.trans (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num))
  refine ⟨hf.differentiable one_ne_zero x, ?_, ?_⟩
  · calc |f x| ≤ max C₁ 0 := (Real.norm_eq_abs _ ▸ hC₁ x).trans (le_max_left _ _)
      _ ≤ C * (1 + ‖x‖) ^ (-(2 / 3) : ℝ) := by
          rw [hC]; nlinarith [le_max_right C₁ 0, le_max_right C₂ 0]
  · calc ‖fderiv ℝ f x‖ ≤ max C₂ 0 := (hC₂ x).trans (le_max_left _ _)
      _ ≤ C * (1 + ‖x‖) ^ (-(5 / 3) : ℝ) := by
          rw [hC]; nlinarith [le_max_right C₁ 0, le_max_right C₂ 0]

/-- The range `f_{χ,1} = Δ((x y³/6) χ_NF)` is odd in `x`, hence zero on the axis. -/
private theorem nonlinearRange_zero_omega_axis {p : ℝ^2} (hp0 : p 0 = 0) :
    (nonlinearRange 0).omega p = 0 := by
  set g : ℝ^2 → ℝ := fun x ↦ x 0 * x 1 ^ 3 / 6 * nonlinearCutoff x with hg
  have hgs : ContDiff ℝ ∞ g := by
    have h0 : ContDiff ℝ ∞ (fun x : ℝ^2 ↦ x 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ ∞ (fun x : ℝ^2 ↦ x 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
    exact ((h0.mul (h1.pow 3)).div_const 6).mul contDiff_nonlinearCutoff
  have hpar : PDE.Common.IsReflectionEigenfunctionOn Set.univ 0 (-1) g := by
    intro y _
    have hc : nonlinearCutoff (PDE.Common.coordinateReflection 0 y) = nonlinearCutoff y := by
      simp only [nonlinearCutoff, PDE.Common.coordinateReflection_apply_same,
        PDE.Common.coordinateReflection_apply_of_ne (0 : Fin 2) (1 : Fin 2) (by decide),
        nearCutoff_neg]
    simp only [hg, hc, PDE.Common.coordinateReflection_apply_same,
      PDE.Common.coordinateReflection_apply_of_ne (0 : Fin 2) (1 : Fin 2) (by decide)]
    ring
  have hσ : ∀ y ∈ (Set.univ : Set (ℝ^2)), PDE.Common.coordinateReflection 0 y ∈ Set.univ :=
    fun _ _ ↦ Set.mem_univ _
  have hd : ∀ i : Fin 2, DifferentiableOn ℝ (∂[i] g) Set.univ := fun i ↦
    ((contDiff_partialDeriv_of_succ (m := 1) (i := i) (hgs.of_le (by norm_num))).differentiable
      one_ne_zero).differentiableOn
  have hd' : DifferentiableOn ℝ g Set.univ := (hgs.differentiable (by simp)).differentiableOn
  have h00 := (hpar.partialDeriv_same isOpen_univ hσ hd').partialDeriv_same isOpen_univ hσ (hd 0)
  have h11 := (hpar.partialDeriv_of_ne isOpen_univ hσ hd' (j := 1) (by decide)).partialDeriv_of_ne
    isOpen_univ hσ (hd 1) (j := 1) (by decide)
  have e : (nonlinearRange 0).omega p =
      (∂[0] (∂[0] g)) p + (∂[1] (∂[1] g)) p := by
    simp only [nonlinearRange, Matrix.cons_val_zero, PDE.laplacian, Fin.sum_univ_two, hg]
  rw [e, (show PDE.Common.IsReflectionEigenfunctionOn Set.univ 0 (-1) (∂[0] (∂[0] g)) by
      simpa using h00).eq_zero_of_apply_eq_zero (Set.mem_univ p) hp0,
    h11.eq_zero_of_apply_eq_zero (Set.mem_univ p) hp0, add_zero]

/-- **The ranges of the nonlinear modes away from the origin**: the component `F̄_{χ,k}` of the
`k`-th range is smooth, vanishes beyond `|x| = 15`, has the point bounds
`(C ⟨x⟩^{-2/3}, C ⟨x⟩^{-5/3})` and vanishes on the axis. -/
theorem exists_hasPointBounds_nonlinearRange : ∃ C, 0 ≤ C ∧ ∀ k : Fin 3,
    (∀ x : ℝ^2, PDE.HasPointBounds ((nonlinearRange k).component k) x
      (C * (1 + ‖x‖) ^ (-(2 / 3) : ℝ)) (C * (1 + ‖x‖) ^ (-(5 / 3) : ℝ))) ∧
    (∀ x : ℝ^2, 15 < ‖x‖ → (nonlinearRange k).component k =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    ∀ p : ℝ^2, p 0 = 0 → (nonlinearRange k).component k p = 0 := by
  set U : Set (ℝ^2) := {y | 15 < ‖y‖}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hcut : ∀ y ∈ U, nonlinearCutoff y = 0 := fun y hy ↦ nonlinearCutoff_eq_zero_of_lt hy
  have hvan : ∀ k : Fin 3, ∀ y ∈ U, (nonlinearRange k).component k y = 0 := by
    intro k
    fin_cases k
    · -- `Δ((x y³/6) χ_NF)`
      set g : ℝ^2 → ℝ := fun x ↦ x 0 * x 1 ^ 3 / 6 * nonlinearCutoff x
      have hg0 : ∀ y ∈ U, g y = 0 := fun y hy ↦ by simp only [g, hcut y hy, mul_zero]
      have h1 := partialDeriv_eq_zero_of_forall_eq_zero hUo hg0
      have h2 : ∀ i : Fin 2, ∀ y ∈ U, (∂[i] (∂[i] g)) y = 0 := fun i ↦
        partialDeriv_eq_zero_of_forall_eq_zero hUo (h1 i) i
      intro y hy
      simp only [Fin.zero_eta, PerturbationState.component_zero, nonlinearRange,
        Matrix.cons_val_zero, PDE.laplacian, Fin.sum_univ_two]
      rw [h2 0 y hy, h2 1 y hy, add_zero]
    · intro y hy
      simp [PerturbationState.component, nonlinearRange, hcut y hy]
    · intro y hy
      simp [PerturbationState.component, nonlinearRange, hcut y hy]
  have hb : ∀ k : Fin 3, ∃ C, 0 ≤ C ∧ ∀ x : ℝ^2,
      PDE.HasPointBounds ((nonlinearRange k).component k) x (C * (1 + ‖x‖) ^ (-(2 / 3) : ℝ))
        (C * (1 + ‖x‖) ^ (-(5 / 3) : ℝ)) := fun k ↦
    exists_hasPointBounds_of_vanishing ((contDiff_nonlinearRange k k).of_le (by simp))
      (fun y hy ↦ hvan k y hy)
  obtain ⟨C₀, hC₀, h₀⟩ := hb 0
  obtain ⟨C₁, hC₁, h₁⟩ := hb 1
  obtain ⟨C₂, hC₂, h₂⟩ := hb 2
  refine ⟨C₀ + C₁ + C₂, by positivity, fun k ↦ ⟨fun x ↦ ?_, fun x hx ↦
    Filter.eventuallyEq_of_mem (hUo.mem_nhds hx) (hvan k), fun p hp0 ↦ ?_⟩⟩
  · have hpw : ∀ a : ℝ, 0 ≤ (1 + ‖x‖) ^ a := fun a ↦ Real.rpow_nonneg (by positivity) a
    fin_cases k
    · exact (h₀ x).mono (by nlinarith [hpw (-(2 / 3) : ℝ)]) (by nlinarith [hpw (-(5 / 3) : ℝ)])
    · exact (h₁ x).mono (by nlinarith [hpw (-(2 / 3) : ℝ)]) (by nlinarith [hpw (-(5 / 3) : ℝ)])
    · exact (h₂ x).mono (by nlinarith [hpw (-(2 / 3) : ℝ)]) (by nlinarith [hpw (-(5 / 3) : ℝ)])
  · fin_cases k
    · exact nonlinearRange_zero_omega_axis hp0
    · simp [PerturbationState.component, nonlinearRange, hp0]
    · simp [PerturbationState.component, nonlinearRange, hp0]

end Ranges

/-! ### The comparisons of the profile velocity -/

/-- **The profile velocity comparisons at the scale `c`** inside `|x| ≤ 2ν + 1` with the error
`ε`: the hypotheses under which the far part of the jet-corrected lower order part is `O(ε)`. At
the comparison times they hold with `ε = K (δ + ν^{-γ})`, `γ ≤ 1/32`, by the fields
`profileVelocity` and `profileVelocityHolder`. -/
structure IsProfileVelocityComparison (P : FrozenProfile) (ν c ε : ℝ) (Ψ : ℝ^2 → ℝ) :
    Prop where
  /-- The scale is positive. -/
  scale_pos : 0 < c
  /-- The scale is small against the truncation radius. -/
  scale_le : 512 * c * (ν + 1) ≤ 1
  /-- The scale times the truncation radius is at most the error. -/
  scale_le_error : c * (ν + 1) ≤ ε
  /-- The stream is `C²`. -/
  contDiff : ContDiff ℝ 2 Ψ
  /-- The stream is odd in `x₀`. -/
  odd : IsTangentiallyOdd Ψ
  /-- The pointwise comparison. -/
  close : ∀ x ∈ quadrant, ‖x‖ ≤ 2 * ν + 1 →
    IsVelocityClose (rescaledVelocity c Ψ) P.velocity ε x
  /-- The comparison of the rates. -/
  rate : |profileVorticityRate P c Ψ - P.vorticityRate| ≤ ε
  /-- The two-point comparisons. -/
  holder : ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 2 * ν + 1 → ‖z‖ ≤ 2 * ν + 1 →
    IsVelocityHolderClose (rescaledVelocity c Ψ) P.velocity ε x z

/-- The planar profile velocity and `P.velocity` have the same partial derivatives on the open
upper half-plane. -/
private theorem partialDeriv_velocity_eq (P : FrozenProfile) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) (j k : Fin 2) :
    (∂[j] fun y ↦ P.velocity y k) x =
      (∂[j] fun y ↦ planarStreamVelocity P.streamFunction y k) x := by
  refine partialDeriv_congr_nhds j ?_
  filter_upwards [isOpen_upperHalfPlane.mem_nhds hx] with y hy
  rw [P.velocity_eqOn hy]

namespace IsProfileVelocityComparison

variable {P : FrozenProfile} {ν c ε : ℝ} {Ψ : ℝ^2 → ℝ}

/-- The error is nonnegative. -/
theorem error_nonneg (h : IsProfileVelocityComparison P ν c ε Ψ) : 0 ≤ ε :=
  (abs_nonneg _).trans h.rate

/-- The radius `r = 1 - c x₁` is at least `255/256` on `|x| ≤ 2ν + 1`. -/
theorem le_radius (h : IsProfileVelocityComparison P ν c ε Ψ) {x : ℝ^2}
    (hx : ‖x‖ ≤ 2 * ν + 1) : 255 / 256 ≤ radius c x := by
  have h1 : x 1 ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 1)
  have hc := h.scale_pos
  have hs := h.scale_le
  have : c * x 1 ≤ c * (2 * ν + 1) := mul_le_mul_of_nonneg_left (h1.trans hx) hc.le
  unfold radius
  nlinarith

/-- **Point bounds of the velocity difference** `δūₖ = u(Ψ)ₖ - ūₖ` on the quadrant inside
`|x| ≤ 2ν + 1`: `(2 ε ⟨x⟩, 2 ε)`, and `|δūₖ| ≤ ε xₖ`. -/
theorem hasPointBounds_velocity (hP : P.Spec) (h : IsProfileVelocityComparison P ν c ε Ψ)
    {x : ℝ^2} (hx : x ∈ quadrant) (hxR : ‖x‖ ≤ 2 * ν + 1) (k : Fin 2) :
    PDE.HasPointBounds
        (fun y ↦ rescaledVelocity c Ψ y k - planarStreamVelocity P.streamFunction y k) x
        (2 * ε * (1 + ‖x‖) ^ (1 : ℝ)) (2 * ε * (1 + ‖x‖) ^ ((1 : ℝ) - 1)) ∧
      |rescaledVelocity c Ψ x k - planarStreamVelocity P.streamFunction x k| ≤ ε * x k := by
  have hcl := h.close x hx hxR
  have hε := h.error_nonneg
  have hr : radius c x ≠ 0 := (lt_of_lt_of_le (by norm_num) (h.le_radius hxR)).ne'
  have hu := differentiableAt_rescaledVelocity_apply h.contDiff hr k
  have hw : DifferentiableAt ℝ (fun y ↦ planarStreamVelocity P.streamFunction y k) x :=
    (hP.contDiffAt_velocity_apply hx.2 k).differentiableAt (by norm_num)
  have hv : P.velocity x = planarStreamVelocity P.streamFunction x := P.velocity_eqOn hx.2
  have hval : |rescaledVelocity c Ψ x k - planarStreamVelocity P.streamFunction x k| ≤
      ε * x k := by
    rw [← hv]
    fin_cases k
    · exact hcl.horizontal
    · exact hcl.vertical
  have hxk : x k ≤ 1 + ‖x‖ := (le_abs_self _).trans ((abs_apply_le_norm x k).trans (by linarith))
  refine ⟨⟨hu.sub hw, ?_, ?_⟩, hval⟩
  · rw [Real.rpow_one]
    calc _ ≤ ε * x k := hval
      _ ≤ ε * (1 + ‖x‖) := mul_le_mul_of_nonneg_left hxk hε
      _ ≤ 2 * ε * (1 + ‖x‖) := by nlinarith [norm_nonneg x]
  · rw [sub_self, Real.rpow_zero, mul_one]
    refine (norm_fderiv_le_sum_norm_partialDeriv _ x).trans ?_
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    have e : ∀ j : Fin 2, (∂[j] fun y ↦ rescaledVelocity c Ψ y k -
        planarStreamVelocity P.streamFunction y k) x =
        (∂[j] fun y ↦ rescaledVelocity c Ψ y k) x - (∂[j] fun y ↦ P.velocity y k) x := by
      intro j
      rw [partialDeriv_sub hu hw, partialDeriv_velocity_eq P hx.2]
    rw [e 0, e 1]
    linarith [hcl.partialDeriv 0 k, hcl.partialDeriv 1 k]

/-- **Point bounds of the wall factor** `r⁻⁴ - 1` on the quadrant inside `|x| ≤ 2ν + 1`:
`(V₀, V₀ ⟨x⟩^{-1})` with `V₀ = 256 c (ν + 1)`. -/
theorem hasPointBounds_wallFactor (h : IsProfileVelocityComparison P ν c ε Ψ)
    {x : ℝ^2} (hx : x ∈ quadrant) (hxR : ‖x‖ ≤ 2 * ν + 1) :
    PDE.HasPointBounds (fun y ↦ 1 / radius c y ^ 4 - 1) x
      (256 * c * (ν + 1) * (1 + ‖x‖) ^ (0 : ℝ))
      (256 * c * (ν + 1) * (1 + ‖x‖) ^ ((0 : ℝ) - 1)) := by
  have hc := h.scale_pos
  have hs := h.scale_le
  have hr := h.le_radius hxR
  set G : ℝ → ℝ := fun s ↦ ((1 - c * s) ^ 4)⁻¹ - 1 with hG
  have eW : (fun y : ℝ^2 ↦ 1 / radius c y ^ 4 - 1) = fun y ↦ G (y 1) := by
    funext y; simp only [hG, radius, one_div]
  set s := x 1 with hsdef
  have hr' : 255 / 256 ≤ 1 - c * s := hr
  have hr1 : 1 - c * s ≤ 1 := by have := hx.2; nlinarith
  have hne : (1 - c * s) ^ 4 ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - c * t) (-c) s := by
    simpa using ((hasDerivAt_id s).const_mul c).const_sub 1
  have hG' : HasDerivAt G (-(↑4 * (1 - c * s) ^ (4 - 1) * -c) / ((1 - c * s) ^ 4) ^ 2) s :=
    ((hd1.pow 4).inv hne).sub_const 1
  have hpd : ∀ j : Fin 2, (∂[j] (fun y : ℝ^2 ↦ G (y 1))) x =
      (if j = 1 then 1 else 0 : ℝ) • deriv G s := fun j ↦
    partialDeriv_comp_coord j 1 hG'.differentiableAt
  have hderiv : |deriv G s| ≤ 8 * c := by
    rw [hG'.deriv]
    have hpos : 0 < 1 - c * s := by linarith
    have e : -(↑4 * (1 - c * s) ^ (4 - 1) * -c) / ((1 - c * s) ^ 4) ^ 2 =
        4 * c / (1 - c * s) ^ 5 := by
      field_simp
    rw [e, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have : (1 / 2 : ℝ) ≤ (1 - c * s) ^ 5 := by
      have h5 : (255 / 256 : ℝ) ^ 5 ≤ (1 - c * s) ^ 5 := pow_le_pow_left₀ (by norm_num) hr' 5
      linarith [show (1 / 2 : ℝ) ≤ (255 / 256) ^ 5 by norm_num]
    nlinarith
  have ht0 := (show (0 : ℝ) < 1 + ‖x‖ by positivity)
  have hνx : 1 + ‖x‖ ≤ 2 * (ν + 1) := by linarith
  rw [eW]
  refine ⟨DifferentiableAt.comp (g := G) (f := fun y : ℝ^2 ↦ y 1) x hG'.differentiableAt
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt, ?_, ?_⟩
  · rw [Real.rpow_zero, mul_one]
    have hpos : 0 < 1 - c * s := by linarith
    have hval : |G s| ≤ 8 * (c * s) := by
      have e : G s = (1 - (1 - c * s) ^ 4) / (1 - c * s) ^ 4 := by
        simp only [hG]; field_simp
      rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 - c * s) ^ 4)]
      have h4 : (1 / 2 : ℝ) ≤ (1 - c * s) ^ 4 := by
        have h4' : (255 / 256 : ℝ) ^ 4 ≤ (1 - c * s) ^ 4 := pow_le_pow_left₀ (by norm_num) hr' 4
        linarith [show (1 / 2 : ℝ) ≤ (255 / 256) ^ 4 by norm_num]
      rw [div_le_iff₀ (by positivity)]
      have hcs : 0 ≤ c * s := mul_nonneg hc.le hx.2.le
      have hpoly : |1 - (1 - c * s) ^ 4| ≤ 4 * (c * s) := by
        have e2 : 1 - (1 - c * s) ^ 4 = (c * s) * (4 - 6 * (c * s) + 4 * (c * s) ^ 2 -
            (c * s) ^ 3) := by ring
        rw [e2, abs_mul, abs_of_nonneg hcs]
        have hcs1 : c * s ≤ 1 / 256 := by linarith
        rw [abs_of_nonneg (by nlinarith)]
        nlinarith
      nlinarith
    have hsx : s ≤ ‖x‖ := (le_abs_self _).trans (abs_apply_le_norm x 1)
    calc |G s| ≤ 8 * (c * s) := hval
      _ ≤ 8 * (c * (2 * ν + 1)) := by gcongr; linarith
      _ ≤ 256 * c * (ν + 1) := by nlinarith
  · rw [show (0 : ℝ) - 1 = -1 by norm_num, Real.rpow_neg_one]
    refine (norm_fderiv_le_sum_norm_partialDeriv _ x).trans ?_
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    have hfd : |(if (0 : Fin 2) = 1 then (1 : ℝ) else 0) • deriv G s| +
        |(if (1 : Fin 2) = 1 then (1 : ℝ) else 0) • deriv G s| = |deriv G s| := by norm_num
    rw [hpd 0, hpd 1, hfd]
    calc |deriv G s| ≤ 8 * c := hderiv
      _ ≤ 256 * c * (ν + 1) * (1 + ‖x‖)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ ht0]
          nlinarith

end IsProfileVelocityComparison

namespace IsProfileVelocityComparison

variable {P : FrozenProfile} {ν c ε : ℝ} {Ψ : ℝ^2 → ℝ}

/-- The second derivative `∂ₓ²g` of a function odd in `x₀` and `C²` on the open upper half-plane
vanishes on the axis. -/
theorem _root_.Boussinesq.BoundaryBlowup.IsTangentiallyOdd.partialDeriv_zero_zero_axis
    {g : ℝ^2 → ℝ} (hg : IsTangentiallyOdd g) (hd : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 2 g y)
    {p : ℝ^2} (hp : p ∈ upperHalfPlane) (hp0 : p 0 = 0) : (∂[0] (∂[0] g)) p = 0 := by
  have hpar : PDE.Common.IsReflectionEigenfunctionOn upperHalfPlane 0 (-1) g :=
    fun y hy ↦ by rw [hg y (le_of_lt hy)]; ring
  have hσ := fun y (hy : y ∈ upperHalfPlane) ↦ coordinateReflection_mem_upperHalfPlane hy
  have hd0 : DifferentiableOn ℝ g upperHalfPlane := fun y hy ↦
    ((hd y hy).differentiableAt (by norm_num)).differentiableWithinAt
  have hd1 : DifferentiableOn ℝ (∂[0] g) upperHalfPlane := fun y hy ↦
    (((hd y hy).partialDeriv 0 (k := 1) (by norm_num)).differentiableAt
      (by norm_num)).differentiableWithinAt
  have h2 := (hpar.partialDeriv_same isOpen_upperHalfPlane hσ hd0).partialDeriv_same
    isOpen_upperHalfPlane hσ hd1
  exact (show PDE.Common.IsReflectionEigenfunctionOn upperHalfPlane 0 (-1) (∂[0] (∂[0] g)) by
    simpa using h2).eq_zero_of_apply_eq_zero hp hp0

/-- **The axis bound of `∂ₓ(δū)₁`**: on the quadrant inside `|x| ≤ 2ν + 1`,
`|∂ₓ(u(Ψ)₁ - ū₁)(x)| ≤ 5 ε x₀^{1/2} ⟨x⟩^{1/6}`. The function `∂ₓ(δū)₁ = Ψ_xx - ψ̄_xx` is odd in
`x₀`, so it vanishes at the foot `(0, x₁)`; the near two-point comparison (for `|x| ≤ 2`), the far
one with `ψ₁ ≥ |x|^{-1/6}/5` (for `x₁ ≥ 1`) and the pointwise one with `x₀ ≥ √3` (otherwise) give
the bound, passing to the foot along `(s, x₁)`, `s → 0⁺`. -/
theorem abs_le_of_foot (hP : P.Spec) (h : IsProfileVelocityComparison P ν c ε Ψ) {x : ℝ^2}
    (hx : x ∈ quadrant) (hxR : ‖x‖ ≤ 2 * ν + 1) :
    |(∂[0] fun y ↦ rescaledVelocity c Ψ y 1) x - (∂[0] fun y ↦ P.velocity y 1) x| ≤
      5 * ε * x 0 ^ (1 / 2 : ℝ) * (1 + ‖x‖) ^ (1 / 6 : ℝ) := by
  set D : ℝ^2 → ℝ := fun y ↦
    (∂[0] fun z ↦ rescaledVelocity c Ψ z 1) y - (∂[0] fun z ↦ P.velocity z 1) y with hD
  change |D x| ≤ _
  have hε := h.error_nonneg
  have hx0 : 0 < x 0 := hx.1
  have hx1 : 0 < x 1 := hx.2
  have ht1 := (show (1 : ℝ) ≤ 1 + ‖x‖ by linarith [norm_nonneg x])
  have hs0 : 0 ≤ x 0 ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  have ht6 : 1 ≤ (1 + ‖x‖) ^ (1 / 6 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
  set p : ℝ^2 := EuclideanSpace.single 1 (x 1) with hpdef
  have hp0 : p 0 = 0 := by simp [hpdef]
  have hp1 : p 1 = x 1 := by simp [hpdef]
  have hpH : p ∈ upperHalfPlane := by change 0 < p 1; rw [hp1]; exact hx1
  -- the function near the foot
  have eu : (fun z ↦ rescaledVelocity c Ψ z 1) = ∂[0] Ψ := by
    funext z; simp [rescaledVelocity]
  have hΨ2 : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 2 Ψ y := fun y _ ↦ h.contDiff.contDiffAt
  have hψ2 : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 2 P.streamFunction y := fun y hy ↦
    (hP.contDiffAt_streamFunction hy).of_le (by norm_num)
  have hDeq : ∀ y ∈ upperHalfPlane,
      D y = (∂[0] (∂[0] Ψ)) y - (∂[0] (∂[0] P.streamFunction)) y := by
    intro y hy
    simp only [hD, eu, partialDeriv_velocity_eq P hy, planarStreamVelocity_apply_one]
  have hDcont : ContinuousAt D p := by
    have h1 : ContinuousAt (∂[0] (∂[0] Ψ)) p :=
      ((contDiff_partialDeriv_of_succ (m := 0) (i := 0)
        (contDiff_partialDeriv_of_succ (m := 1) (i := 0) h.contDiff)).continuous).continuousAt
    have h2 : ContinuousAt (∂[0] (∂[0] P.streamFunction)) p :=
      (((hP.contDiffAt_streamFunction hpH).partialDeriv 0 (k := 3) (by norm_num)).partialDeriv 0
        (k := 2) (by norm_num)).continuousAt
    refine (h1.sub h2).congr ?_
    filter_upwards [isOpen_upperHalfPlane.mem_nhds hpH] with y hy
    exact (hDeq y hy).symm
  have hDp : D p = 0 := by
    rw [hDeq p hpH,
      Boussinesq.BoundaryBlowup.IsTangentiallyOdd.partialDeriv_zero_zero_axis h.odd hΨ2 hpH hp0,
      Boussinesq.BoundaryBlowup.IsTangentiallyOdd.partialDeriv_zero_zero_axis hP.stream.odd hψ2
        hpH hp0, sub_zero]
  -- the horizontal path to the foot
  set z : ℝ → ℝ^2 := fun s ↦ x - (x 0 - s) • EuclideanSpace.single 0 1 with hzdef
  have hz0 : ∀ s, z s 0 = s := fun s ↦ by simp [hzdef]
  have hz1 : ∀ s, z s 1 = x 1 := fun s ↦ by simp [hzdef]
  have hzp : z 0 = p := by
    ext i; fin_cases i <;> simp [hzdef, hpdef]
  have hzc : Continuous z := continuous_const.sub
    ((continuous_const.sub continuous_id).smul continuous_const)
  have hzt : Tendsto z (𝓝[>] 0) (𝓝 p) := by
    rw [← hzp]; exact (hzc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (x 0) := Ioo_mem_nhdsGT hx0
  have hzq : ∀ s ∈ Ioo 0 (x 0), z s ∈ quadrant := fun s hs ↦
    ⟨by rw [hz0]; exact hs.1, by rw [hz1]; exact hx1⟩
  have hzn : ∀ s ∈ Ioo 0 (x 0), ‖z s‖ ≤ ‖x‖ := by
    intro s hs
    have e1 := EuclideanSpace.norm_sq_fin_two (z s)
    have e2 := EuclideanSpace.norm_sq_fin_two x
    rw [hz0, hz1] at e1
    have : ‖z s‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [e1, e2]; nlinarith [hs.1, hs.2]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 this
  have hzn1 : ∀ s, x 1 ≤ ‖z s‖ := fun s ↦ by
    rw [← hz1 s]; exact (le_abs_self _).trans (abs_apply_le_norm _ 1)
  have hdist : ∀ s ∈ Ioo 0 (x 0), ‖x - z s‖ = x 0 - s := by
    intro s hs
    have e : x - z s = (x 0 - s) • EuclideanSpace.single 0 (1 : ℝ) := by simp [hzdef]
    rw [e, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith [hs.2])]
  have hroot : Tendsto (fun s : ℝ ↦ (x 0 - s) ^ (1 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 (x 0 ^ (1 / 2 : ℝ))) := by
    have hc : ContinuousAt (fun s : ℝ ↦ (x 0 - s) ^ (1 / 2 : ℝ)) 0 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by norm_num))
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have hcl := h.close x hx hxR
  by_cases h2 : ‖x‖ ≤ 2
  · -- the near form
    have hlim : Tendsto (fun s ↦ |D x - D (z s)|) (𝓝[>] 0) (𝓝 |D x - D p|) :=
      (tendsto_const_nhds.sub ((hDcont.tendsto).comp hzt)).abs
    have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), |D x - D (z s)| ≤ ε * (x 0 - s) ^ (1 / 2 : ℝ) := by
      filter_upwards [hev] with s hs
      have hn := (h.holder x hx (z s) (hzq s hs) hxR ((hzn s hs).trans hxR)).near h2
        ((hzn s hs).trans h2) 0 1
      rw [hdist s hs] at hn
      exact hn
    have h3 := le_of_tendsto_of_tendsto hlim (hroot.const_mul ε) hle
    rw [hDp, sub_zero] at h3
    nlinarith [mul_nonneg (mul_nonneg hε hs0) (by linarith : (0 : ℝ) ≤ (1 + ‖x‖) ^ (1 / 6 : ℝ) - 1)]
  push Not at h2
  by_cases h1 : 1 ≤ x 1
  · -- the far form
    have hψc : ContinuousAt (holderWeight 0) p :=
      (holderWeight_bounds 0 (fun h0 ↦ by
        have := congrArg (fun v : ℝ^2 ↦ v 1) h0; simp [hp1] at this; linarith)).1.continuousAt
    have hlim : Tendsto (fun s ↦ |holderWeight 0 x * D x - holderWeight 0 (z s) * D (z s)|)
        (𝓝[>] 0) (𝓝 |holderWeight 0 x * D x - holderWeight 0 p * D p|) :=
      (tendsto_const_nhds.sub (((hψc.tendsto).comp hzt).mul ((hDcont.tendsto).comp hzt))).abs
    have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        |holderWeight 0 x * D x - holderWeight 0 (z s) * D (z s)| ≤
          ε * (x 0 - s) ^ (1 / 2 : ℝ) := by
      filter_upwards [hev] with s hs
      have hn := (h.holder x hx (z s) (hzq s hs) hxR ((hzn s hs).trans hxR)).far
        (by linarith) (h1.trans (hzn1 s)) 0 1
      rw [hdist s hs] at hn
      exact hn
    have h3 := le_of_tendsto_of_tendsto hlim (hroot.const_mul ε) hle
    rw [hDp, mul_zero, sub_zero, abs_mul] at h3
    have hne : x ≠ 0 := fun h0 ↦ by rw [h0] at hx0; simp at hx0
    have hψpos := holderWeight_pos 0 hne
    have hψlow := rpow_le_holderWeight_zero x
    have hr0 : 0 < ‖x‖ := norm_pos_iff.2 hne
    have hrr : ‖x‖ ^ (1 / 6 : ℝ) * ‖x‖ ^ (-(1 / 6) : ℝ) = 1 := by
      rw [← Real.rpow_add hr0]; norm_num
    have hrt : ‖x‖ ^ (1 / 6 : ℝ) ≤ (1 + ‖x‖) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by norm_num)
    rw [abs_of_pos hψpos] at h3
    -- `|D x| ≤ ε x₀^{1/2} / ψ₁(x) ≤ 5 ε x₀^{1/2} |x|^{1/6}`
    have hkey : |D x| * (‖x‖ ^ (-(1 / 6) : ℝ) / 5) ≤ ε * x 0 ^ (1 / 2 : ℝ) := by
      calc |D x| * (‖x‖ ^ (-(1 / 6) : ℝ) / 5) ≤ |D x| * holderWeight 0 x :=
            mul_le_mul_of_nonneg_left hψlow (abs_nonneg _)
        _ = holderWeight 0 x * |D x| := mul_comm _ _
        _ ≤ ε * x 0 ^ (1 / 2 : ℝ) := h3
    have hpow : 0 ≤ ‖x‖ ^ (1 / 6 : ℝ) := Real.rpow_nonneg hr0.le _
    calc |D x| = |D x| * (‖x‖ ^ (-(1 / 6) : ℝ) / 5) * (5 * ‖x‖ ^ (1 / 6 : ℝ)) := by
          rw [show |D x| * (‖x‖ ^ (-(1 / 6) : ℝ) / 5) * (5 * ‖x‖ ^ (1 / 6 : ℝ)) =
            |D x| * (‖x‖ ^ (1 / 6 : ℝ) * ‖x‖ ^ (-(1 / 6) : ℝ)) by ring, hrr, mul_one]
      _ ≤ ε * x 0 ^ (1 / 2 : ℝ) * (5 * ‖x‖ ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_right hkey (by positivity)
      _ ≤ ε * x 0 ^ (1 / 2 : ℝ) * (5 * (1 + ‖x‖) ^ (1 / 6 : ℝ)) := by gcongr
      _ = 5 * ε * x 0 ^ (1 / 2 : ℝ) * (1 + ‖x‖) ^ (1 / 6 : ℝ) := by ring
  · -- far from the axis: `x₀ ≥ 1`
    push Not at h1
    have hsq := EuclideanSpace.norm_sq_fin_two x
    have hx0' : 1 ≤ x 0 := by nlinarith
    have hs1 : 1 ≤ x 0 ^ (1 / 2 : ℝ) := Real.one_le_rpow hx0' (by norm_num)
    have hDx : |D x| ≤ ε := hcl.partialDeriv 0 1
    nlinarith [mul_le_mul hs1 ht6 zero_le_one hs0]

end IsProfileVelocityComparison

/-! ### The components of the far part -/

section Components

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- **The vorticity component of the jet-corrected lower order part**, expanded:
`-(δū₀ ∂ₓω̄₀ + δū₁ ∂ᵧω̄₀) + (r⁻⁴ - 1) ∂ₓθ̄₀ + d ω̄₀ - j₀ F̄_{χ,1}`. -/
theorem residualLowerCorrected_omega_eq (P : FrozenProfile) (χ : ℝ → ℝ) (ν c : ℝ)
    (Ψ : ℝ^2 → ℝ) (y : ℝ^2) :
    (residualLowerCorrected P χ ν c Ψ).component 0 y =
      -((rescaledVelocity c Ψ y 0 - planarStreamVelocity P.streamFunction y 0) *
            (∂[0] (truncatedProfile P χ ν).1) y +
          (rescaledVelocity c Ψ y 1 - planarStreamVelocity P.streamFunction y 1) *
            (∂[1] (truncatedProfile P χ ν).1) y) +
        (1 / radius c y ^ 4 - 1) * (∂[0] (truncatedProfile P χ ν).2) y +
        (profileVorticityRate P c Ψ - P.vorticityRate) * (truncatedProfile P χ ν).1 y -
        residualDifferenceJet P c Ψ 0 * (nonlinearRange 0).component 0 y := by
  rw [residualLowerCorrected, PerturbationState.sub_component, Pi.sub_apply,
    sum_smul_nonlinearRange_component]
  simp only [PerturbationState.component_zero, residualLower,
    advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two, PiLp.sub_apply]

/-- **The derivatives of the temperature part of the lower order part**: at a point of the open
upper half-plane inside `|x| ≤ 2ν + 1`,
`∂ₘΘ = -(∂ₘδū₀ ∂ₓθ̄₀ + δū₀ ∂ₘ∂ₓθ̄₀ + ∂ₘδū₁ ∂ᵧθ̄₀ + δū₁ ∂ₘ∂ᵧθ̄₀) + 2 d ∂ₘθ̄₀`, with
`∂ₘδū_l = ∂ₘu(Ψ)_l - ∂ₘ(P.velocity)_l`. -/
theorem partialDeriv_temperatureResidualLower_eq (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    {ν c ε : ℝ} {Ψ : ℝ^2 → ℝ} (h : IsProfileVelocityComparison P ν c ε Ψ) (hν : 0 < ν)
    (m : Fin 2) {y : ℝ^2} (hy : y ∈ upperHalfPlane) (hyR : ‖y‖ ≤ 2 * ν + 1) :
    (∂[m] (temperatureResidualLower P χ ν c Ψ)) y =
      -((((∂[m] fun z ↦ rescaledVelocity c Ψ z 0) y - (∂[m] fun z ↦ P.velocity z 0) y) *
            (∂[0] (truncatedProfile P χ ν).2) y +
          (rescaledVelocity c Ψ y 0 - planarStreamVelocity P.streamFunction y 0) *
            (∂[m] (∂[0] (truncatedProfile P χ ν).2)) y) +
        (((∂[m] fun z ↦ rescaledVelocity c Ψ z 1) y - (∂[m] fun z ↦ P.velocity z 1) y) *
            (∂[1] (truncatedProfile P χ ν).2) y +
          (rescaledVelocity c Ψ y 1 - planarStreamVelocity P.streamFunction y 1) *
            (∂[m] (∂[1] (truncatedProfile P χ ν).2)) y)) +
        2 * (profileVorticityRate P c Ψ - P.vorticityRate) *
          (∂[m] (truncatedProfile P χ ν).2) y := by
  set Q₂ := (truncatedProfile P χ ν).2 with hQ₂
  set d := profileVorticityRate P c Ψ - P.vorticityRate with hd
  set du : Fin 2 → ℝ^2 → ℝ := fun k z ↦
    rescaledVelocity c Ψ z k - planarStreamVelocity P.streamFunction z k with hdu
  have hn : {z : ℝ^2 | 0 ≤ z 1} ∈ 𝓝 y :=
    Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hy) fun z (hz : 0 < z 1) ↦ hz.le
  have hQc : ContDiffAt ℝ 4 Q₂ y := (contDiffOn_truncatedProfile_snd hP hχ hν).contDiffAt hn
  have hdQ : DifferentiableAt ℝ Q₂ y := hQc.differentiableAt (by norm_num)
  have hdQk : ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] Q₂) y := fun k ↦
    (hQc.partialDeriv k (k := 3) (by norm_num)).differentiableAt (by norm_num)
  have hr : radius c y ≠ 0 := (lt_of_lt_of_le (by norm_num) (h.le_radius hyR)).ne'
  have hdu' : ∀ k : Fin 2, DifferentiableAt ℝ (du k) y := fun k ↦
    (differentiableAt_rescaledVelocity_apply h.contDiff hr k).sub
      ((hP.contDiffAt_velocity_apply hy k).differentiableAt (by norm_num))
  have hpdu : ∀ k : Fin 2, (∂[m] (du k)) y =
      (∂[m] fun z ↦ rescaledVelocity c Ψ z k) y - (∂[m] fun z ↦ P.velocity z k) y := by
    intro k
    rw [hdu, partialDeriv_sub (differentiableAt_rescaledVelocity_apply h.contDiff hr k)
      ((hP.contDiffAt_velocity_apply hy k).differentiableAt (by norm_num)),
      partialDeriv_velocity_eq P hy]
  set A : ℝ^2 → ℝ := fun z ↦ du 0 z * (∂[0] Q₂) z with hA
  set B : ℝ^2 → ℝ := fun z ↦ du 1 z * (∂[1] Q₂) z with hB
  set Cq : ℝ^2 → ℝ := fun z ↦ 2 * d * Q₂ z with hCq
  have eΘ : temperatureResidualLower P χ ν c Ψ = fun z ↦ -(A z + B z) + Cq z := by
    funext z
    simp only [temperatureResidualLower, advectiveDerivative_eq_sum_mul_partialDeriv,
      Fin.sum_univ_two, PiLp.sub_apply, hA, hB, hCq, hdu, hd, hQ₂]
  have hdA : DifferentiableAt ℝ A y := (hdu' 0).mul (hdQk 0)
  have hdB : DifferentiableAt ℝ B y := (hdu' 1).mul (hdQk 1)
  have hdC : DifferentiableAt ℝ Cq y := (differentiableAt_const _).mul hdQ
  have h1 : (∂[m] (temperatureResidualLower P χ ν c Ψ)) y =
      (∂[m] (fun z ↦ -(A z + B z))) y + (∂[m] Cq) y := by
    rw [eΘ]; exact partialDeriv_add (f := fun z ↦ -(A z + B z)) (g := Cq) (hdA.add hdB).neg hdC
  have h2 : (∂[m] (fun z ↦ -(A z + B z))) y = -((∂[m] A) y + (∂[m] B) y) := by
    have e := partialDeriv_neg (i := m) (f := fun z ↦ A z + B z) (x := y)
    rw [partialDeriv_add hdA hdB] at e
    exact e
  have hA' : (∂[m] A) y = (∂[m] (du 0)) y * (∂[0] Q₂) y + du 0 y * (∂[m] (∂[0] Q₂)) y :=
    partialDeriv_mul (f := du 0) (g := ∂[0] Q₂) (hdu' 0) (hdQk 0)
  have hB' : (∂[m] B) y = (∂[m] (du 1)) y * (∂[1] Q₂) y + du 1 y * (∂[m] (∂[1] Q₂)) y :=
    partialDeriv_mul (f := du 1) (g := ∂[1] Q₂) (hdu' 1) (hdQk 1)
  have hC' : (∂[m] Cq) y = 2 * d * (∂[m] Q₂) y := by
    have e := partialDeriv_mul (i := m) (f := fun _ : ℝ^2 ↦ 2 * d) (g := Q₂)
      (differentiableAt_const _) hdQ
    rw [partialDeriv_const, zero_mul, zero_add] at e
    exact e
  rw [h1, h2, hA', hB', hC', hpdu 0, hpdu 1]

/-- The jets of the residual difference are `O(ε)`: `|jₖ| ≤ J ε` with
`J = Σₖ |D²ₖW̄(0)| + 4 |θ̄_xx(0)|`. -/
theorem abs_residualDifferenceJet_le (hP : P.Spec) {ν c ε : ℝ} {Ψ : ℝ^2 → ℝ}
    (h : IsProfileVelocityComparison P ν c ε Ψ) (hν : 0 ≤ ν) (k : Fin 3) :
    |residualDifferenceJet P c Ψ k| ≤
      (|P.state.originJet 0| + |P.state.originJet 1| + |P.state.originJet 2| +
        4 * |xxDerivAtOrigin P.temperature|) * ε := by
  have hε := h.error_nonneg
  have hc := h.scale_pos
  have hcε : c ≤ ε := by have := h.scale_le_error; nlinarith
  have hd : rescaledStrain c Ψ - strainAtOrigin P.vorticity =
      profileVorticityRate P c Ψ - P.vorticityRate := by
    rw [profileVorticityRate, FrozenProfile.vorticityRate, hP.strain_eq]; ring
  have hdε : |rescaledStrain c Ψ - strainAtOrigin P.vorticity| ≤ ε := by rw [hd]; exact h.rate
  have hJk : |P.state.originJet k| ≤
      |P.state.originJet 0| + |P.state.originJet 1| + |P.state.originJet 2| := by
    fin_cases k <;> simp <;> linarith [abs_nonneg (P.state.originJet 0),
      abs_nonneg (P.state.originJet 1), abs_nonneg (P.state.originJet 2)]
  have hθ := abs_nonneg (xxDerivAtOrigin P.temperature)
  unfold residualDifferenceJet
  calc _ ≤ |rescaledStrain c Ψ - strainAtOrigin P.vorticity| * |P.state.originJet k| +
        |if k = 0 then 4 * c * xxDerivAtOrigin P.temperature else 0| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ ε * (|P.state.originJet 0| + |P.state.originJet 1| + |P.state.originJet 2|) +
        4 * |xxDerivAtOrigin P.temperature| * ε := by
        refine add_le_add (mul_le_mul hdε hJk (abs_nonneg _) hε) ?_
        split_ifs
        · rw [abs_mul, abs_mul, abs_of_pos hc]; norm_num; nlinarith
        · simp only [abs_zero]; positivity
    _ = _ := by ring

end Components

/-! ### The comparisons at the comparison times -/

section ComparisonTimes

variable {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ} {ν₂ : ℝ}

/-- **The profile velocity comparisons at comparison times**: for `γ ≤ 1/32` there are `K` and
`ν₁` such that at every comparison time of a bootstrap history with `ν ≥ ν₁` and `δ ≤ ν₁⁻¹` the
3D velocity of the truncated profile and `ū` satisfy `IsProfileVelocityComparison` with the
error `K (δ + ν^{-γ})`, by `exists_profileVelocityComparison` and
`exists_profileVelocityHolderComparison`. -/
theorem SplitHistory.exists_isProfileVelocityComparison (hP : P.Spec) (B : Budgets D) {γ : ℝ}
    (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t →
        IsProfileVelocityComparison P ν (S.scale t) (K * (δ + ν ^ (-γ))) (S.profileStream t) := by
  -- the pointwise and the two-point comparison of the profile velocities
  obtain ⟨Kv, νv, hKv, hνv, hvel⟩ := exists_profileVelocityComparison (D := D) hP (χ := χ)
    (ν₂ := ν₂) hγ
  obtain ⟨Kh, νh, hKh, hνh, hhol⟩ := exists_profileVelocityHolderComparison (D := D) (B := B)
    hP (χ := χ) (ν₂ := ν₂) (by linarith : γ ≤ 1 / 4)
  set Kε := Kv + Kh + 1 with hKε
  have hKε0 : 1 ≤ Kε := by rw [hKε]; linarith
  set ν₁ := max (max νv νh) 1024 with hν₁
  refine ⟨Kε, ν₁, by positivity, by rw [hν₁]; exact le_max_of_le_right (by norm_num),
    fun ν hν δ hδ S t ht ↦ ?_⟩
  have hνv' : νv ≤ ν := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hν
  have hνh' : νh ≤ ν := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hν
  have hν1024 : 1024 ≤ ν := (le_max_right _ _).trans hν
  have hδv : δ ≤ νv⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _ |>.trans
    (le_max_left _ _)))
  have hδh : δ ≤ νh⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_right _ _ |>.trans
    (le_max_left _ _)))
  have hδ1024 : δ ≤ 1 / 1024 := by
    have := hδ.trans (inv_anti₀ (by norm_num) (le_max_right _ _ : (1024 : ℝ) ≤ ν₁))
    simpa using this
  have hν1 : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  -- the profile stream at the comparison time, and `C_l (ν + 1) ≤ C_l (1 + S(t)) < δ`
  have hIP := hS.isSupportedRescaledStream_profile hP hν1 ht.mem
  set c := S.scale t with hcdef
  have hc : 0 < c := hIP.scale_pos
  have hcS : c * (1 + S.support t) < δ := (hS.support t ht.mem).trans_le (min_le_left _ _)
  have hνS : ν ≤ S.support t := hS.support_ge.trans (SplitHistory.support_zero_le S t)
  have hσ0 : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  set σ := δ + ν ^ (-γ) with hσ
  have hσδ : δ ≤ σ := by rw [hσ]; linarith
  have hσε : σ ≤ Kε * σ := by nlinarith
  have hcν : c * (ν + 1) ≤ c * (1 + S.support t) := by
    apply mul_le_mul_of_nonneg_left _ hc.le; linarith
  -- the disc `|x| ≤ 2ν + 1` lies in the disc of the velocity estimates and in the active disc
  exact
    { scale_pos := hc
      scale_le := by nlinarith
      scale_le_error := by linarith
      contDiff := hIP.stream.contDiff
      odd := hIP.stream.odd
      close := fun x hx hxR ↦ by
        have hxc : ‖x‖ < cutoffRadius c 4 := by
          rw [cutoffRadius, show (4 : ℝ) ^ 4 * c = 256 * c by norm_num, inv_eq_one_div,
            lt_div_iff₀ (by positivity)]
          nlinarith
        exact ((hvel ν hνv' δ hδv S t ht).1 x hx hxc).mono (by nlinarith) hx.1.le hx.2.le
      rate := (hvel ν hνv' δ hδv S t ht).2.trans (by nlinarith)
      holder := fun x hx z hz hxR hzR ↦ by
        have hact : 2 * ν + 1 ≤ S.activeRadius B t := by
          unfold SplitHistory.activeRadius
          linarith [le_max_right B.spaceTime.support 0]
        exact IsVelocityHolderClose.mono (hhol ν hνh' δ hδh S t ht x hx z hz
          (hxR.trans hact) (hzR.trans hact)) (by nlinarith) }

end ComparisonTimes

end Euler.BoundaryBlowup
