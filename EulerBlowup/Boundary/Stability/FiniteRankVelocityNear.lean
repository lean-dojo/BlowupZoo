/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankVelocityStrain
public import EulerBlowup.Boundary.Stability.PerturbationHolderComparison
public import EulerBlowup.Boundary.Stability.VelocityTermIncrement
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The finite-rank velocity-term difference near the origin

## Motivation

Near the origin the Hölder weights of the energy blow up like `|x|^{-5/2}`. Does the difference
of the Euler and the planar velocity terms of `Ŵ₂`, with its jets corrected, vanish fast enough
there for its weighted Hölder differences to be of size `δ + ν^{-γ}`? (step 4 of the Euler
outline, the nonlinear terms of `Ŵ₂` in Part I, Section 6.4.9; questions `bb-steps` and
`bb-euler`)

## The idea

Near the origin the Hölder weights are `ψⱼ ≲ |x|^{-5/2}` and the jet-corrected velocity-term
difference `T = velocityTermDifference c φ ψ Ŵ₂` vanishes to third order, so its weighted Hölder
differences need the increments with the radial gain `|x|^{5/2} |x - z|^{1/2}`. The factors of `T`
that are only Hölder are the velocity-gradient differences of the perturbation, whose increments
are `O(σ |x|^{1/2} |x - z|^{1/2})` near the origin, `σ = δ + ν^{-γ}`. They are the sum of the
increments of the remainder and of the finite-rank part. The other factors are the velocity
differences, which are second-order close to a strain flow, and `Ŵ₂` and the nonlinear ranges
with their Taylor bounds at the origin.

## Main results

* `exists_perturbationVelocity_increment`: at `x₁, z₁ > 0` with `32 |x - z| ≤ |x| < 1/4`, every
  entry of the gradient of `u_E(φ) - ∇^⊥ψ` has increment at most
  `K σ |x|^{1/2} |x - z|^{1/2}` (all profiles with `P.Spec`, all data and budgets with the bundle
  and the vorticity budgets of the modes, all bootstrap times and all half-plane streams `ψ` of
  `ω`; `K` and the threshold are chosen before `ν`, `δ`, the history and the time).
* `exists_velocityTermDifference_near`: there is a radius `0 < a ≤ 1/8` with
  `|Tⱼ(y)| ≤ K σ y₀ |y|²` on the quadrant inside `2a` and
  `|Tⱼ(x) - Tⱼ(z)| ≤ K σ |x|^{5/2} |x - z|^{1/2}` for `32 |x - z| ≤ |x| < a` (the same scope).
* `exists_velocityTermDifference_holder_near`: the weighted forms `|Tⱼ ψⱼ| ≤ K σ |y|^{1/2}` and
  `|Tⱼ ψⱼ (x) - Tⱼ ψⱼ (z)| ≤ K σ |x - z|^{1/2}` on the same sets (the same scope).

## Relations

The increments of the remainder are `exists_remainderVelocity_increment`
(`FiniteRankVelocityStrain.lean`) and those of the finite-rank part come from
`exists_finiteRankVelocity_expansion` (`FiniteRankVelocity.lean`). The second-order closeness
to the strain is `exists_isVelocityStrainClose_remainder` and
`exists_isVelocityStrainClose_finiteRankPart` (`FiniteRankVelocityStrain.lean`), the strain is
`exists_strainComparison` (`InnerComparisons.lean`), the pointwise bounds of `T` are
`abs_velocityTermDifference_component_le` (`FiniteRankVelocityComparison.lean`) and
`abs_velocityTermDifference_sub_le_of_near` (`VelocityTermIncrement.lean`), and the bounds of
`Ŵ₂` near the origin are `SplitHistory.exists_finiteRankPart_jet_le`
(`FiniteRankNearOrigin.lean`).

`exists_finiteRankVelocityHolder` (`FiniteRankVelocityHolder.lean`) joins
`exists_velocityTermDifference_holder_near` with the estimate away from the origin of
`FiniteRankVelocityFar.lean`. No other module uses the results of this module.

## What stays open

The vorticity budgets of the modes (`ModeVorticityCertificates`) are a hypothesis, with `P.Spec`
and the bundle. The constants and the radius `a` are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.4.9.
-/

@[expose] public noncomputable section

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped Topology

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-! ### The velocity gradients of the perturbation near the origin -/

/-- **The increments of the velocity gradients of the perturbation near the origin**: from
`P.Spec`, the certificates and the vorticity budgets of the modes there are `K ≥ 0` and `ν₁ ≥ 1`
such that at every bootstrap time, for every half-plane stream `ψ` of `ω`, at `x₁, z₁ > 0` with
`32 |x - z| ≤ |x| < 1/4`, every entry of the gradient of `u_E(φ) - ∇^⊥ψ` has increment at most
`K (δ + ν^{-γ}) |x|^{1/2} |x - z|^{1/2}`. The gradients split as those of the remainder
(`φ₁`, `ψ - ψ₂`) and of the finite-rank part (`φ - φ₁`, `ψ₂`) (`velocityGradient_sub_add`); the
second has increments `O(δ |x|^{3/2} |x - z|^{1/2})` after the vertical term `C_l m x₁`, whose
increment is `C_l |m| |x - z| ≤ K δ |x - z|`. -/
theorem exists_perturbationVelocity_increment (hP : P.Spec) (C : Certificates P D B)
    {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b) {χ : ℝ → ℝ} {ν₂ γ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ →
      ∀ (S : SplitHistory) (t : ℝ), S.IsBootstrapTime P D χ ν B ν₂ δ t →
      ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
      ∀ x z : ℝ^2, 0 < x 1 → 0 < z 1 → ‖x‖ < 1 / 4 → 32 * ‖x - z‖ ≤ ‖x‖ → ∀ j k : Fin 2,
        |((∂[k] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y j) x -
              (∂[k] fun y ↦ planarStreamVelocity ψ y j) x) -
            ((∂[k] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y j) z -
              (∂[k] fun y ↦ planarStreamVelocity ψ y j) z)| ≤
          K * (δ + ν ^ (-γ)) * ‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨K₁, ν₁, hK₁, hν₁, hrem⟩ :=
    exists_remainderVelocity_increment hP C (B := B) (χ := χ) (ν₂ := ν₂) (γ := γ)
  obtain ⟨Kv, νv, hKv, hνv, hexp⟩ :=
    exists_finiteRankVelocity_expansion hP C hV (χ := χ) (ν₂ := ν₂)
  refine ⟨K₁ + 2 * Kv, max ν₁ νv, by positivity, le_max_of_le_right hνv,
    fun ν hν δ hδ S t ht ψ hψ x z hx1 hz1 hx hxz ↦ ?_⟩
  have hν₁' : ν₁ ≤ ν := (le_max_left _ _).trans hν
  have hνv' : νv ≤ ν := (le_max_right _ _).trans hν
  have hν0 : 0 < ν := by linarith
  have hδ₁ : δ ≤ ν₁⁻¹ := hδ.trans (inv_anti₀ hν₁ (le_max_left _ _))
  have hδv : δ ≤ νv⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_right _ _))
  have hδ1 : δ ≤ 1 := hδv.trans (inv_le_one_of_one_le₀ hνv)
  obtain ⟨hc, hcδ⟩ := ht.scale_lt hP hν0
  have hS := ht.history.toIsSupportedHistory
  have hEt : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t ⟨ht.mem.1, le_rfl⟩).trans
      ht.energy_lt.le
  obtain ⟨-, -, hIS₁, -, -, -, -⟩ := hS.remainder_omega_mem_weighted hP C hν0 ht.mem hEt
  obtain ⟨hIS₂, -⟩ := hS.isSupportedRescaledStream_finiteRankPart hP C hν0 ht.mem hEt
  obtain ⟨-, hψ₂, -⟩ := hS.finiteRankStreams C ht.mem
  have hψ₁ := hψ.sub hψ₂
  set c := S.scale t with hcdef
  -- the split of the gradients at the points of the half disc
  have hsplit : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ j k : Fin 2,
      (∂[k] fun w ↦ rescaledVelocity c (S.stream t) w j) y -
          (∂[k] fun w ↦ planarStreamVelocity ψ w j) y =
        ((∂[k] fun w ↦ rescaledVelocity c (S.remainderStream t) w j) y -
            (∂[k] fun w ↦ planarStreamVelocity (fun w ↦ ψ w - S.modeStream t w) w j) y) +
          ((∂[k] fun w ↦ rescaledVelocity c
              (fun w ↦ S.stream t w - S.remainderStream t w) w j) y -
            (∂[k] fun w ↦ planarStreamVelocity (S.modeStream t) w j) y) := by
    intro y hy hyr j k
    have hcy : c * y 1 < 1 := by
      have h1 : y 1 ≤ ‖y‖ := (le_abs_self _).trans (abs_apply_le_norm y 1)
      have h2 : c * y 1 ≤ c * 1 := mul_le_mul_of_nonneg_left (by linarith) hc.le
      linarith
    have hHn := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem
      (show y ∈ upperHalfPlane from hy)
    have hφ : S.stream t =
        fun w ↦ S.remainderStream t w + (S.stream t w - S.remainderStream t w) := by
      funext w; ring
    have h := velocityGradient_sub_add (c := c) (ψ₁ := fun w ↦ ψ w - S.modeStream t w)
      hIS₁.stream.contDiff hIS₂.stream.contDiff hcy (hψ₁.contDiffOn.contDiffAt hHn)
      (hψ₂.contDiffOn.contDiffAt hHn) (by funext w; ring) k j
    rw [← hφ] at h
    exact h
  have hxr : ‖x‖ < 1 := by linarith
  have hzr : ‖z‖ < 1 := by
    have h1 := norm_sub_norm_le z x
    rw [norm_sub_rev] at h1
    linarith [norm_nonneg (x - z)]
  -- the sizes
  have hσδ : δ ≤ δ + ν ^ (-γ) := le_add_of_nonneg_right (Real.rpow_nonneg hν0.le _)
  have hδ0 : 0 ≤ δ := hc.le.trans hcδ.le
  have ht0 := norm_nonneg (x - z)
  have htx : ‖x - z‖ ≤ ‖x‖ := by linarith
  have hq0 : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht0 _
  have hW32 : ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) ≤
      ‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right (rpow_three_halves_le_rpow_half (norm_nonneg x) hxr.le) hq0
  have hWt : ‖x - z‖ ≤ ‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    le_rpow_half_mul_rpow_half ht0 htx
  set W := ‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) with hWdef
  have hW0 : 0 ≤ W := by positivity
  set σ := δ + ν ^ (-γ) with hσ
  obtain ⟨-, hcm, -, hinc⟩ := hexp ν hνv' δ hδv S t ht
  set m := (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (fun w ↦ S.stream t w - S.remainderStream t w))) 0
    with hm
  have hKvδ : Kv * δ * ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) ≤ Kv * σ * W := by
    rw [mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hσδ hKv) hW32 (by positivity) (by positivity)
  have hcmW : |c * m| * ‖x - z‖ ≤ Kv * σ * W :=
    mul_le_mul (hcm.trans (mul_le_mul_of_nonneg_left hσδ hKv)) hWt ht0 (by positivity)
  -- the finite-rank part
  have hmode : ∀ j k : Fin 2,
      |((∂[k] fun w ↦ rescaledVelocity c
              (fun w ↦ S.stream t w - S.remainderStream t w) w j) x -
            (∂[k] fun w ↦ planarStreamVelocity (S.modeStream t) w j) x) -
          ((∂[k] fun w ↦ rescaledVelocity c
              (fun w ↦ S.stream t w - S.remainderStream t w) w j) z -
            (∂[k] fun w ↦ planarStreamVelocity (S.modeStream t) w j) z)| ≤
        2 * Kv * σ * W := by
    have h2 : Kv * σ * W ≤ 2 * Kv * σ * W := by
      have : 0 ≤ Kv * σ * W := by positivity
      linarith
    refine Fin.forall_fin_two.2 ⟨fun k ↦ ((hinc x z hx1 hz1 hx hxz k).1.trans hKvδ).trans h2,
      fun k ↦ ?_⟩
    have h := (hinc x z hx1 hz1 hx hxz k).2
    set q : ℝ^2 → ℝ := fun y ↦ if k = 0 then 0 else c * m * y 1 with hqdef
    have hq : |q x - q z| ≤ |c * m| * ‖x - z‖ := by
      have h1 : |x 1 - z 1| ≤ ‖x - z‖ := by simpa using PiLp.norm_apply_le (x - z) 1
      by_cases hk : k = 0
      · simp only [hqdef, hk, ite_true, sub_zero, abs_zero]; positivity
      · simp only [hqdef, hk, ite_false]
        rw [show c * m * x 1 - c * m * z 1 = c * m * (x 1 - z 1) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have e : ∀ a b p p' : ℝ, a - b = ((a - p) - (b - p')) + (p - p') := fun a b p p' ↦ by ring
    rw [e _ _ (q x) (q z)]
    calc _ ≤ |((∂[k] fun w ↦ rescaledVelocity c
              (fun w ↦ S.stream t w - S.remainderStream t w) w 1) x -
            (∂[k] fun w ↦ planarStreamVelocity (S.modeStream t) w 1) x - q x) -
          ((∂[k] fun w ↦ rescaledVelocity c
              (fun w ↦ S.stream t w - S.remainderStream t w) w 1) z -
            (∂[k] fun w ↦ planarStreamVelocity (S.modeStream t) w 1) z - q z)| +
          |q x - q z| := abs_add_le _ _
      _ ≤ Kv * σ * W + Kv * σ * W := add_le_add (h.trans hKvδ) (hq.trans hcmW)
      _ = 2 * Kv * σ * W := by ring
  intro j k
  rw [hsplit x hx1 hxr j k, hsplit z hz1 hzr j k]
  have hR := hrem ν hν₁' δ hδ₁ S t ht ψ hψ x z hx1 hz1 hx hxz j k
  have e : ∀ a b p q : ℝ, (a + b) - (p + q) = (a - p) + (b - q) := fun a b p q ↦ by ring
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ K₁ * σ * ‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) + 2 * Kv * σ * W :=
        add_le_add hR (hmode j k)
    _ = (K₁ + 2 * Kv) * σ * ‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by rw [hWdef]; ring

/-! ### The velocity-term difference near the origin -/

/-- **The velocity-term difference on `Ŵ₂` near the origin**: from `P.Spec`, the certificates and
the vorticity budgets of the modes there are `K ≥ 0`, `ν₁ ≥ 1` and a radius `0 < a ≤ 1/8` such that
at every bootstrap time, for every half-plane stream `ψ` of `ω`, the components of
`T = velocityTermDifference c φ ψ Ŵ₂` have `|Tⱼ(y)| ≤ K σ y₀ |y|²` on the quadrant inside `2a`
(`abs_velocityTermDifference_component_le`) and
`|Tⱼ(x) - Tⱼ(z)| ≤ K σ |x|² |x|^{1/2} |x - z|^{1/2}` for `x`, `z` in the quadrant with
`32 |x - z| ≤ |x| < a` (`abs_velocityTermDifference_sub_le_of_near`). The velocities are
second-order close to the strain by the two near-origin fields
(`IsComparisonPoint.isVelocityStrainClose`), their gradient increments are
`exists_perturbationVelocity_increment`, the strain is `exists_strainComparison`, and `Ŵ₂` and the
nonlinear ranges have the bounds of `SplitHistory.exists_finiteRankPart_jet_le` and
`exists_abs_nonlinearRange_sub_jetMonomial_le`. -/
theorem exists_velocityTermDifference_near (hP : P.Spec) (C : Certificates P D B)
    {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b) {χ : ℝ → ℝ} {ν₂ γ : ℝ} :
    ∃ K ν₁ a, 0 ≤ K ∧ 1 ≤ ν₁ ∧ 0 < a ∧ a ≤ 1 / 8 ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ →
      ∀ (S : SplitHistory) (t : ℝ), S.IsBootstrapTime P D χ ν B ν₂ δ t →
      ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j : Fin 3,
        (∀ y ∈ quadrant, ‖y‖ < 2 * a →
          |(velocityTermDifference (S.scale t) (S.stream t) ψ
            (S.finiteRankPart P D χ ν t)).component j y| ≤
              K * (δ + ν ^ (-γ)) * (y 0 * ‖y‖ ^ 2)) ∧
        ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ < a → 32 * ‖x - z‖ ≤ ‖x‖ →
          |(velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).component j x -
            (velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).component j z| ≤
          K * (δ + ν ^ (-γ)) * (‖x‖ ^ 2 * (‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ))) := by
  obtain ⟨K₁, ν₁, r₁, hK₁, hν₁, hr₁, hrem⟩ :=
    exists_isVelocityStrainClose_remainder hP C (B := B) (χ := χ) (ν₂ := ν₂) (γ := γ)
  obtain ⟨K₂, ν₂', r₂, hK₂, hν₂', hr₂, hmode⟩ :=
    exists_isVelocityStrainClose_finiteRankPart hP C hV (χ := χ) (ν₂ := ν₂) (γ := γ)
  obtain ⟨KI, νI, hKI, hνI, hinc⟩ :=
    exists_perturbationVelocity_increment hP C hV (χ := χ) (ν₂ := ν₂) (γ := γ)
  obtain ⟨Ks, νs, hKs, hνs, hstr⟩ :=
    exists_strainComparison hP C hV (B := B) (χ := χ) (ν₂ := ν₂) (γ := γ)
  obtain ⟨KG, νG, hKG, hνG, hG⟩ :=
    SplitHistory.exists_finiteRankPart_jet_le (χ := χ) (ν₂ := ν₂) hP C 1
  obtain ⟨KN, hKN, hN⟩ := exists_abs_nonlinearRange_sub_jetMonomial_le 1
  set a := min (min r₁ r₂ / 2) (1 / 8) with hadef
  have ha0 : 0 < a := lt_min (by positivity) (by norm_num)
  have ha8 : a ≤ 1 / 8 := min_le_right _ _
  have ha₁ : 2 * a ≤ r₁ := by
    have := min_le_left (min r₁ r₂ / 2) (1 / 8); have := min_le_left r₁ r₂; linarith
  have ha₂ : 2 * a ≤ r₂ := by
    have := min_le_left (min r₁ r₂ / 2) (1 / 8); have := min_le_right r₁ r₂; linarith
  set ε₀ := K₁ + K₂ + KI with hε₀
  set Kg := KG + KN with hKg
  have hε₀0 : 0 ≤ ε₀ := by positivity
  have hKg0 : 0 ≤ Kg := by positivity
  set K := 48 * (ε₀ + Ks) * (Kg + Kg * Kg) + (Ks * (Kg * Kg + 5 * Kg) + 4 * ε₀ * Kg) with hKdef
  have hK0 : 0 ≤ K := by positivity
  set ν₀ := max (max ν₁ ν₂') (max (max νI νs) νG) with hν₀def
  have hν₀1 : 1 ≤ ν₀ := hνG.trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨K, ν₀, a, hK0, hν₀1, ha0, ha8, fun ν hν δ hδ S t ht ψ hψ j ↦ ?_⟩
  have hν1 : 1 ≤ ν := hν₀1.trans hν
  have hν0 : 0 < ν := by linarith
  have hδ' : ∀ {μ : ℝ}, 0 < μ → μ ≤ ν₀ → μ ≤ ν ∧ δ ≤ μ⁻¹ := fun hμ hμν ↦
    ⟨hμν.trans hν, hδ.trans (inv_anti₀ hμ hμν)⟩
  obtain ⟨h1ν, h1δ⟩ := hδ' hν₁ ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨h2ν, h2δ⟩ := hδ' hν₂' ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨hIν, hIδ⟩ := hδ' (by linarith) ((le_max_left _ _).trans
    ((le_max_left _ _).trans (le_max_right _ _)))
  obtain ⟨hsν, hsδ⟩ := hδ' (by linarith) ((le_max_right _ _).trans
    ((le_max_left _ _).trans (le_max_right _ _)))
  obtain ⟨hGν, hGδ⟩ := hδ' (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
  have hS := ht.history.toIsSupportedHistory
  obtain ⟨hc, hcδ⟩ := ht.scale_lt hP hν0
  have hδ1 : δ ≤ 1 := hGδ.trans (inv_le_one_of_one_le₀ hνG)
  set σ := δ + ν ^ (-γ) with hσdef
  have hσ : 0 ≤ σ := add_nonneg (hc.le.trans hcδ.le) (Real.rpow_nonneg hν0.le _)
  set c := S.scale t with hcdef
  set G := S.finiteRankPart P D χ ν t with hGdef
  have hEt : S.energy P χ ν t ≠ ⊤ :=
    ((le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t
      ⟨ht.mem.1, le_rfl⟩).trans_lt (ht.energy_lt.trans ENNReal.ofReal_lt_top)).ne
  have hφc : ContDiff ℝ 2 (S.stream t) :=
    (hS.isSupportedRescaledStream_perturbation hP hν0 ht.mem).stream.contDiff
  have hco : ∀ (y : ℝ^2) (k : Fin 2), |y k| ≤ ‖y‖ := fun y k ↦ by
    simpa using PiLp.norm_apply_le y k
  have hcy : ∀ y : ℝ^2, ‖y‖ < 1 → c * y 1 < 1 := fun y hy ↦ by
    have h1 : y 1 ≤ 1 := ((le_abs_self _).trans (hco y 1)).trans hy.le
    have h2 : c * y 1 ≤ c * 1 := mul_le_mul_of_nonneg_left h1 hc.le
    linarith
  have h2a : 2 * a < 1 := by linarith
  -- the second-order closeness on the quadrant inside `2a`
  have hVy : ∀ y ∈ quadrant, ‖y‖ < 2 * a → IsVelocityStrainClose (rescaledVelocity c (S.stream t))
      (planarStreamVelocity ψ) (rescaledStrain c (S.stream t) - streamStrain ψ) (ε₀ * σ) y := by
    intro y hy hyr
    have hcp := hS.isComparisonPoint hP C hν0 ht.mem hEt hψ hy.2 (hcy y (hyr.trans h2a)).ne
    have h := hcp.isVelocityStrainClose hψ (hS.split.modeStream t ht.mem)
      (hrem ν h1ν δ h1δ S t ht ψ hψ y hy (hyr.trans_le ha₁))
      (hmode ν h2ν δ h2δ S t ht y hy (hyr.trans_le ha₂))
    refine h.mono ?_ hy.1.le
    have : K₁ * σ + K₂ * σ + KI * σ = ε₀ * σ := by rw [hε₀]; ring
    have := mul_nonneg hKI hσ
    linarith
  -- the strain
  have hs : ∀ y ∈ quadrant, ‖y‖ < 1 →
      |rescaledStrain c (S.stream t) - streamStrain ψ| ≤ Ks * σ := by
    intro y hy hyr
    have hcp := hS.isComparisonPoint hP C hν0 ht.mem hEt hψ hy.2 (hcy y hyr).ne
    rw [hcp.perturbationStrain]
    exact hstr ν hsν δ hsδ S t ht
  -- the bounds of `Ŵ₂` and of the nonlinear ranges
  have hcoef := hS.split.continuousOn_coefficient_Icc ht.mem
  have hGc : ∀ i, ContDiff ℝ 2 (G.component i) := fun i ↦
    (C.contDiff_duhamelSum_component ht.mem.1 hcoef i).of_le (by norm_num)
  have hKGg : KG ≤ Kg := by linarith
  have hKNg : KN ≤ Kg := by linarith
  have upG : ∀ {u v : ℝ}, 0 ≤ v → u ≤ KG * v → u ≤ Kg * v := fun hv h ↦
    h.trans (mul_le_mul_of_nonneg_right hKGg hv)
  have upN : ∀ {u v : ℝ}, 0 ≤ v → u ≤ KN * v → u ≤ Kg * v := fun hv h ↦
    h.trans (mul_le_mul_of_nonneg_right hKNg hv)
  have hGj := fun i ↦ hG ν hGν δ hGδ S t ht i
  have ha : ∀ i, |G.originJet i| ≤ Kg := fun i ↦ (hGj i).1.trans hKGg
  have hGb : ∀ i, ∀ y ∈ quadrant, ‖y‖ < 1 →
      |G.component i y| ≤ Kg * ‖y‖ ^ 2 ∧ (∀ k : Fin 2, |(∂[k] (G.component i)) y| ≤ Kg * ‖y‖) ∧
      (∀ k l : Fin 2, |(∂[l] (∂[k] (G.component i))) y| ≤ Kg) ∧
      (∀ k : Fin 2, |(∂[k] (G.jetRemainder i)) y| ≤ Kg * ‖y‖ ^ 2) ∧
      (∀ k l : Fin 2, |(∂[l] (∂[k] (G.jetRemainder i))) y| ≤ Kg * ‖y‖) ∧
      ∀ k : Fin 2, |(∂[k] fun y ↦ (nonlinearRange i).component i y - jetMonomial i y) y| ≤
        Kg * ‖y‖ ^ 2 := by
    intro i y hy hyr
    obtain ⟨⟨b1, b2, b3⟩, ⟨-, b5, b6⟩, b7⟩ := (hGj i).2.1 y hy hyr.le
    have hy0 : y 0 ≤ ‖y‖ := (le_abs_self _).trans (hco y 0)
    have hn := norm_nonneg y
    have hyy : y 0 * ‖y‖ ≤ ‖y‖ ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hy0 hn
    refine ⟨upG (by positivity) (b1.trans (mul_le_mul_of_nonneg_left hyy hKG)),
      Fin.forall_fin_two.2 ⟨upG hn b2, upG hn (b3.trans (mul_le_mul_of_nonneg_left hy0 hKG))⟩,
      fun k l ↦ (b7 k l).1.trans hKGg,
      Fin.forall_fin_two.2 ⟨upG (by positivity) b5,
        upG (by positivity) (b6.trans (mul_le_mul_of_nonneg_left hyy hKG))⟩,
      fun k l ↦ upG hn (b7 k l).2, fun k ↦ upN (by positivity) ((hN i y hy.2 hyr).2 k)⟩
  have hψc : ∀ y ∈ quadrant, ContDiffAt ℝ 2 ψ y := fun y hy ↦
    hψ.contDiffOn.contDiffAt (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy.2)
  refine ⟨fun y hy hyr ↦ ?_, fun x hx z hz hxa hxz ↦ ?_⟩
  · -- the size near the origin
    have hyr1 : ‖y‖ < 1 := hyr.trans h2a
    have hx0 : 0 ≤ y 0 := hy.1.le
    have hGy : ∀ i, |G.originJet i| ≤ Kg ∧
        (|G.component i y| ≤ Kg * (y 0 * ‖y‖) ∧ |(∂[0] (G.component i)) y| ≤ Kg * ‖y‖ ∧
          |(∂[1] (G.component i)) y| ≤ Kg * y 0) ∧
        (|G.jetRemainder i y| ≤ Kg * (y 0 * ‖y‖ ^ 2) ∧
          |(∂[0] (G.jetRemainder i)) y| ≤ Kg * ‖y‖ ^ 2 ∧
          |(∂[1] (G.jetRemainder i)) y| ≤ Kg * (y 0 * ‖y‖)) := by
      intro i
      obtain ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩, -⟩ := (hGj i).2.1 y hy hyr1.le
      exact ⟨ha i, ⟨upG (by positivity) b1, upG (by positivity) b2, upG hx0 b3⟩,
        upG (by positivity) b4, upG (by positivity) b5, upG (by positivity) b6⟩
    have hNy : ∀ i, |(nonlinearRange i).component i y - jetMonomial i y| ≤
        Kg * (y 0 * ‖y‖ ^ 2) := fun i ↦ by
      have h := (hN i y hy.2 hyr1).1
      rw [abs_of_pos hy.1] at h
      exact upN (by positivity) h
    have hT := abs_velocityTermDifference_component_le hy (hψc y hy) (hVy y hy hyr)
      (hs y hy hyr1) (by positivity) (fun i ↦ (hGc i).differentiable (by norm_num) y) hGy hNy j
    refine hT.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have e : Ks * σ * (Kg * Kg + 5 * Kg) + 4 * (ε₀ * σ) * Kg =
        (Ks * (Kg * Kg + 5 * Kg) + 4 * ε₀ * Kg) * σ := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hσ
    have : 0 ≤ 48 * (ε₀ + Ks) * (Kg + Kg * Kg) := by positivity
    linarith
  · -- the increments near the origin
    have hxr : ‖x‖ < 1 / 4 := by linarith
    have h2x : 2 * ‖x‖ < 1 := by linarith
    have hI : ∀ j k : Fin 2, |((∂[k] fun y ↦ rescaledVelocity c (S.stream t) y j) x -
          (∂[k] fun y ↦ planarStreamVelocity ψ y j) x) -
        ((∂[k] fun y ↦ rescaledVelocity c (S.stream t) y j) z -
          (∂[k] fun y ↦ planarStreamVelocity ψ y j) z)| ≤
        ε₀ * σ * ‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
      intro j k
      refine (hinc ν hIν δ hIδ S t ht ψ hψ x z hx.2 hz.2 hxr hxz j k).trans ?_
      have hKIε : KI ≤ ε₀ := by rw [hε₀]; linarith
      gcongr
    have h := abs_velocityTermDifference_sub_le_of_near (c := c) (ε := ε₀ * σ) (S := Ks * σ)
      (K := Kg) hx hz hxz (by positivity)
      (fun y _ hyr k ↦ differentiableAt_rescaledVelocity_apply hφc
        (sub_pos.2 (hcy y (hyr.trans h2x))).ne' k)
      (fun y hy _ ↦ hψc y hy) (fun y hy hyr ↦ hVy y hy (hyr.trans (by linarith))) hI
      (hs x hx (by linarith)) hGc ha (fun i y hy hyr ↦ hGb i y hy (hyr.trans h2x)) j
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have e : 48 * (ε₀ * σ + Ks * σ) * (Kg + Kg * Kg) = 48 * (ε₀ + Ks) * (Kg + Kg * Kg) * σ := by
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hσ
    have : 0 ≤ Ks * (Kg * Kg + 5 * Kg) + 4 * ε₀ * Kg := by positivity
    linarith

/-- **The weighted velocity-term difference near the origin**: with the constants of
`exists_velocityTermDifference_near`, `|Tⱼ(y) ψⱼ(y)| ≤ K σ |y|^{1/2}` on the quadrant inside `2a`
(`ψⱼ ≤ 2 |y|^{-5/2}`) and `|Tⱼ(x) ψⱼ(x) - Tⱼ(z) ψⱼ(z)| ≤ K σ |x - z|^{1/2}` for
`32 |x - z| ≤ |x| < a` (`abs_mul_holderWeight_sub_le_of_near`). It is the half of the Hölder
form of the finite-rank velocity comparison near the origin. -/
theorem exists_velocityTermDifference_holder_near (hP : P.Spec) (C : Certificates P D B)
    {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b) {χ : ℝ → ℝ} {ν₂ γ : ℝ} :
    ∃ K ν₁ a, 0 ≤ K ∧ 1 ≤ ν₁ ∧ 0 < a ∧ a ≤ 1 / 8 ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ →
      ∀ (S : SplitHistory) (t : ℝ), S.IsBootstrapTime P D χ ν B ν₂ δ t →
      ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j : Fin 3,
        (∀ y ∈ quadrant, ‖y‖ < 2 * a →
          |(velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).component j y * holderWeight j y| ≤
            K * (δ + ν ^ (-γ)) * ‖y‖ ^ (1 / 2 : ℝ)) ∧
        ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ < a → 32 * ‖x - z‖ ≤ ‖x‖ →
          |(velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).component j x * holderWeight j x -
            (velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).component j z * holderWeight j z| ≤
          K * (δ + ν ^ (-γ)) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨K, ν₁, a, hK, hν₁, ha, ha8, hT⟩ :=
    exists_velocityTermDifference_near hP C hV (B := B) (χ := χ) (ν₂ := ν₂) (γ := γ)
  refine ⟨482 * K, ν₁, a, by positivity, hν₁, ha, ha8, fun ν hν δ hδ S t ht ψ hψ j ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hT ν hν δ hδ S t ht ψ hψ j
  have hν0 : 0 < ν := by linarith
  have hσ : 0 ≤ δ + ν ^ (-γ) :=
    add_nonneg ht.history.toIsSupportedHistory.delta_pos.le (Real.rpow_nonneg hν0.le _)
  set σ := δ + ν ^ (-γ) with hσdef
  set T := fun y ↦ (velocityTermDifference (S.scale t) (S.stream t) ψ
    (S.finiteRankPart P D χ ν t)).component j y with hTdef
  have hco : ∀ (y : ℝ^2) (k : Fin 2), |y k| ≤ ‖y‖ := fun y k ↦ by
    simpa using PiLp.norm_apply_le y k
  have hval : ∀ y ∈ quadrant, ‖y‖ < 2 * a → |T y| ≤ K * σ * ‖y‖ ^ 3 := by
    intro y hy hyr
    refine (h1 y hy hyr).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hy0 : y 0 ≤ ‖y‖ := (le_abs_self _).trans (hco y 0)
    have e : ‖y‖ ^ 3 = ‖y‖ * ‖y‖ ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hy0 (by positivity)
  refine ⟨fun y hy hyr ↦ ?_, fun x hx z hz hxa hxz ↦ ?_⟩
  · have hy0 : y ≠ 0 := Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hy
    have hr : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hψ := holderWeight_le_of_norm_le_one j hy0 (by linarith)
    have hψ0 : 0 ≤ holderWeight j y := (holderWeight_pos j hy0).le
    have e : ‖y‖ ^ 3 * ‖y‖ ^ (-(5 / 2) : ℝ) = ‖y‖ ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr]; norm_num
    rw [abs_mul, abs_of_nonneg hψ0]
    calc |T y| * holderWeight j y ≤ K * σ * ‖y‖ ^ 3 * (2 * ‖y‖ ^ (-(5 / 2) : ℝ)) :=
          mul_le_mul (hval y hy hyr) hψ hψ0 (by positivity)
      _ = 2 * (K * σ) * (‖y‖ ^ 3 * ‖y‖ ^ (-(5 / 2) : ℝ)) := by ring
      _ = 2 * (K * σ) * ‖y‖ ^ (1 / 2 : ℝ) := by rw [e]
      _ ≤ 482 * K * σ * ‖y‖ ^ (1 / 2 : ℝ) := by
          have : 0 ≤ K * σ * ‖y‖ ^ (1 / 2 : ℝ) := by positivity
          nlinarith
  · have hzr : ‖z‖ < 2 * a := by
      have h1 := norm_sub_norm_le z x
      rw [norm_sub_rev] at h1
      linarith [norm_nonneg (x - z)]
    have h := abs_mul_holderWeight_sub_le_of_near j (F := T) (A := K * σ) (by positivity) hx
      (by linarith) hxz (h2 x hx z hz hxa hxz) (hval z hz hzr)
    calc _ ≤ 482 * (K * σ) * ‖x - z‖ ^ (1 / 2 : ℝ) := h
      _ = 482 * K * σ * ‖x - z‖ ^ (1 / 2 : ℝ) := by ring

end Euler.BoundaryBlowup
