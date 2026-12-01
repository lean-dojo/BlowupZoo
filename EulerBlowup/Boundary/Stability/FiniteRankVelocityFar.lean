/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankVelocityStrain
public import EulerBlowup.Boundary.Stability.PerturbationHolderComparison
public import EulerBlowup.Boundary.Stability.VelocityTermIncrement

/-!
# The finite-rank velocity-term difference away from the origin

## Motivation

The nonlinear velocity terms of the finite-rank part `Ŵ₂` are computed with the 3D velocity in
the Euler equations and with the planar velocity in the Boussinesq ones. How large is their
jet-corrected difference away from the origin, at points and at pairs of points? (step 4 of the
Euler outline, the nonlinear terms of `Ŵ₂` in Part I, Section 6.4.9; questions `bb-steps` and
`bb-euler`)

## The idea

Away from the origin the jet-corrected velocity-term difference
`T = velocityTermDifference c φ ψ Ŵ₂` vanishes beyond `finiteRankRadius`, and inside it is a sum
of products of the velocity differences of the perturbation, which are `O(σ)` close with Hölder
close gradients, with the bounded components of `Ŵ₂` and of the nonlinear ranges. So `T` is
`O(σ)` with Hölder increments `O(σ |x - z|^{1/2})`, `σ = δ + ν^{-γ}`. On an annulus
`ρ ≤ |x| ≤ R` the weights `ψⱼ` are bounded and Lipschitz, so the same holds for `Tⱼ ψⱼ`.

## Main results

* `exists_velocityTermDifference_far`: there are `V, B₁ ≥ 0` and `ν₁ ≥ 1` such that at every
  bootstrap time, for every half-plane stream `ψ` of `ω`, `|Tⱼ| ≤ V σ` on the quadrant inside
  `finiteRankRadius B + 2`, and `|Tⱼ(x) - Tⱼ(z)| ≤ B₁ σ |x - z|^{1/2}` for the pairs there at
  distance below `1/2` (all profiles with `P.Spec`, all data and budgets with the bundle and the
  vorticity budgets of the modes, `γ ≤ 1/32`; the constants are chosen before `ν`, `δ`, the
  history and the time).
* `exists_velocityTermDifference_holder_far`: for `0 < ρ ≤ 1/2` the weighted forms
  `|Tⱼ ψⱼ| ≤ K σ` and `|Tⱼ ψⱼ (x) - Tⱼ ψⱼ (z)| ≤ K σ |x - z|^{1/2}` (for `|x - z| ≤ ρ/2`) between
  the radius `ρ` and the active radius (the same scope).

## Relations

The difference `velocityTermDifference` is defined in `ForcingComparison.lean` and its support
and pointwise form in `VelocityTermSupport.lean` and `VelocityTermIncrement.lean`. The closeness
of the velocities and of their gradients is `exists_perturbationVelocityComparison`
(`InnerComparisons.lean`) and `exists_perturbationVelocityHolderComparison`
(`PerturbationHolderComparison.lean`), the strain is `exists_strainComparison`
(`InnerComparisons.lean`).

`exists_finiteRankVelocityHolder` (`FiniteRankVelocityHolder.lean`) joins
`exists_velocityTermDifference_holder_far` with the estimate near the origin of
`FiniteRankVelocityNear.lean`. `exists_velocityTermDifference_holder_far` is the weighted form
of `exists_velocityTermDifference_far`; no other module uses the latter.

## What stays open

The vorticity budgets of the modes (`ModeVorticityCertificates`) are a hypothesis, with `P.Spec`
and the bundle. The constants are not computed; `K` depends on the radius `ρ`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.4.9.
-/

@[expose] public noncomputable section

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-! ### The velocity-term difference away from the origin -/

/-- **The velocity-term difference away from the origin, unweighted**: from `P.Spec`, the
certificates and the vorticity budgets of the modes, for `γ ≤ 1/32`, there are `V, B ≥ 0` and
`ν₁ ≥ 1` such that at every bootstrap time, for every half-plane stream `ψ` of `ω`, on the quadrant
inside `R = finiteRankRadius B + 2`, `|Tⱼ| ≤ V σ`, and `|Tⱼ(x) - Tⱼ(z)| ≤ B σ |x - z|^{1/2}` for
pairs of the active disc inside `R` at distance below `1/2`. The velocities are close
(`exists_perturbationVelocityComparison`), their gradients are Hölder close
(`exists_perturbationVelocityHolderComparison`, `IsVelocityHolderClose.abs_sub_le`), the strain
is `exists_strainComparison`, and `Ŵ₂` and the nonlinear ranges are bounded with their
derivatives (`abs_velocityTermDifference_le_of_far`). -/
theorem exists_velocityTermDifference_far (hP : P.Spec) (C : Certificates P D B)
    {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b) {χ : ℝ → ℝ} {ν₂ γ : ℝ}
    (hγ : γ ≤ 1 / 32) :
    ∃ V B₁ ν₁, 0 ≤ V ∧ 0 ≤ B₁ ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ →
      ∀ (S : SplitHistory) (t : ℝ), S.IsBootstrapTime P D χ ν B ν₂ δ t →
      ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j : Fin 3,
        (∀ y ∈ quadrant, ‖y‖ < finiteRankRadius B + 2 →
          |(velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).component j y| ≤ V * (δ + ν ^ (-γ))) ∧
        ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ < finiteRankRadius B + 2 →
          ‖z‖ < finiteRankRadius B + 2 → ‖x‖ ≤ S.activeRadius B t →
          ‖z‖ ≤ S.activeRadius B t → ‖x - z‖ < 1 / 2 →
          |(velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).component j x -
            (velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).component j z| ≤
          B₁ * (δ + ν ^ (-γ)) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨Kv, νv, hKv, hνv, hvel⟩ :=
    exists_perturbationVelocityComparison hP C hV (B := B) (χ := χ) (ν₂ := ν₂) hγ
  obtain ⟨Kh, νh, hKh, hνh, hhol⟩ :=
    exists_perturbationVelocityHolderComparison hP C hV (B := B) (χ := χ) (ν₂ := ν₂) (γ := γ)
  obtain ⟨Ks, νs, hKs, hνs, hstr⟩ :=
    exists_strainComparison hP C hV (B := B) (χ := χ) (ν₂ := ν₂) (γ := γ)
  set R := finiteRankRadius B + 2 with hRdef
  have hR1 : 1 ≤ R := by
    have : (20 : ℝ) ≤ finiteRankRadius B := le_max_right _ _
    linarith
  obtain ⟨KG, νG, hKG, hνG, hG⟩ :=
    SplitHistory.exists_finiteRankPart_jet_le (χ := χ) (ν₂ := ν₂) hP C R
  obtain ⟨Kf, hKf, hf⟩ := exists_abs_nonlinearRange_le R
  set Kg := KG * (1 + R) ^ 2 + Kf with hKgdef
  have hKg0 : 0 ≤ Kg := by positivity
  set ε₁ := 5 * R ^ (1 / 6 : ℝ) * (Kh + 5 * Kv) + Kv with hε₁
  have hε₁0 : 0 ≤ ε₁ := by positivity
  set L := max B.spaceTime.support 0 with hL
  set ν₀ := max (max (max νv νh) (max νs νG)) (max (4 * L + 1) (256 * (R + 1))) with hν₀def
  have hν₀G : νG ≤ ν₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hν₀1 : 1 ≤ ν₀ := hνG.trans hν₀G
  refine ⟨3 * (ε₁ + Ks) * (Kg + Kg * Kg) * (1 + R), 10 * (ε₁ + Ks) * (Kg + Kg * Kg) * (1 + R),
    ν₀, by positivity, by positivity, hν₀1, fun ν hν δ hδ S t ht ψ hψ j ↦ ?_⟩
  have hν1 : 1 ≤ ν := hν₀1.trans hν
  have hν0 : 0 < ν := by linarith
  have hδ' : ∀ {μ : ℝ}, 0 < μ → μ ≤ ν₀ → μ ≤ ν ∧ δ ≤ μ⁻¹ := fun hμ hμν ↦
    ⟨hμν.trans hν, hδ.trans (inv_anti₀ hμ hμν)⟩
  obtain ⟨hvν, hvδ⟩ := hδ' (by linarith) ((le_max_left _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _)))
  obtain ⟨hhν, hhδ⟩ := hδ' (by linarith) ((le_max_right _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _)))
  obtain ⟨hsν, hsδ⟩ := hδ' (by linarith) ((le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_left _ _)))
  obtain ⟨hGν, hGδ⟩ := hδ' (by linarith) hν₀G
  obtain ⟨-, hcutδ⟩ := hδ' (by positivity) ((le_max_right _ _).trans (le_max_right _ _))
  have hS := ht.history.toIsSupportedHistory
  obtain ⟨hc, hcδ⟩ := ht.scale_lt hP hν0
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
  -- the scale against the radius `R`
  have hcR : 256 * (c * (R + 1)) < 1 := by
    have h := hcδ.trans_le hcutδ
    have hpos : 0 < 256 * (R + 1) := by positivity
    have h2 : c * (256 * (R + 1)) < (256 * (R + 1))⁻¹ * (256 * (R + 1)) :=
      mul_lt_mul_of_pos_right h hpos
    rw [inv_mul_cancel₀ hpos.ne'] at h2
    linarith
  have hcRy : ∀ y : ℝ^2, ‖y‖ < R → 256 * (c * ‖y‖) < 1 := fun y hy ↦ by
    have : c * ‖y‖ ≤ c * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    linarith
  have hcy : ∀ y : ℝ^2, ‖y‖ < R → c * y 1 < 1 := fun y hy ↦ by
    have h1 : c * y 1 ≤ c * ‖y‖ :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hco y 1)) hc.le
    have := hcRy y hy
    have : 0 ≤ c * ‖y‖ := by positivity
    linarith
  have hcut : ∀ y : ℝ^2, ‖y‖ < R → ‖y‖ < cutoffRadius c 4 := fun y hy ↦ by
    have h := hcRy y hy
    rw [cutoffRadius, ← one_div, lt_div_iff₀ (by positivity)]
    norm_num
    linarith
  -- the velocities and the strain
  have hKvε : Kv ≤ ε₁ := by
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 5 * R ^ (1 / 6 : ℝ))
      (by positivity : (0 : ℝ) ≤ Kh + 5 * Kv)
    rw [hε₁]; linarith
  have hVc : ∀ y ∈ quadrant, ‖y‖ < R → IsVelocityClose (rescaledVelocity c (S.stream t))
      (planarStreamVelocity ψ) (ε₁ * σ) y := fun y hy hyR ↦
    (hvel ν hvν δ hvδ S t ht ψ hψ y hy (hcut y hyR)).mono
      (mul_le_mul_of_nonneg_right hKvε hσ) hy.1.le hy.2.le
  have hs : ∀ y ∈ quadrant, ‖y‖ < R →
      |rescaledStrain c (S.stream t) - streamStrain ψ| ≤ Ks * σ := by
    intro y hy hyR
    have hcp := hS.isComparisonPoint hP C hν0 ht.mem hEt hψ hy.2 (hcy y hyR).ne
    rw [hcp.perturbationStrain]
    exact hstr ν hsν δ hsδ S t ht
  -- the bounds of `Ŵ₂` and of the ranges inside `R`
  have hcoef := hS.split.continuousOn_coefficient_Icc ht.mem
  have hGc : ∀ i, ContDiff ℝ 2 (G.component i) := fun i ↦
    (C.contDiff_duhamelSum_component ht.mem.1 hcoef i).of_le (by norm_num)
  have hGj := fun i ↦ hG ν hGν δ hGδ S t ht i
  have hR2 : 1 ≤ (1 + R) ^ 2 := by nlinarith
  have hKGg : KG ≤ Kg := by
    have : KG ≤ KG * (1 + R) ^ 2 := le_mul_of_one_le_right hKG hR2
    linarith
  have hKG2 : KG * (1 + R) ^ 2 ≤ Kg := by linarith
  have ha : ∀ i, |G.originJet i| ≤ Kg := fun i ↦ (hGj i).1.trans hKGg
  have hGb : ∀ i, ∀ y ∈ quadrant, ‖y‖ < R →
      |G.component i y| ≤ Kg ∧ (∀ k : Fin 2, |(∂[k] (G.component i)) y| ≤ Kg) ∧
        ∀ k l : Fin 2, |(∂[l] (∂[k] (G.component i))) y| ≤ Kg := by
    intro i y hy hyR
    obtain ⟨⟨b1, b2, b3⟩, -, b7⟩ := (hGj i).2.1 y hy hyR.le
    have hy0 : y 0 ≤ ‖y‖ := (le_abs_self _).trans (hco y 0)
    have hn := norm_nonneg y
    have hyR' : ‖y‖ ≤ 1 + R := by linarith
    have hyy : y 0 * ‖y‖ ≤ (1 + R) ^ 2 := by
      rw [sq]; exact mul_le_mul (hy0.trans hyR') hyR' hn (by positivity)
    have h1 : ‖y‖ ≤ (1 + R) ^ 2 := hyR'.trans (by nlinarith)
    have h1' : y 0 ≤ (1 + R) ^ 2 := hy0.trans h1
    exact ⟨b1.trans ((mul_le_mul_of_nonneg_left hyy hKG).trans hKG2),
      Fin.forall_fin_two.2 ⟨b2.trans ((mul_le_mul_of_nonneg_left h1 hKG).trans hKG2),
        b3.trans ((mul_le_mul_of_nonneg_left h1' hKG).trans hKG2)⟩,
      fun k l ↦ (b7 k l).1.trans hKGg⟩
  have hKf' : Kf ≤ Kg := by have := mul_nonneg hKG (sq_nonneg (1 + R)); linarith
  have hfb : ∀ i, ∀ y ∈ quadrant, ‖y‖ < R →
      |(nonlinearRange i).component i y| ≤ Kg ∧
        ∀ k : Fin 2, |(∂[k] ((nonlinearRange i).component i)) y| ≤ Kg := fun i y _ hyR ↦
    ⟨(hf i y hyR.le).1.trans hKf', fun k ↦ ((hf i y hyR.le).2 k).trans hKf'⟩
  have hψc : ∀ y ∈ quadrant, ‖y‖ < R → ContDiffAt ℝ 2 ψ y := fun y hy _ ↦
    hψ.contDiffOn.contDiffAt (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy.2)
  have hu : ∀ y ∈ quadrant, ‖y‖ < R → ∀ k : Fin 2,
      DifferentiableAt ℝ (fun w ↦ rescaledVelocity c (S.stream t) w k) y := fun y _ hyR k ↦
    differentiableAt_rescaledVelocity_apply hφc (sub_pos.2 (hcy y hyR)).ne' k
  have hσe : ∀ A : ℝ, A * (ε₁ * σ + Ks * σ) = A * (ε₁ + Ks) * σ := fun A ↦ by ring
  refine ⟨fun y hy hyR ↦ ?_, fun x hx z hz hxR hzR hxA hzA hxz ↦ ?_⟩
  · have hI : ∀ j k : Fin 2, |((∂[k] fun w ↦ rescaledVelocity c (S.stream t) w j) y -
          (∂[k] fun w ↦ planarStreamVelocity ψ w j) y) -
        ((∂[k] fun w ↦ rescaledVelocity c (S.stream t) w j) y -
          (∂[k] fun w ↦ planarStreamVelocity ψ w j) y)| ≤ ε₁ * σ * ‖y - y‖ ^ (1 / 2 : ℝ) :=
      fun j k ↦ by rw [sub_self, abs_zero]; positivity
    have h := (abs_velocityTermDifference_le_of_far (c := c) (ε := ε₁ * σ) (S := Ks * σ)
      (K := Kg) (G := G) hy hy hyR hyR (by simp) (by positivity) hu hψc hVc hI (hs y hy hyR)
      hGc ha hGb hfb j).1
    refine h.trans_eq ?_
    ring
  · have hhol' := hhol ν hhν δ hhδ S t ht ψ hψ x hx z hz hxA hzA
    have hI : ∀ j k : Fin 2, |((∂[k] fun w ↦ rescaledVelocity c (S.stream t) w j) x -
          (∂[k] fun w ↦ planarStreamVelocity ψ w j) x) -
        ((∂[k] fun w ↦ rescaledVelocity c (S.stream t) w j) z -
          (∂[k] fun w ↦ planarStreamVelocity ψ w j) z)| ≤
        ε₁ * σ * ‖x - z‖ ^ (1 / 2 : ℝ) := by
      intro j k
      have h := hhol'.abs_sub_le (ε' := Kv * σ) hR1 hxR.le hxz (by positivity)
        (fun j' k' ↦ (hvel ν hvν δ hvδ S t ht ψ hψ z hz (hcut z hzR)).partialDeriv j' k') k j
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      calc 5 * R ^ (1 / 6 : ℝ) * (Kh * (δ + ν ^ (-γ)) + 5 * (Kv * σ)) =
            (5 * R ^ (1 / 6 : ℝ) * (Kh + 5 * Kv)) * σ := by rw [hσdef]; ring
        _ ≤ ε₁ * σ := mul_le_mul_of_nonneg_right (by rw [hε₁]; linarith) hσ
    have h := (abs_velocityTermDifference_le_of_far (c := c) (ε := ε₁ * σ) (S := Ks * σ)
      (K := Kg) (G := G) hx hz hxR hzR (by linarith) (by positivity) hu hψc hVc hI
      (hs x hx hxR) hGc ha hGb hfb j).2
    refine h.trans_eq ?_
    ring

/-- **The weighted velocity-term difference away from the origin**: for `γ ≤ 1/32` and
`0 < ρ ≤ 1/2` there are `K ≥ 0` and `ν₁ ≥ 1` such that at every bootstrap time, for every
half-plane stream `ψ` of `ω`, on the quadrant between `ρ` and the active radius,
`|Tⱼ(y) ψⱼ(y)| ≤ K σ`, and `|Tⱼ(x) ψⱼ(x) - Tⱼ(z) ψⱼ(z)| ≤ K σ |x - z|^{1/2}` for `|x - z| ≤ ρ/2`:
`T` vanishes beyond `finiteRankRadius` (`velocityTermDifference_duhamelSum_component_eq_zero`),
inside it `exists_velocityTermDifference_far` with the weights on the annulus
(`holderWeight_le_of_mem_annulus`, `abs_mul_holderWeight_sub_le_of_far`). It is the half of the
Hölder form of the finite-rank velocity comparison away from the origin. -/
theorem exists_velocityTermDifference_holder_far (hP : P.Spec) (C : Certificates P D B)
    {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b) {χ : ℝ → ℝ} {ν₂ γ : ℝ}
    (hγ : γ ≤ 1 / 32) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ →
      ∀ (S : SplitHistory) (t : ℝ), S.IsBootstrapTime P D χ ν B ν₂ δ t →
      ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j : Fin 3,
        (∀ y ∈ quadrant, ρ ≤ ‖y‖ → ‖y‖ ≤ S.activeRadius B t →
          |(velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).component j y * holderWeight j y| ≤
            K * (δ + ν ^ (-γ))) ∧
        ∀ x ∈ quadrant, ∀ z ∈ quadrant, ρ ≤ ‖x‖ → ρ ≤ ‖z‖ → ‖x‖ ≤ S.activeRadius B t →
          ‖z‖ ≤ S.activeRadius B t → ‖x - z‖ ≤ ρ / 2 →
          |(velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).component j x * holderWeight j x -
            (velocityTermDifference (S.scale t) (S.stream t) ψ
              (S.finiteRankPart P D χ ν t)).component j z * holderWeight j z| ≤
          K * (δ + ν ^ (-γ)) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨V, B₁, ν₁, hV0, hB₁, hν₁, hT⟩ :=
    exists_velocityTermDifference_far hP C hV (B := B) (χ := χ) (ν₂ := ν₂) hγ
  set R₀ := finiteRankRadius B with hR₀def
  set R := R₀ + 2 with hRdef
  have hR1 : 1 ≤ R := by
    have : (20 : ℝ) ≤ R₀ := le_max_right _ _
    linarith
  set Wρ := 2 * (ρ / 2) ^ (-(5 / 2) : ℝ) + 2 * (R + 1) ^ (1 / 6 : ℝ) with hWρ
  set W' := 2 * ρ ^ (-(5 / 2) : ℝ) + 2 * R ^ (1 / 6 : ℝ) with hW'
  have hWρ0 : 0 ≤ Wρ := by positivity
  have hW'0 : 0 ≤ W' := by positivity
  refine ⟨V * W' + (B₁ + 5 * V / ρ) * Wρ, ν₁, by positivity, hν₁,
    fun ν hν δ hδ S t ht ψ hψ j ↦ ?_⟩
  obtain ⟨hval, hinc⟩ := hT ν hν δ hδ S t ht ψ hψ j
  have hν0 : 0 < ν := by linarith
  have hσ : 0 ≤ δ + ν ^ (-γ) :=
    add_nonneg ht.history.toIsSupportedHistory.delta_pos.le (Real.rpow_nonneg hν0.le _)
  set σ := δ + ν ^ (-γ) with hσdef
  set F := fun y ↦ (velocityTermDifference (S.scale t) (S.stream t) ψ
    (S.finiteRankPart P D χ ν t)).component j y with hFdef
  have hzero : ∀ y ∈ quadrant, R₀ < ‖y‖ → F y = 0 := fun y hy hyR ↦
    velocityTermDifference_duhamelSum_component_eq_zero C ht.mem.1 (S.scale t) (S.stream t) ψ j
      hy.2 hyR
  refine ⟨fun y hy hρy hyA ↦ ?_, fun x hx z hz hρx hρz hxA hzA hxz ↦ ?_⟩
  · by_cases hyR₀ : R₀ < ‖y‖
    · change |F y * holderWeight j y| ≤ _
      rw [hzero y hy hyR₀, zero_mul, abs_zero]; positivity
    push Not at hyR₀
    have hyR : ‖y‖ < R := by linarith
    have hψy := holderWeight_le_of_mem_annulus j hρ hR1 hρy hyR.le
    have hψ0 : 0 ≤ holderWeight j y :=
      (holderWeight_pos j (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hy)).le
    rw [abs_mul, abs_of_nonneg hψ0]
    calc _ ≤ V * σ * W' := mul_le_mul (hval y hy hyR) hψy hψ0 (by positivity)
      _ ≤ (V * W' + (B₁ + 5 * V / ρ) * Wρ) * σ := by
          have : 0 ≤ (B₁ + 5 * V / ρ) * Wρ * σ := by positivity
          nlinarith
  · change |F x * holderWeight j x - F z * holderWeight j z| ≤ _
    by_cases hR₀xz : R₀ < ‖x‖ ∧ R₀ < ‖z‖
    · rw [hzero x hx hR₀xz.1, hzero z hz hR₀xz.2, zero_mul, zero_mul, sub_self, abs_zero]
      positivity
    have hxz1 : ‖x - z‖ < 1 / 2 := by linarith
    have hxR : ‖x‖ < R := by
      by_contra hc'; push Not at hc'
      apply hR₀xz
      have := norm_sub_norm_le x z
      constructor <;> linarith
    have hzR : ‖z‖ < R := by
      by_contra hc'; push Not at hc'
      apply hR₀xz
      have := norm_sub_norm_le z x
      rw [norm_sub_rev] at this
      constructor <;> linarith
    have h := abs_mul_holderWeight_sub_le_of_far j (F := F) (B₀ := V * σ) (B₁ := B₁ * σ) hρ hR1
      hρx hxR.le hxz (by linarith) (hinc x hx z hz hxR hzR hxA hzA hxz1) (hval z hz hzR)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have e : (B₁ * σ + 5 * (V * σ) / ρ) * Wρ = (B₁ + 5 * V / ρ) * Wρ * σ := by ring
    rw [e]
    have : 0 ≤ V * W' * σ := by positivity
    nlinarith

end Euler.BoundaryBlowup
