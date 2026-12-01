/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.InnerComparisons
public import EulerBlowup.Boundary.Stability.FiniteRankSpan
public import EulerBlowup.Boundary.Velocity.RescaledVelocityHolderComparison
public import EulerBlowup.Boundary.LocalTheory.WallLawVelocity
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The two-point velocity comparison for the perturbation (the field `perturbationVelocityHolder`)

## Motivation

The Hölder components of the energy move with the Euler velocity of the perturbation, while the
Boussinesq estimate has the planar velocity. How close are the gradients of the two velocities
at pairs of points, in the Hölder sense that these components need? (step 4 of the Euler
outline, the comparison of Part I, Section 6.4.9; question `bb-euler`)

## The idea

Chen and Hou, Part I, Section 6.4.9, compare the 3D velocity `u(ω)` of the perturbation with the
planar velocity `∇^⊥ψ` of its half-plane streams in the two-point forms of (6.62). The perturbation
vorticity is `ω = ω₁ + ω̂₂`: the energy component `ω₁` is an `X₁` source, and the finite-rank part
`ω̂₂` is in the weighted class `‖|x|²/⟨x⟩² ω̂₂‖_{X₁} ≲ 1`, `|ω̂₂(y)| ≲ |y|`, and is `1/2`-Hölder,
uniformly in time (`finiteRankVorticityBound_of_certificates`,
`SplitHistory.exists_finiteRankPart_omega_le`). With
`ψ₁ = quadrantPotential ω₁` and `ψ₂ = ψ - ψ₁`, the velocity gradients split as
`∇(u(φ) - ∇^⊥ψ) = ∇(u(φ₁) - ∇^⊥ψ₁) + ∇(u(φ - φ₁) - ∇^⊥ψ₂)`: the first by the field
`remainderVelocityHolder` (`exists_remainderVelocityHolderComparison`), the second by the
comparison for the weighted class (`exists_rescaledVelocity_sub_planarStreamVelocity_holder_of_mul`)
on the active disc, with `C_l (1 + S') < 2 (1 + L) δ`. Both are `O(δ)`.

## Main results

* `exists_perturbationVelocityHolderComparison`: the field `perturbationVelocityHolder` of
  `InnerComparisons`. There are `K ≥ 0` and `ν₁ ≥ 1` such that for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, every
  split history and time with the bootstrap premise, every half-plane stream `ψ` of `ω` and
  all pairs of the quadrant in the active disc, the 3D velocity of the perturbation and `∇^⊥ψ`
  are `K (δ + ν^{-γ})`-close in both two-point forms of `IsVelocityHolderClose` (all profiles
  with `P.Spec`, all data and budgets with the bundle, all budgets `b` with
  `ModeVorticityCertificates D b`, all `χ`, `ν₂`, `γ`).
* `velocityGradient_sub_add`: the differences of the velocity gradients are additive in the
  streams (all `C²` streams, at points with `C_l x₁ < 1`).

## Relations

The remainder part is `exists_remainderVelocityHolderComparison` (`InnerComparisons.lean`), the
finite-rank part is `exists_rescaledVelocity_sub_planarStreamVelocity_holder_of_mul`
(`Velocity/RescaledVelocityHolderComparison.lean`). The class of `ω̂₂` comes from
`finiteRankVorticityBound_of_certificates` (`FiniteRankVorticity.lean`) and
`SplitHistory.exists_finiteRankPart_omega_le` (`FiniteRankSpan.lean`).

`InnerInputs.lean` uses the result for the field `perturbationVelocityHolder`, and
`FiniteRankVelocityFar.lean` uses it for the velocity terms on `Ŵ₂` away from the origin.
`FiniteRankVelocityNear.lean` uses `velocityGradient_sub_add`.

## What stays open

`ModeVorticityCertificates D b` (the field `modeVorticity` of `CylinderCertificates`), `P.Spec`
and the bundle are hypotheses. The constants `K` and `ν₁` are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.42), (6.62), (6.92),
  Section 6.4.9.
-/

@[expose] public noncomputable section

open PDE (partialDeriv_add)

open PDE (contDiffAt_partialDeriv partialDeriv_congr_nhds)

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **The velocity-gradient differences are additive in the streams**: if `φ = φ₁ + φ₂` with `C²`
streams and `ψ = ψ₁ + ψ₂` with `ψ₁`, `ψ₂` `C²` at `x`, then at `x` (with `C_l x₁ < 1`)
`∂ⱼ(u(φ) - ∇^⊥ψ)ₖ = ∂ⱼ(u(φ₁) - ∇^⊥ψ₁)ₖ + ∂ⱼ(u(φ₂) - ∇^⊥ψ₂)ₖ`. -/
theorem velocityGradient_sub_add {c : ℝ} {φ₁ φ₂ ψ ψ₁ ψ₂ : ℝ^2 → ℝ}
    (hφ₁ : ContDiff ℝ 2 φ₁) (hφ₂ : ContDiff ℝ 2 φ₂) {x : ℝ^2} (hx : c * x 1 < 1)
    (hψ₁ : ContDiffAt ℝ 2 ψ₁ x) (hψ₂ : ContDiffAt ℝ 2 ψ₂ x) (hψ : ψ = fun y ↦ ψ₁ y + ψ₂ y)
    (j k : Fin 2) :
    (∂[j] fun y ↦ rescaledVelocity c (fun y ↦ φ₁ y + φ₂ y) y k) x -
        (∂[j] fun y ↦ planarStreamVelocity ψ y k) x =
      ((∂[j] fun y ↦ rescaledVelocity c φ₁ y k) x -
          (∂[j] fun y ↦ planarStreamVelocity ψ₁ y k) x) +
        ((∂[j] fun y ↦ rescaledVelocity c φ₂ y k) x -
          (∂[j] fun y ↦ planarStreamVelocity ψ₂ y k) x) := by
  -- the 3D part
  have hu : (fun y ↦ rescaledVelocity c (fun y ↦ φ₁ y + φ₂ y) y k) =
      fun y ↦ rescaledVelocity c φ₁ y k + rescaledVelocity c φ₂ y k := by
    have hsub := rescaledVelocity_sub c (φ := fun y ↦ φ₁ y + φ₂ y) (ψ := φ₂)
      ((hφ₁.add hφ₂).differentiable (by norm_num)) (hφ₂.differentiable (by norm_num))
    funext y
    have h := congrArg (fun v : ℝ^2 ↦ v k) (hsub y)
    have e : ((fun y ↦ φ₁ y + φ₂ y) - φ₂) = φ₁ := by funext y; simp
    rw [e] at h
    simp only [PiLp.sub_apply] at h
    linarith
  rw [hu, partialDeriv_add (differentiableAt_rescaledVelocity_apply hφ₁ (sub_pos.2 hx).ne' k)
    (differentiableAt_rescaledVelocity_apply hφ₂ (sub_pos.2 hx).ne' k)]
  -- the planar part
  have hd₁ := hψ₁.differentiableAt (by norm_num)
  have hd₂ := hψ₂.differentiableAt (by norm_num)
  have hv : ∀ i : Fin 2, (∂[i] ψ) =ᶠ[𝓝 x] fun y ↦ (∂[i] ψ₁) y + (∂[i] ψ₂) y := by
    intro i
    filter_upwards [hψ₁.eventually (by simp), hψ₂.eventually (by simp)] with y h1 h2
    rw [hψ]
    exact partialDeriv_add (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
  have hd1 : ∀ i : Fin 2, DifferentiableAt ℝ (∂[i] ψ₁) x := fun i ↦
    (contDiffAt_partialDeriv 1 hψ₁ i).differentiableAt (by norm_num)
  have hd2 : ∀ i : Fin 2, DifferentiableAt ℝ (∂[i] ψ₂) x := fun i ↦
    (contDiffAt_partialDeriv 1 hψ₂ i).differentiableAt (by norm_num)
  fin_cases k
  · simp only [Fin.zero_eta, planarStreamVelocity_apply_zero]
    have e : (fun y ↦ -(∂[(1 : Fin 2)] ψ) y) =ᶠ[𝓝 x]
        fun y ↦ -(∂[(1 : Fin 2)] ψ₁) y + -(∂[(1 : Fin 2)] ψ₂) y :=
      (hv 1).mono fun y hy ↦ by simp only [hy]; ring
    rw [partialDeriv_congr_nhds j e, partialDeriv_add (hd1 1).fun_neg (hd2 1).fun_neg]
    ring
  · simp only [Fin.mk_one, planarStreamVelocity_apply_one]
    rw [partialDeriv_congr_nhds j (hv 0), partialDeriv_add (hd1 0) (hd2 0)]
    ring

/-- **The field `perturbationVelocityHolder` of `InnerComparisons`**, Part I, Section 6.4.9: from
`P.Spec`, the bundle and the vorticity budgets of the modes, under the bootstrap premise on
`[0, t]`, for every half-plane stream `ψ` of the perturbation vorticity `ω` and all pairs `x`,
`z` of the quadrant in the active disc `|x|, |z| ≤ 2 S(t) + 2 L + 1`, the 3D velocity of the
perturbation and `∇^⊥ψ` are `K (δ + ν^{-γ})`-close in both two-point forms of
`IsVelocityHolderClose`. The Hölder components of the energy need this form of the velocity
comparison. Proof: with `ψ₁ = quadrantPotential ω₁`, the gradients split
(`velocityGradient_sub_add`); the remainder part is `remainderVelocityHolder` and the
finite-rank part is `exists_rescaledVelocity_sub_planarStreamVelocity_holder_of_mul` with the
uniform bounds of `ω̂₂`; the bound is `O(δ)`. -/
theorem exists_perturbationVelocityHolderComparison (hP : P.Spec) (C : Certificates P D B)
    {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b) {χ : ℝ → ℝ} {ν₂ γ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t →
      ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
        ∀ x ∈ quadrant, ∀ z ∈ quadrant,
          ‖x‖ ≤ S.activeRadius B t → ‖z‖ ≤ S.activeRadius B t →
            IsVelocityHolderClose (rescaledVelocity (S.scale t) (S.stream t))
              (planarStreamVelocity ψ) (K * (δ + ν ^ (-γ))) x z := by
  obtain ⟨K₁, ν₁', hK₁, hν₁', hRem⟩ :=
    exists_remainderVelocityHolderComparison hP C (B := B) (χ := χ) (ν₂ := ν₂) (γ := γ)
  obtain ⟨νh, Ch, hνh, hCh, hH⟩ := exists_rescaledVelocity_sub_planarStreamVelocity_holder_of_mul
  obtain ⟨_, L₂, -, hL₂, hU⟩ := SplitHistory.exists_finiteRankPart_omega_le C
  set L := max B.spaceTime.support 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  set νm := min νh (1 / 512) with hνm
  have hνm0 : 0 < νm := lt_min hνh (by norm_num)
  obtain ⟨CV, ν₁, hν₁, hFV⟩ := finiteRankVorticityBound_of_certificates hP C hV (χ := χ)
    (ν₂ := ν₂) (ν₁ := max ν₁' (2 * (1 + L) / νm)) (hν₁'.trans (le_max_left _ _))
  have hν₁1 : 1 ≤ ν₁ := hν₁'.trans ((le_max_left _ _).trans hν₁)
  set MV := max CV 0 with hMV
  have hMV0 : 0 ≤ MV := le_max_right _ _
  set K₂ := Ch * (MV + L₂ * MV) * (2 * (2 * (1 + L))) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨K₁ + K₂, ν₁, by positivity, hν₁1, fun ν hν δ hδ S t ht ψ hψ x hx z hz hxR hzR ↦ ?_⟩
  have hν1 : 1 ≤ ν := hν₁1.trans hν
  have hν0 : 0 < ν := by linarith
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  have hδm : 2 * (1 + L) * δ ≤ νm := by
    have h := hδ.trans (inv_anti₀ (by positivity) ((le_max_right _ _).trans hν₁))
    rw [inv_div, le_div_iff₀ (by positivity)] at h
    linarith
  have hν' : ν₁' ≤ ν := ((le_max_left _ _).trans hν₁).trans hν
  have hδ' : δ ≤ ν₁'⁻¹ :=
    hδ.trans (inv_anti₀ (by linarith) ((le_max_left _ _).trans hν₁))
  obtain ⟨hEt, hV₁, hV₂⟩ := ht.finiteRankPart_omega_le C hFV hν hδ
  have hct : S.IsComparisonTime P D χ ν ν₂ δ t := ⟨ht.history, ht.mem, hEt⟩
  -- the two streams
  obtain ⟨-, -, hIS₁, hcS', hsn, -, -⟩ := hS.remainder_omega_mem_weighted hP C hν0 ht.mem hEt
  obtain ⟨hIS₂, h₂⟩ := hS.isSupportedRescaledStream_finiteRankPart hP C hν0 ht.mem hEt
  set c := S.scale t with hcdef
  have hc : 0 < c := hIS₁.scale_pos
  set e := PDE.Analysis.evenReflection with hedef
  have he : ∀ f : ℝ^2 → ℝ, ∀ y : ℝ^2, 0 ≤ y 1 → e f y = f y := fun f y hy ↦
    PDE.Analysis.evenReflection_of_nonneg hy
  set ω₁ := (S.remainder t).omega with hω₁def
  set ψ₁ := GreenFunction.quadrantPotential (e ω₁) with hψ₁def
  have hM₀0 : (0 : ℝ) ≤ energyThreshold * (1 + (EnergyComponent.grow 0).scale⁻¹ +
      (EnergyComponent.holder 0).scale⁻¹) + 5 / 3 * energyThreshold := by
    have := inv_pos.2 (EnergyComponent.grow 0).scale_pos
    have := inv_pos.2 (EnergyComponent.holder 0).scale_pos
    have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
    positivity
  have hψ₁e : IsHalfPlaneStream (e ω₁) ψ₁ := (hIS₁.isSource hM₀0 hsn).isHalfPlaneStream
  have hψ₁ : IsHalfPlaneStream ω₁ ψ₁ :=
    hψ₁e.congr_vorticity fun y (hy : 0 < y 1) ↦ (he ω₁ y hy.le).symm
  set f := fun y ↦ e (S.perturbation P χ ν t).omega y - e ω₁ y with hfdef
  have hψ₂ : IsHalfPlaneStream f (ψ - ψ₁) := by
    refine (hψ.sub hψ₁).congr_vorticity fun y (hy : 0 < y 1) ↦ ?_
    simp only [hfdef, Pi.sub_apply, he _ y hy.le]
  -- the remainder part
  have hR := hRem ν hν' δ hδ' S t hct ψ₁ hψ₁ x hx z hz hxR hzR
  -- the finite-rank part
  have hlinMV : ∀ y : ℝ^2, 0 < y 1 → |(S.finiteRankPart P D χ ν t).omega y| ≤ MV * ‖y‖ :=
    fun y hy ↦ (hV₂ y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨-, hU2⟩ := hU χ ν ν₂ δ S hS t ht.mem MV hlinMV
  have hfX : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤ ENNReal.ofReal MV := by
    rw [← sourceNorm_congr (f := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) *
      (S.finiteRankPart P D χ ν t).omega x) fun y hy ↦ by simp only [hfdef, h₂ y hy.2.le]]
    exact hV₁.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hfL : ∀ y : ℝ^2, 0 < y 1 → |f y| ≤ MV * ‖y‖ := fun y hy ↦ by
    simp only [hfdef]; rw [h₂ y hy.le]; exact hlinMV y hy
  have hfH : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |f y - f z| ≤ L₂ * MV * ‖y - z‖ ^ (1 / 2 : ℝ) := fun y z hy hz ↦ by
    simp only [hfdef]; rw [h₂ y hy, h₂ z hz]; exact hU2 y z hy hz
  set S' := 2 * S.support t + 2 * L + 1 with hS'def
  have hS'1 : 1 ≤ S' := hIS₂.one_le
  have hcS1 : c * (1 + S') < νh := (hcS'.trans_le hδm).trans_le (min_le_left _ _)
  have hcS'R : c * S' ≤ 1 / 512 := by
    have : c * S' ≤ c * (1 + S') := mul_le_mul_of_nonneg_left (by linarith) hc.le
    have := hcS'.trans_le (hδm.trans (min_le_right _ _))
    linarith
  have hxS' : ‖x‖ ≤ S' := hxR
  have hzS' : ‖z‖ ≤ S' := hzR
  have hF := hH hIS₂ hcS1 hfX hfL hfH hψ₂ hS'1 hcS'R x z hx.2 hz.2 hxS' hzS'
  -- the size of the finite-rank part
  have hsmall : Ch * (MV + L₂ * MV) * (c * S' + c * S') ≤ K₂ * (δ + ν ^ (-γ)) := by
    have hcS'' : c * S' + c * S' ≤ 2 * (2 * (1 + L)) * δ := by
      have : c * S' ≤ c * (1 + S') := mul_le_mul_of_nonneg_left (by linarith) hc.le
      linarith
    have hνγ : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
    calc Ch * (MV + L₂ * MV) * (c * S' + c * S')
        ≤ Ch * (MV + L₂ * MV) * (2 * (2 * (1 + L)) * δ) :=
          mul_le_mul_of_nonneg_left hcS'' (by positivity)
      _ = K₂ * δ := by rw [hK₂]; ring
      _ ≤ K₂ * (δ + ν ^ (-γ)) := mul_le_mul_of_nonneg_left (by linarith) hK₂0
  -- the split of the velocity gradients
  have hR4 : ∀ y : ℝ^2, ‖y‖ ≤ S' → c * y 1 < 1 := by
    intro y hy
    have h1 : y 1 ≤ S' := (le_abs_self _).trans ((abs_apply_le_norm y 1).trans hy)
    have := mul_le_mul_of_nonneg_left h1 hc.le
    linarith
  have hHn : ∀ y ∈ quadrant, {w : ℝ^2 | 0 ≤ w 1} ∈ 𝓝 y := fun y hy ↦
    FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show y ∈ upperHalfPlane from hy.2)
  have hsplit : ∀ y ∈ quadrant, ‖y‖ ≤ S' → ∀ j k : Fin 2,
      (∂[j] fun w ↦ rescaledVelocity c (S.stream t) w k) y -
          (∂[j] fun w ↦ planarStreamVelocity ψ w k) y =
        ((∂[j] fun w ↦ rescaledVelocity c (S.remainderStream t) w k) y -
            (∂[j] fun w ↦ planarStreamVelocity ψ₁ w k) y) +
          ((∂[j] fun w ↦ rescaledVelocity c
              (fun w ↦ S.stream t w - S.remainderStream t w) w k) y -
            (∂[j] fun w ↦ planarStreamVelocity (ψ - ψ₁) w k) y) := by
    intro y hy hyS j k
    have hφ : S.stream t = fun w ↦ S.remainderStream t w + (S.stream t w - S.remainderStream t w) :=
      by funext w; ring
    have h := velocityGradient_sub_add (c := c) hIS₁.stream.contDiff hIS₂.stream.contDiff
      (hR4 y hyS) (hψ₁.contDiffOn.contDiffAt (hHn y hy)) (hψ₂.contDiffOn.contDiffAt (hHn y hy))
      (show ψ = fun w ↦ ψ₁ w + (ψ - ψ₁) w by funext w; simp) j k
    rw [← hφ] at h
    exact h
  -- the two forms
  have hq : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
  refine ⟨fun hx1 hz1 j k ↦ ?_, fun hx2 hz2 j k ↦ ?_⟩
  · rw [hsplit x hx hxS' j k, hsplit z hz hzS' j k]
    have h1 := hR.far hx1 hz1 j k
    have h2 := (hF j k).2 hx1 hz1
    calc _ = |(holderWeight 0 x * ((∂[j] fun w ↦ rescaledVelocity c (S.remainderStream t) w k) x -
              (∂[j] fun w ↦ planarStreamVelocity ψ₁ w k) x) -
            holderWeight 0 z * ((∂[j] fun w ↦ rescaledVelocity c (S.remainderStream t) w k) z -
              (∂[j] fun w ↦ planarStreamVelocity ψ₁ w k) z)) +
          (holderWeight 0 x * ((∂[j] fun w ↦ rescaledVelocity c
                (fun w ↦ S.stream t w - S.remainderStream t w) w k) x -
              (∂[j] fun w ↦ planarStreamVelocity (ψ - ψ₁) w k) x) -
            holderWeight 0 z * ((∂[j] fun w ↦ rescaledVelocity c
                (fun w ↦ S.stream t w - S.remainderStream t w) w k) z -
              (∂[j] fun w ↦ planarStreamVelocity (ψ - ψ₁) w k) z))| := by ring_nf
      _ ≤ K₁ * (δ + ν ^ (-γ)) * ‖x - z‖ ^ (1 / 2 : ℝ) +
          Ch * (MV + L₂ * MV) * (c * S' + c * S') * ‖x - z‖ ^ (1 / 2 : ℝ) :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ (K₁ + K₂) * (δ + ν ^ (-γ)) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
          have h3 := mul_le_mul_of_nonneg_right hsmall hq
          have e : (K₁ + K₂) * (δ + ν ^ (-γ)) * ‖x - z‖ ^ (1 / 2 : ℝ) =
              K₁ * (δ + ν ^ (-γ)) * ‖x - z‖ ^ (1 / 2 : ℝ) +
                K₂ * (δ + ν ^ (-γ)) * ‖x - z‖ ^ (1 / 2 : ℝ) := by ring
          rw [e]
          linarith only [h3]
  · rw [hsplit x hx hxS' j k, hsplit z hz hzS' j k]
    have h1 := hR.near hx2 hz2 j k
    have h2 := (hF j k).1
    calc _ = |(((∂[j] fun w ↦ rescaledVelocity c (S.remainderStream t) w k) x -
              (∂[j] fun w ↦ planarStreamVelocity ψ₁ w k) x) -
            ((∂[j] fun w ↦ rescaledVelocity c (S.remainderStream t) w k) z -
              (∂[j] fun w ↦ planarStreamVelocity ψ₁ w k) z)) +
          (((∂[j] fun w ↦ rescaledVelocity c
                (fun w ↦ S.stream t w - S.remainderStream t w) w k) x -
              (∂[j] fun w ↦ planarStreamVelocity (ψ - ψ₁) w k) x) -
            ((∂[j] fun w ↦ rescaledVelocity c
                (fun w ↦ S.stream t w - S.remainderStream t w) w k) z -
              (∂[j] fun w ↦ planarStreamVelocity (ψ - ψ₁) w k) z))| := by ring_nf
      _ ≤ K₁ * (δ + ν ^ (-γ)) * ‖x - z‖ ^ (1 / 2 : ℝ) +
          Ch * (MV + L₂ * MV) * (c * S' + c * S') * ‖x - z‖ ^ (1 / 2 : ℝ) :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ (K₁ + K₂) * (δ + ν ^ (-γ)) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
          have h3 := mul_le_mul_of_nonneg_right hsmall hq
          have e : (K₁ + K₂) * (δ + ν ^ (-γ)) * ‖x - z‖ ^ (1 / 2 : ℝ) =
              K₁ * (δ + ν ^ (-γ)) * ‖x - z‖ ^ (1 / 2 : ℝ) +
                K₂ * (δ + ν ^ (-γ)) * ‖x - z‖ ^ (1 / 2 : ℝ) := by ring
          rw [e]
          linarith only [h3]

end Euler.BoundaryBlowup
