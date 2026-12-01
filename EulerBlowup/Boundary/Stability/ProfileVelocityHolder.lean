/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FarCouplingComparison

/-!
# The two-point comparison of the profile velocities (the field `profileVelocityHolder`)

## Motivation

The Euler solution is transported by the 3D velocity of the truncated profile, the Boussinesq
estimate has the planar velocity of the full profile. How close are the gradients of the two
velocities at pairs of points, in the Hölder sense that the two-point components of the energy
need? (step 4 of the Euler outline, the comparison of Part I, Section 6.4.9; question
`bb-euler`)

## The idea

In the transport terms of the inner estimates of 3D Euler, Chen and Hou, Part I, Section 6.4.9,
compare the 3D velocity `u(Ψ̄)` of the truncated profile `ω̄₀ = χ_ν ω̄` with the velocity
`ū = ∇^⊥ψ̄` of the Boussinesq profile, in the weighted Hölder norms of the energy. This file
proves the field `profileVelocityHolder` of `InnerComparisons`: for pairs `x`, `z` of the quadrant
in the active disc `|x|, |z| ≤ 2 S(t) + 2 L + 1`, the gradients of `u(Ψ̄) - ū` are
`K (δ + ν^{-γ})`-close in the two-point forms of `IsVelocityHolderClose`, for `γ ≤ 1/4`.

The Boussinesq profile is a numerical approximation, not a steady state; the comparison involves
only the two velocity fields, not the residual. Near a point of the open half-plane,

`u(Ψ̄) - ū = [u(Ψ̄) - ∇^⊥ψ(ω̄₀)] - ∇^⊥ψ(ω̄ - ω̄₀)`,

with `ψ(f)` the half-plane stream of `f` (uniqueness of half-plane streams):

* the first bracket by the two-point comparison for sources of the weighted class with a global
  Hölder bound (`exists_rescaledVelocity_sub_planarStreamVelocity_holder_of_mul`): `ω̄₀` is in the
  weighted class (`exists_sourceNorm_truncatedProfile_le`; it vanishes only to first order at the
  origin, so it is not an `X₁` source) and `1/2`-Hölder on the closed half-plane
  (`exists_holder_truncatedProfile_fst`), uniformly in `ν`, and the constant
  `C (C_l 2ν + C_l R)` is `O(δ)` on the active disc;
* the tail `ω̄ - ω̄₀` is an `X₁` source with `‖ω̄ - ω̄₀‖_{X₁} ≲ ν^{-1/4}`
  (`exists_sourceNorm_vorticity_sub_truncatedProfile_le`), and the Hessian of its potential is
  Hölder near the origin and `ψ₁`-weighted Hölder away from it
  (`exists_abs_hessian_sub_le_of_norm_le_two`, `exists_abs_weighted_hessian_sub_le_of_one_le`).

The tail costs `ν^{-1/4}`, whence `γ ≤ 1/4`.

## Main results

* `exists_profileVelocityHolderComparison`: the field `profileVelocityHolder` of
  `InnerComparisons`. For `γ ≤ 1/4` there are `K ≥ 0` and `ν₁ ≥ 1` such that at every
  comparison time, for `ν ≥ ν₁` and `δ ≤ ν₁⁻¹`, the gradients of `u(Ψ̄)` and of `ū` are
  `K (δ + ν^{-γ})`-close in the two-point forms of `IsVelocityHolderClose` for all pairs of the
  quadrant in the active disc (all profiles with `P.Spec`, all `χ` and `ν₂`, all split
  histories).

## Relations

The comparison for the weighted class is
`exists_rescaledVelocity_sub_planarStreamVelocity_holder_of_mul`
(`Velocity/RescaledVelocityHolderComparison.lean`). The Hessian of the potential of the tail is
bounded by `exists_abs_hessian_sub_le_of_norm_le_two` and
`exists_abs_weighted_hessian_sub_le_of_one_le` (`Velocity/RescaledVelocityHolder.lean`). The
class of `ω̄₀` and the tail are `exists_sourceNorm_truncatedProfile_le`,
`exists_holder_truncatedProfile_fst` and `exists_sourceNorm_vorticity_sub_truncatedProfile_le`
(`ProfileBounds.lean`).

`InnerInputs.lean` uses the result for the field `profileVelocityHolder`. `CouplingCross.lean`,
`FarXiProfileComparison.lean` and `ResidualFarTerms.lean` use it for terms that contain the
gradient of the difference of the profile velocities.

## What stays open

Nothing in this module beyond the hypothesis `P.Spec`. The constants `K` and `ν₁` are not
computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.42), (6.60), (6.62),
  Section 6.4.9.
-/

@[expose] public noncomputable section

open PDE (partialDeriv_const partialDeriv_neg)

open PDE (partialDeriv_congr_nhds)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-- **Two planar velocities from the germ of the difference of their streams**, the gradients: if
`ψ - ψ' = g` near `x`, with `ψ`, `ψ'` and `g` `C²` at `x`, then
`∂ₖ(∇^⊥ψ)₀ - ∂ₖ(∇^⊥ψ')₀ = -∂ₖ∂₁g` and `∂ₖ(∇^⊥ψ)₁ - ∂ₖ(∇^⊥ψ')₁ = ∂ₖ∂₀g` at `x`. -/
private theorem partialDeriv_planarStreamVelocity_sub_eq {ψ ψ' g : ℝ^2 → ℝ} {x : ℝ^2}
    (hψ : ContDiffAt ℝ 2 ψ x) (hψ' : ContDiffAt ℝ 2 ψ' x) (hg : ContDiffAt ℝ 2 g x)
    (hev : (fun y ↦ ψ y - ψ' y) =ᶠ[𝓝 x] g) (k : Fin 2) :
    (∂[k] fun y ↦ planarStreamVelocity ψ y 0) x - (∂[k] fun y ↦ planarStreamVelocity ψ' y 0) x =
        -(∂[k] (∂[(1 : Fin 2)] g)) x ∧
      (∂[k] fun y ↦ planarStreamVelocity ψ y 1) x -
          (∂[k] fun y ↦ planarStreamVelocity ψ' y 1) x = (∂[k] (∂[(0 : Fin 2)] g)) x := by
  have hev' : (fun y ↦ ψ y - ψ' y) =ᶠ[𝓝 x] fun y ↦ g y + (fun _ ↦ (0 : ℝ)) y :=
    hev.mono fun y hy ↦ by simp only [hy, add_zero]
  have hd := fun i ↦ partialDeriv_sub_eq_add_of_eventuallyEq hψ hψ' hg contDiffAt_const hev' i
  have hz : ∀ i : Fin 2, (∂[i] (fun _ : ℝ^2 ↦ (0 : ℝ))) = fun _ ↦ 0 := fun i ↦
    funext fun y ↦ partialDeriv_const 0
  simp only [hz, partialDeriv_const, add_zero] at hd
  have a : ∀ φ : ℝ^2 → ℝ, (fun y ↦ planarStreamVelocity φ y 0) = -(∂[(1 : Fin 2)] φ) :=
    fun φ ↦ funext fun y ↦ by simp
  have b : ∀ φ : ℝ^2 → ℝ, (fun y ↦ planarStreamVelocity φ y 1) = ∂[(0 : Fin 2)] φ :=
    fun φ ↦ funext fun y ↦ by simp
  refine ⟨?_, ?_⟩
  · rw [a, a, partialDeriv_neg, partialDeriv_neg,
      show ∀ p q : ℝ, -p - -q = -(p - q) from fun p q ↦ by ring, (hd 1).2 k]
  · rw [b, b, (hd 0).2 k]

/-- `|p (a - (b + s h)) - q (a' - (b' + s h'))| ≤ A + B` from
`|p (a - b) - q (a' - b')| ≤ A`, `|p h - q h'| ≤ B` and `|s| = 1`. -/
private theorem abs_mul_sub_add_mul_le {p q a a' b b' s h h' A B : ℝ} (hs : |s| = 1)
    (h₁ : |p * (a - b) - q * (a' - b')| ≤ A) (h₂ : |p * h - q * h'| ≤ B) :
    |p * (a - (b + s * h)) - q * (a' - (b' + s * h'))| ≤ A + B := by
  rw [show p * (a - (b + s * h)) - q * (a' - (b' + s * h')) =
    (p * (a - b) - q * (a' - b')) - s * (p * h - q * h') by ring]
  refine (abs_sub _ _).trans (add_le_add h₁ ?_)
  rw [abs_mul, hs, one_mul]
  exact h₂

/-- `|(a - (b + s h)) - (a' - (b' + s h'))| ≤ A + B` from `|(a - b) - (a' - b')| ≤ A`,
`|h - h'| ≤ B` and `|s| = 1`. -/
private theorem abs_sub_add_mul_le {a a' b b' s h h' A B : ℝ} (hs : |s| = 1)
    (h₁ : |(a - b) - (a' - b')| ≤ A) (h₂ : |h - h'| ≤ B) :
    |(a - (b + s * h)) - (a' - (b' + s * h'))| ≤ A + B := by
  have hle := abs_mul_sub_add_mul_le (p := 1) (q := 1) (a := a) (a' := a') (b := b) (b' := b')
    (h := h) (h' := h') (A := A) (B := B) hs (by rwa [one_mul, one_mul]) (by rwa [one_mul, one_mul])
  rwa [one_mul, one_mul] at hle

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **The field `profileVelocityHolder` of `InnerComparisons`**, Part I, Section 6.4.9: from
`P.Spec`, for `γ ≤ 1/4`, at every time with `E_{4,m}(t) ≤ E_*` the gradients of the 3D velocity of
the truncated profile and of the Boussinesq profile velocity `ū` are `K (δ + ν^{-γ})`-close in the
two-point forms of `IsVelocityHolderClose` for all pairs of the quadrant in the active disc
`|x|, |z| ≤ R = 2 S(t) + 2L + 1`. The Hölder components of the energy need this form of the
comparison of the profile velocities. Proof: the weighted-class comparison for `ω̄₀` with
`C_l (2ν + R) ≤ 2 (2 + L) δ`, and the Hessian of the potential of the tail `ω̄ - ω̄₀`, of size
`O(ν^{-1/4})` in `X₁`. -/
theorem exists_profileVelocityHolderComparison (hP : P.Spec) {χ : ℝ → ℝ} {ν₂ γ : ℝ}
    (hγ : γ ≤ 1 / 4) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t → ∀ x ∈ quadrant, ∀ z ∈ quadrant,
        ‖x‖ ≤ S.activeRadius B t → ‖z‖ ≤ S.activeRadius B t →
          IsVelocityHolderClose (rescaledVelocity (S.scale t) (S.profileStream t)) P.velocity
            (K * (δ + ν ^ (-γ))) x z := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, 1, le_rfl, le_rfl, fun ν _ δ _ S t ht ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := ht.history.toIsSupportedHistory.admissible
    exact absurd hA.cutoff hχ
  obtain ⟨νv, Cv, hνv, hCv, hcmp⟩ := exists_rescaledVelocity_sub_planarStreamVelocity_holder_of_mul
  obtain ⟨MP, hMP, hPM⟩ := exists_sourceNorm_truncatedProfile_le hP hχ
  obtain ⟨LP, hLP, hPH⟩ := exists_holder_truncatedProfile_fst hP hχ
  obtain ⟨CT, hCT, hT⟩ := exists_sourceNorm_vorticity_sub_truncatedProfile_le hP hχ
  obtain ⟨Cn, hCn, hnear⟩ := exists_abs_hessian_sub_le_of_norm_le_two
  obtain ⟨Cf, hCf, hfar⟩ := exists_abs_weighted_hessian_sub_le_of_one_le
  set L := max B.spaceTime.support 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  set K := Cv * (MP + LP) * (2 * (2 + L)) + (Cn + Cf) * CT with hKdef
  have hK1 : 0 ≤ Cv * (MP + LP) * (2 * (2 + L)) := by positivity
  have hK2 : 0 ≤ (Cn + Cf) * CT := by positivity
  refine ⟨K, max (1024 * (1 + L)) (2 / νv), by positivity,
    le_trans (by linarith) (le_max_left _ _), fun ν hν δ hδ S t ht x hx z hz hxR hzR ↦ ?_⟩
  have hν1 : 1 ≤ ν := le_trans (by linarith) ((le_max_left _ _).trans hν)
  have hν0 : 0 < ν := zero_lt_one.trans_le hν1
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  have hδv : 2 * δ ≤ νv := by
    have h := hδ.trans (inv_anti₀ (by positivity) (le_max_right _ _))
    rw [inv_div, le_div_iff₀ (by positivity)] at h
    linarith
  have hδ512 : 2 * (1 + L) * δ ≤ 1 / 512 := by
    have h := hδ.trans (inv_anti₀ (by positivity) (le_max_left _ _))
    have h1 : (1024 * (1 + L))⁻¹ = 1 / (1024 * (1 + L)) := (one_div _).symm
    rw [h1, le_div_iff₀ (by positivity)] at h
    linarith
  have hIP := hS.isSupportedRescaledStream_profile hP hν1 ht.mem
  set c := S.scale t with hcdef
  set R := S.activeRadius B t with hRdef
  have hc : 0 < c := hIP.scale_pos
  have hcS : c * (1 + S.support t) < δ := (hS.support t ht.mem).trans_le (min_le_left _ _)
  have hνS : ν ≤ S.support t := hS.support_ge.trans (SplitHistory.support_zero_le S t)
  have hc2ν : c * (1 + 2 * ν) < νv := by
    have : c * (1 + 2 * ν) ≤ 2 * (c * (1 + S.support t)) := by
      have := mul_le_mul_of_nonneg_left (show 1 + 2 * ν ≤ 2 * (1 + S.support t) by
        linarith) hc.le
      linarith
    linarith
  have hcν : c * (2 * ν) ≤ 2 * δ := by
    have : c * ν ≤ c * (1 + S.support t) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    linarith
  have hRe : R = 2 * S.support t + 2 * L + 1 := rfl
  have hR1 : 1 ≤ R := by
    have : 0 ≤ S.support t := by linarith
    rw [hRe]; linarith
  have hcR : c * R ≤ 2 * (1 + L) * δ := by
    have h1 : R ≤ 2 * (1 + L) * (1 + S.support t) := by
      rw [hRe]
      have : 0 ≤ L * S.support t := mul_nonneg hL0 (by linarith)
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    have h3 : c * (2 * (1 + L) * (1 + S.support t)) = 2 * (1 + L) * (c * (1 + S.support t)) := by
      ring
    have h4 := mul_le_mul_of_nonneg_left hcS.le (by positivity : (0 : ℝ) ≤ 2 * (1 + L))
    linarith
  -- the truncated profile in the weighted class
  set ωp := (truncatedProfile P χ ν).1 with hωpdef
  set ωp' := PDE.Analysis.evenReflection ωp with hωp'def
  have he : ∀ y : ℝ^2, 0 ≤ y 1 → ωp' y = ωp y := fun y hy ↦
    PDE.Analysis.evenReflection_of_nonneg hy
  obtain ⟨hPX, hPL⟩ := hPM ν hν1
  have hw : EqOn (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ωp x)
      (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ωp' x) quadrant := fun y hy ↦ by
    simp only [he y hy.2.le]
  have hn : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ωp' x) ≤ ENNReal.ofReal MP := by
    rw [← sourceNorm_congr hw]; exact hPX
  have hlin : ∀ y : ℝ^2, 0 < y 1 → |ωp' y| ≤ MP * ‖y‖ := fun y hy ↦ by
    rw [he y hy.le]; exact hPL y hy.le
  have hhol : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |ωp' y - ωp' z| ≤ LP * ‖y - z‖ ^ (1 / 2 : ℝ) :=
    fun y z hy hz ↦ by rw [he y hy, he z hz]; exact hPH ν hν1 y z hy hz
  have hψp : IsHalfPlaneStream ωp' (GreenFunction.quadrantPotential ωp') :=
    isHalfPlaneStream_quadrantPotential_of_mul hMP hIP.continuous.continuousOn hIP.odd hn
  have hmain := hcmp hIP hc2ν hn hlin hhol hψp hR1 (hcR.trans hδ512) x z hx.2 hz.2 hxR hzR
  -- the tail `ω̄ - ω̄₀`
  set f : ℝ^2 → ℝ := fun y ↦ P.vorticity y - ωp y with hfdef
  set Mt := CT * ν ^ (-(1 / 4) : ℝ) with hMtdef
  have hMt : 0 ≤ Mt := mul_nonneg hCT (Real.rpow_nonneg hν0.le _)
  have hfs : IsSource f Mt :=
    { nonneg := hMt
      continuousOn := hP.vorticity_regular.contDiffOn.continuousOn.sub
        (continuousOn_truncatedProfile_fst hP hχ ν)
      odd := fun y hy ↦ by
        simp only [hfdef, hωpdef, hP.symmetric.vorticity_odd y hy,
          isTangentiallyOdd_truncatedProfile_fst (χ := χ) (ν := ν) hP y hy]
        ring
      norm_le := hT ν hν1 }
  have hψf := hfs.isHalfPlaneStream.congr_vorticity (ω' := fun y ↦ P.vorticity y - ωp' y)
    fun y (hy : 0 < y 1) ↦ by simp only [hfdef, he y hy.le]
  -- the velocity differences at a point of the open half-plane
  have hsplit : ∀ y : ℝ^2, 0 < y 1 → ∀ k : Fin 2,
      (∂[k] fun w ↦ P.velocity w 0) y =
          (∂[k] fun w ↦ planarStreamVelocity (GreenFunction.quadrantPotential ωp') w 0) y +
            -1 * (∂[k] (∂[(1 : Fin 2)] (GreenFunction.quadrantPotential f))) y ∧
        (∂[k] fun w ↦ P.velocity w 1) y =
          (∂[k] fun w ↦ planarStreamVelocity (GreenFunction.quadrantPotential ωp') w 1) y +
            1 * (∂[k] (∂[(0 : Fin 2)] (GreenFunction.quadrantPotential f))) y := by
    intro y hy k
    have hH : {w : ℝ^2 | 0 ≤ w 1} ∈ 𝓝 y :=
      FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show y ∈ upperHalfPlane from hy)
    have hgerm : (fun w ↦ P.streamFunction w - GreenFunction.quadrantPotential ωp' w) =ᶠ[𝓝 y]
        GreenFunction.quadrantPotential f :=
      Filter.mem_of_superset hH fun w hw ↦ (hP.stream.sub hψp).eqOn hψf hw
    obtain ⟨h0, h1⟩ := partialDeriv_planarStreamVelocity_sub_eq
      (hP.stream.contDiffOn.contDiffAt hH) (hψp.contDiffOn.contDiffAt hH)
      (hfs.isHalfPlaneStream.contDiffOn.contDiffAt hH) hgerm k
    have hvel : ∀ i : Fin 2, (fun w ↦ P.velocity w i) =ᶠ[𝓝 y]
        fun w ↦ planarStreamVelocity P.streamFunction w i :=
      fun i ↦ Filter.mem_of_superset
        (isOpen_upperHalfPlane.mem_nhds (show y ∈ upperHalfPlane from hy)) fun w hw ↦ by
          change P.velocity w i = planarStreamVelocity P.streamFunction w i
          rw [P.velocity_eqOn hw]
    rw [partialDeriv_congr_nhds k (hvel 0), partialDeriv_congr_nhds k (hvel 1)]
    constructor <;> linarith
  -- the constants
  set d := ‖x - z‖ ^ (1 / 2 : ℝ) with hd
  have hq : 0 ≤ d := by positivity
  have hνγ : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  have hν4 : ν ^ (-(1 / 4) : ℝ) ≤ ν ^ (-γ) := Real.rpow_le_rpow_of_exponent_le hν1 (by linarith)
  set A := Cv * (MP + LP) * (c * (2 * ν) + c * R) with hA
  have hb₁ : A ≤ Cv * (MP + LP) * (2 * (2 + L)) * (δ + ν ^ (-γ)) := by
    have h1 : c * (2 * ν) + c * R ≤ 2 * (2 + L) * (δ + ν ^ (-γ)) := by
      have : 2 * (2 + L) * δ ≤ 2 * (2 + L) * (δ + ν ^ (-γ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    calc A ≤ Cv * (MP + LP) * (2 * (2 + L) * (δ + ν ^ (-γ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hb₂ : (Cn + Cf) * Mt ≤ (Cn + Cf) * CT * (δ + ν ^ (-γ)) := by
    rw [hMtdef, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) hCT)
  have hfin : ∀ C' : ℝ, C' ≤ Cn + Cf → A * d + C' * Mt * d ≤ K * (δ + ν ^ (-γ)) * d := by
    intro C' hC'
    have h1 : C' * Mt ≤ (Cn + Cf) * Mt := mul_le_mul_of_nonneg_right hC' hMt
    have h2 : A + C' * Mt ≤ K * (δ + ν ^ (-γ)) := by rw [hKdef, add_mul]; linarith
    calc A * d + C' * Mt * d = (A + C' * Mt) * d := by ring
      _ ≤ K * (δ + ν ^ (-γ)) * d := mul_le_mul_of_nonneg_right h2 hq
  have hCn : Cn ≤ Cn + Cf := by linarith
  have hCf : Cf ≤ Cn + Cf := by linarith
  refine ⟨fun hx1 hz1 j k ↦ ?_, fun hx2 hz2 j k ↦ ?_⟩
  · -- the weighted form away from the origin
    have hm := (hmain j k).2 hx1 hz1
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [(hsplit x hx.2 j).1, (hsplit z hz.2 j).1]
      exact (abs_mul_sub_add_mul_le (by norm_num) hm (hfar hfs 1 j x z hx.2 hz.2 hx1 hz1)).trans
        (hfin Cf hCf)
    · simp only [Fin.mk_one, Fin.isValue]
      rw [(hsplit x hx.2 j).2, (hsplit z hz.2 j).2]
      exact (abs_mul_sub_add_mul_le (by norm_num) hm (hfar hfs 0 j x z hx.2 hz.2 hx1 hz1)).trans
        (hfin Cf hCf)
  · -- the unweighted form near the origin
    have hm := (hmain j k).1
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [(hsplit x hx.2 j).1, (hsplit z hz.2 j).1]
      exact (abs_sub_add_mul_le (by norm_num) hm (hnear hfs 1 j x z hx.2 hz.2 hx2 hz2)).trans
        (hfin Cn hCn)
    · simp only [Fin.mk_one, Fin.isValue]
      rw [(hsplit x hx.2 j).2, (hsplit z hz.2 j).2]
      exact (abs_sub_add_mul_le (by norm_num) hm (hnear hfs 0 j x z hx.2 hz.2 hx2 hz2)).trans
        (hfin Cn hCn)

end Euler.BoundaryBlowup
