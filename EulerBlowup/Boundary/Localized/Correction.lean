/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Localized.CorrectionBounds
public import EulerBlowup.Boundary.Localized.SourceNorm
public import EulerBlowup.Boundary.Localized.Hessian
public import EulerBlowup.Boundary.Localized.Expansion

/-!
# The corrected localization error is small in `X₁` (Part I, Proposition 6.9)

## Motivation

The localized stream function of the cylinder solves the Poisson equation of the half-plane up
to an error `Z`. Is this error, after its correction at the origin, small in the norm `X₁` of the
energy, with the factor `C_l S`? The factor is what makes the cylinder a perturbation of the
half-plane (step 2 of the Euler outline, the elliptic estimates; question `bb-euler`).

## The idea

Chen and Hou, Part I, Proposition 6.9: with `β = 1/16`, the localization error of (6.19) with
the cutoff `χ₄`, corrected by a rank-one term at the origin,

```text
Z = Z₁,₄ + Z₂,₄ - ∂_xy Z₂,₄(0) (-Δκ),   κ = -(x y³/6) χ,
```

satisfies `‖Z‖_{X₁} ≲ C_l S M` and `‖∇Z‖_∞ ≲ C_l M` ((6.34)), where `X₁` is the norm (6.33)
`max(‖Z φ₁‖_∞, ‖Z φ_{g,1}‖_∞, [Z ψ₁]_{C^{1/2}_{g₁}})` and
`M = ‖Ω† (|x|⁻¹ + |x|^β)‖_∞ + ‖χ₃ ∇²(-Δ)⁻¹Ω†‖_∞` ((6.35)). Here the second part of `M` enters
only through the Hessian of `G[Ω†]` on the disc `|x| ≤ R₃` (where `χ₃ = 1`), which is a weaker
requirement than the paper's weighted norm.

The proof assembles Propositions 6.6-6.8 (`exists_norm_fderiv_weightedStream_le`,
`exists_hessian_localizedStream_sub_le`, `exists_weightedStream_sub_mixed_le`) into the
hypotheses of the pointwise estimates `exists_correctedSource_pointwise`, and converts these into
the `X₁` bounds by `weightedNorms_le_of_pointwise`.

## Main results

* `exists_correctedSource_le`: Part I, Proposition 6.9. There are `ν < 1/32` and `C` such that
  for **all** scales, vorticities and streams with `IsSupportedRescaledStream c S ω φ` and
  `C_l (1 + S) < ν`, if `|Ω†(y)| (|y|⁻¹ + |y|^{1/16}) ≤ M` on the open upper half-plane and the
  second derivatives of `G[Ω†]` are at most `M` on the open upper half-disc of radius `R₃`, then
  the three parts of `‖Z‖_{X₁}` are at most `C C_l S M` and `‖∇Z‖ ≤ C C_l M` on the closed upper
  half-plane.

## Relations

The inputs are Proposition 6.6 (`exists_norm_fderiv_weightedStream_le`, `Gradient.lean`),
Proposition 6.7 (`exists_hessian_localizedStream_sub_le`, `Hessian.lean`), Proposition 6.8
(`exists_weightedStream_sub_mixed_le`, `Expansion.lean`), the pointwise estimates
`exists_correctedSource_pointwise` (`CorrectionBounds.lean`) and the conversion
`weightedNorms_le_of_pointwise` (`SourceNorm.lean`). The corrected source `correctedSource` is
defined in `CorrectionProfile.lean`.

`Velocity/MainTermsNorm.lean` uses the proposition for (6.42): the main source `Ω = Ω† χ₄ - Z`
is close to the vorticity in `X₁`.

## What stays open

Nothing in this module. The threshold `ν` and the constant `C` are not computed. The two bounds
by `M` are hypotheses; `Velocity/MainTermsNorm.lean` derives them from the weighted Hölder form
(6.36) of `M`, which vorticities in `X₁` satisfy.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Proposition 6.9, (6.33)-(6.35).
-/

@[expose] public noncomputable section

open PDE (laplacian)
open Set Filter Metric GreenFunction SobolevSpace Boussinesq.BoundaryBlowup
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-- **Part I, Proposition 6.9.** There are `ν < 1/32` and `C` such that, whenever
`C_l (1 + S) < ν`, `|Ω†(y)| (|y|⁻¹ + |y|^{1/16}) ≤ M` on the open upper half-plane and the second
derivatives of `G[Ω†] = (-Δ)⁻¹Ω†` are at most `M` on the open upper half-disc of radius `R₃`,
the corrected source `Z = Z₁,₄ + Z₂,₄ - ∂_xy Z₂,₄(0)(-Δκ)` satisfies
`‖Z φ₁‖_∞, ‖Z φ_{g,1}‖_∞, [Z ψ₁]_{C^{1/2}_{g₁}} ≤ C C_l S M` ((6.34); the sup norms and the
seminorm are taken over the open quadrant, as in `weightedNorm` and `weightedHolder`) and
`‖∇Z‖ ≤ C C_l M` on the closed upper half-plane.

It matters because `Z` is the difference between the source of the half-plane problem and the
localized vorticity; its smallness in `X₁` is the source of the factor `C_l S` in (6.42). Proof:
Propositions 6.6, 6.7 and 6.8 give the bounds of the gradient, of the Hessian and of the
expansion at the origin of `φ†` that the pointwise estimates of `Z` need, and pointwise bounds
of `Z` and of `∇Z` give the three parts of the norm. -/
theorem exists_correctedSource_le :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        (∀ y : ℝ^2, 0 < y 1 →
          |weightedVorticity c ω y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ)) ≤ M) →
        (∀ y : ℝ^2, 0 < y 1 → ‖y‖ ≤ cutoffRadius c 3 → ∀ i j : Fin 2,
          |(∂[i] (∂[j] (halfSpaceGreenPotential (weightedVorticity c ω)))) y| ≤ M) →
        weightedNorm (correctedSource c φ) (decayWeight 0) ≤ ENNReal.ofReal (C * c * S * M) ∧
        weightedNorm (correctedSource c φ) (growWeight 0) ≤ ENNReal.ofReal (C * c * S * M) ∧
        weightedHolder 0 (correctedSource c φ) ≤ ENNReal.ofReal (C * c * S * M) ∧
        ∀ x : ℝ^2, 0 ≤ x 1 → ‖fderiv ℝ (correctedSource c φ) x‖ ≤ C * c * M := by
  have hα : (0 : ℝ) < 1 := one_pos
  have hβ : (0 : ℝ) < 1 / 16 := by norm_num
  have hβ1 : (1 / 16 : ℝ) < 1 := by norm_num
  obtain ⟨ν₁, C₁, hν₁, hν₁32, hC₁, h66⟩ := exists_norm_fderiv_weightedStream_le hα hβ hβ1
  obtain ⟨ν₂, C₂, hν₂, -, hC₂, h67⟩ := exists_hessian_localizedStream_sub_le hα hβ hβ1
  obtain ⟨ν₃, C₃, hν₃, -, hC₃, h68⟩ :=
    exists_weightedStream_sub_mixed_le hα (by norm_num : (1 : ℝ) < 2) hβ
  obtain ⟨ν₄, K, hν₄, hK, h69⟩ := exists_correctedSource_pointwise
  set A := C₁ + C₂ + C₃ + 1 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨min (min ν₁ ν₂) (min ν₃ ν₄), 27 * K * (A + 1),
    lt_min (lt_min hν₁ hν₂) (lt_min hν₃ hν₄),
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hν₁32, by positivity, ?_⟩
  intro c S M ω φ hS hν hM hH
  have hν1 : c * (1 + S) < ν₁ := hν.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hν2 : c * (1 + S) < ν₂ := hν.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hν3 : c * (1 + S) < ν₃ := hν.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hν4 : c * (1 + S) < ν₄ := hν.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hc := hS.scale_pos
  have hS1 := hS.one_le
  have hM0 : 0 ≤ M := IncompressibleFlow.nonneg_of_weighted_le hM
  have hc1 : c ≤ 1 := by
    have : c * (1 + S) < 1 / 32 := hν1.trans hν₁32
    nlinarith
  set B := A * M with hB
  have hB0 : 0 ≤ B := by positivity
  have hC₁A : C₁ ≤ A := by linarith
  have hC₂A : C₂ + 1 ≤ A := by linarith
  have hC₃A : C₃ ≤ A := by linarith
  -- Proposition 6.6: the gradient of `φ†` near the origin, and its improved bound for `|x| ≥ 8S`
  obtain ⟨hgrad66, himp66⟩ := h66 hS hν1 hM
  have hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - 1 / 16 : ℝ)) := by
    intro x hx hxR
    refine (hgrad66 x hx hxR).trans ?_
    have : 0 ≤ min ‖x‖ (‖x‖ ^ (1 - 1 / 16 : ℝ)) := le_min (norm_nonneg _) (by positivity)
    rw [hB]
    gcongr
  have himp : ∀ x : ℝ^2, 0 ≤ x 1 → 8 * S ≤ ‖x‖ → ‖x‖ ≤ cutoffRadius c 1 / 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * (S ^ (3 - 1 / 16 : ℝ) / ‖x‖ ^ 2 +
        ‖x‖ ^ (1 - 1 / 16 : ℝ) * (c * S) ^ (2 - 1 / 16 : ℝ)) := by
    intro x hx hxS hxR
    refine (himp66 x hx hxS hxR).trans ?_
    have : 0 ≤ S ^ (3 - 1 / 16 : ℝ) / ‖x‖ ^ 2 +
        ‖x‖ ^ (1 - 1 / 16 : ℝ) * (c * S) ^ (2 - 1 / 16 : ℝ) := by positivity
    rw [hB]
    gcongr
  -- Proposition 6.7: on the disc `|x| ≤ R₃` the Hessian of `φ†` is the Hessian of `G[Ω†]` up to
  -- `C C_l^β M`, and the Hessian of `G[Ω†]` is bounded by hypothesis
  obtain ⟨h67hess, -, -⟩ := h67 hS hν2 hM
  have hhess : ∀ x : ℝ^2, 0 < x 1 → ‖x‖ ≤ cutoffRadius c 3 → ∀ i j : Fin 2,
      |(∂[i] (∂[j] (weightedStream c φ))) x| ≤ B := by
    intro x hx hxR i j
    have hR32 : cutoffRadius c 3 ≤ cutoffRadius c 2 / 2 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, cutoffRadius_succ]
      linarith [cutoffRadius_pos hc 2]
    have hlt : ‖x‖ < cutoffRadius c 2 := by linarith [cutoffRadius_pos hc 2]
    have hloc : (fun y ↦ weightedStream c φ y * localCutoff c 2 y) =ᶠ[𝓝 x]
        weightedStream c φ := by
      filter_upwards [isOpen_ball.mem_nhds (by simpa using hlt :
        x ∈ ball (0 : ℝ^2) (cutoffRadius c 2))] with y hy
      rw [localCutoff_eq_one hc (le_of_lt (mem_ball_zero_iff.mp hy)), mul_one]
    have hd := (h67hess x hx (hxR.trans hR32)).2 i j
    rw [secondPartialDeriv_congr hloc i j] at hd
    have hG := hH x hx hxR i j
    have hcβ : c ^ (1 / 16 : ℝ) ≤ 1 := Real.rpow_le_one hc.le hc1 (by norm_num)
    have h2 : C₂ * c ^ (1 / 16 : ℝ) * M ≤ C₂ * M := by
      have := mul_le_mul_of_nonneg_left hcβ hC₂
      nlinarith
    calc |(∂[i] (∂[j] (weightedStream c φ))) x|
        ≤ |(∂[i] (∂[j] (weightedStream c φ))) x -
            (∂[i] (∂[j] (halfSpaceGreenPotential (weightedVorticity c ω)))) x| +
          |(∂[i] (∂[j] (halfSpaceGreenPotential (weightedVorticity c ω)))) x| := by
          have := abs_sub_abs_le_abs_sub ((∂[i] (∂[j] (weightedStream c φ))) x)
            ((∂[i] (∂[j] (halfSpaceGreenPotential (weightedVorticity c ω)))) x)
          linarith
      _ ≤ C₂ * M + M := by linarith
      _ ≤ B := by rw [hB]; nlinarith
  -- Proposition 6.8: the expansion of `φ†` at the origin, `φ† = φ†_xy(0) x y + O(|x|³)`
  have hexp : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 →
      ‖fderiv ℝ (fun y ↦ weightedStream c φ y -
          (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 * (y 0 * y 1)) x‖ ≤
        B * ‖x‖ ^ (1 + 1 : ℝ) ∧
      |weightedStream c φ x -
          (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 * (x 0 * x 1)| ≤
        B * ‖x‖ ^ (2 + 1 : ℝ) := by
    intro x hx hx2
    obtain ⟨h1, h2⟩ := h68 hS hν3 hM x hx hx2
    have hp1 : 0 ≤ ‖x‖ ^ (1 + 1 : ℝ) := by positivity
    have hp2 : 0 ≤ ‖x‖ ^ (2 + 1 : ℝ) := by positivity
    constructor
    · refine h1.trans ?_
      rw [hB]; gcongr
    · refine h2.trans ?_
      rw [hB]; gcongr
  have hmixed : |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0| ≤ B :=
    abs_mixedDeriv_weightedStream_zero_le hc hS.stream (by positivity [cutoffRadius_pos hc 2])
      hgrad
  -- the pointwise bounds of `Z` and of `∇Z`, and from them the three parts of the `X₁` norm
  obtain ⟨hZ, h1, h2, h3, h4, h5⟩ :=
    h69 hS hν4 hM hB0 hgrad himp hhess hexp hmixed
  have hE0 : 0 ≤ c * (B + M) := by positivity
  have hED : c * (B + M) ≤ c * S * (B + M) := by
    have : c * (B + M) * 1 ≤ c * (B + M) * S := mul_le_mul_of_nonneg_left hS1 hE0
    nlinarith
  have hZd : ∀ x ∈ Boussinesq.BoundaryBlowup.quadrant, DifferentiableAt ℝ (correctedSource c φ) x :=
    fun x _ ↦ hZ.differentiable one_ne_zero x
  obtain ⟨n1, n2, n3⟩ := weightedNorms_le_of_pointwise hK hE0 hED hZd h1 h2 h3 h4
    (fun x hx ↦ h5 x hx.2.le)
  have hD : 27 * K * (c * S * (B + M)) = 27 * K * (A + 1) * c * S * M := by
    rw [hB]; ring
  rw [hD] at n1 n2 n3
  refine ⟨n1, n2, n3, fun x hx ↦ (h5 x hx).trans ?_⟩
  have : K * (c * (B + M)) = K * (A + 1) * c * M := by rw [hB]; ring
  rw [this]
  have hcM : 0 ≤ K * (A + 1) * c * M := by positivity
  nlinarith

end Euler.BoundaryBlowup
