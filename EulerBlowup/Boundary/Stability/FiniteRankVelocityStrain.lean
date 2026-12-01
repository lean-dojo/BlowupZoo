/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankComparison
public import EulerBlowup.Boundary.Stability.FiniteRankVelocity
public import EulerBlowup.Boundary.Stability.FiniteRankVelocityComparison

/-!
# The velocities of the two parts of the perturbation near the origin

## Motivation

Near the wall point the 3D velocity of a vorticity and its planar velocity differ by a strain
field, up to terms of second order. How small are these terms for the part `W₁` of the
perturbation and for the finite-rank part `Ŵ₂`, in the form that the cancellation of the
quadratic jets of `Ŵ₂` needs? (step 4 of the Euler outline, the nonlinear terms of `Ŵ₂` in the
comparison of Part I, Section 6.4.9; questions `bb-steps` and `bb-euler`)

## The idea

The field `finiteRankVelocity` reduces (`InnerComparisons.exists_finiteRankVelocity_of_parts`) to
the second-order closeness to the strain (`IsVelocityStrainClose`) near the origin of the 3D and
planar velocities of the two parts of the perturbation: the remainder `ω₁` with the streams `φ₁`
and `ψ - ψ₂`, and the finite-rank part `ω̂₂` with the streams `φ - φ₁` and `ψ₂`. Both follow
from the second-order expansion `u - ∇^⊥ψ = s (x₀, -x₁) + (0, (C_l m/2) x₁²) + R`
(`exists_rescaledVelocity_sub_planarStreamVelocity_expansion`), in which `s` is the difference of
the strains of the two velocities, `m = φ_xy(0)`, and `R` is of third order with a gradient of
second order: the horizontal remainder vanishes on the axis, which gives the factor `x₀`, and
the vertical quadratic term is `O(C_l |m| |x|²)` with `C_l ≤ δ`
(`isVelocityStrainClose_of_expansion`).

The expansion is small for two reasons. The main source `Ω` of the 3D stream differs from the
vorticity by an error that is small in `X₁`, and every other term carries the scale `C_l < δ`.
For the remainder, the error source `Ω(ω₁) - ω₁` is `O(δ + ν^{-γ})` in `X₁` (Part I (6.42)), and
the planar stream `ψ - ψ₂` is the stream of the `X₁` source `ω₁`, whose Taylor bounds at the
origin have the constant `C ‖ω₁‖_{X₁}`; the energy bounds `‖ω₁‖_{X₁}`. For the finite-rank part
the expansion comes from the uniform `C^{4,1}` bounds of `Ŵ₂` (Part I (6.92)), with the error
`K δ`.

The Hölder form of the comparison also needs the increments of the velocity gradients near the
origin. For the remainder the strain part is constant, the vertical quadratic term contributes
`C_l |m| |x - z|`, and the rest has increments `O(σ |x|^{3/2} |x - z|^{1/2})` on close pairs
`32 |x - z| ≤ |x|`, by the Hessian increments of the planar potential of an `X₁` source.

## Main results

* `isVelocityStrainClose_of_expansion`: if on `{x₁ > 0, |x| < 1/2}` the gradient of
  `u - ∇^⊥ψ - s (x₀, -x₁) - (0, (c m/2) x₁²)` is at most `E |x|²`, its vertical component at most
  `E |x|³` and `|c m| ≤ E`, the velocities are `2E`-close to the strain on the quadrant inside
  `|x| < 1/2` (all rescaled streams at a scale `0 < c ≤ 1` and all half-plane streams).
* `exists_isVelocityStrainClose_finiteRankPart`: the finite-rank part, from the uniform `C^{4,1}`
  bounds of `Ŵ₂` (`exists_finiteRankVelocity_expansion`); the hypothesis `hmode` of
  `InnerComparisons.exists_finiteRankVelocity_of_parts`. There are `K ≥ 0`, `ν₁ > 0` and
  `r₀ > 0` such that for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and every time of the bootstrap premise the
  closeness holds with `K (δ + ν^{-γ})` on the quadrant inside `r₀` (all profiles with `P.Spec`,
  all data and budgets with the bundle and the vorticity budgets of the modes, all bootstrap
  histories; the constants exist and are chosen before `ν`, `δ`, the history and the time).
* `exists_isVelocityStrainClose_remainder`: the remainder, whose planar stream is that of an `X₁`
  source (`exists_taylor_of_isSource`) and whose main source is `O(δ + ν^{-γ})`-close to it in
  `X₁` (`exists_remainderComparisons`); the hypothesis `hrem` of
  `InnerComparisons.exists_finiteRankVelocity_of_parts` (the same scope, without the vorticity
  budgets of the modes, for every half-plane stream `ψ` of the perturbation vorticity).
* `exists_remainderVelocity_increment`: the increments of the velocity gradients of the remainder,
  at most `K σ |x|^{1/2} |x - z|^{1/2}` for `32 |x - z| ≤ |x| < 1/4`, from
  `exists_rescaledVelocity_sub_planarStreamVelocity_increment` (the same scope as for the
  remainder; the constants exist).
* `SplitHistory.IsBootstrapTime.scale_lt`: `0 < C_l(t) < δ` at a time of the bootstrap premise
  (all profiles with `P.Spec`, all bootstrap histories).

## Relations

The closeness `IsVelocityStrainClose` is defined in `FiniteRankVelocityComparison.lean`. The
expansion and the Taylor bounds of the stream of an `X₁` source are
`exists_rescaledVelocity_sub_planarStreamVelocity_expansion` and `exists_taylor_of_isSource`
(`Velocity/RescaledVelocityExpansion.lean`); the increments are
`exists_rescaledVelocity_sub_planarStreamVelocity_increment`
(`Velocity/RescaledVelocityIncrement.lean`) and `exists_abs_hessian_quadrantPotential_sub_le`
(`Velocity/IncrementBounds.lean`). The factor `x₀` is `abs_horizontalVelocityRemainder_le` and
the expansion of the finite-rank part is `exists_finiteRankVelocity_expansion`
(`FiniteRankVelocity.lean`). The remainder enters through
`SplitHistory.IsSupportedHistory.remainder_omega_mem_weighted` (`FiniteRankVorticity.lean`),
`exists_remainderComparisons` (`InnerComparisons.lean`) and
`SplitHistory.IsSupportedHistory.finiteRankStreams` (`FiniteRankComparison.lean`).

`exists_isVelocityStrainClose_remainder` and `exists_isVelocityStrainClose_finiteRankPart` are
the two hypotheses of `InnerComparisons.exists_finiteRankVelocity_of_parts`. They are used by
`exists_onePointComparisons` (`InnerInputs.lean`) for the field `finiteRankVelocity` of
`OnePointComparisons`, by `InnerComparisons.exists_strainForcingComparison`
(`StrainForcingComparison.lean`) and by `exists_velocityTermDifference_near`
(`FiniteRankVelocityNear.lean`). `exists_remainderVelocity_increment` is used by
`exists_perturbationVelocity_increment` (`FiniteRankVelocityNear.lean`), which adds the
increments of the finite-rank part. `SplitHistory.IsBootstrapTime.scale_lt` is used in
`FiniteRankVelocityNear.lean`, `FiniteRankVelocityFar.lean`, `FiniteRankEstimate.lean`,
`FiniteRankNonlocalNear.lean`, `FiniteRankNonlocalFar.lean` and
`FiniteRankNonlocalVelocity.lean`. No other module uses `isVelocityStrainClose_of_expansion`.

## What stays open

`P.Spec` and the bundle `Certificates P D B` are hypotheses, and so is
`ModeVorticityCertificates D b` (the vorticity budgets of the modes) for the finite-rank part.
The constants `K` and `ν₁` are not computed; the statements give a radius `r₀ > 0`, which is
`1/2` in the proofs. The bounds hold near the origin only; away from the origin the comparisons
of `InnerComparisons` are used. The increments of the velocity gradients of the finite-rank part
are not proved here: they are a part of `exists_finiteRankVelocity_expansion`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.42), (6.92), Section 6.4.9.
-/

@[expose] public noncomputable section

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped Topology

open PDE (partialDeriv_congr_nhds)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-- **Second-order closeness to the strain from the expansion**: if, on `{x₁ > 0, |x| < 1/2}`, the
gradient of `u - ∇^⊥ψ - s (x₀, -x₁) - (0, (c m/2) x₁²)` is at most `E |x|²`, its vertical
component at most `E |x|³`, and `|c m| ≤ E`, then the velocities are `2E`-close to the strain `s`
at every point of the quadrant with `|x| < 1/2`. Both parts of the perturbation pass through
this step (`exists_isVelocityStrainClose_finiteRankPart`,
`exists_isVelocityStrainClose_remainder`). Proof: the horizontal component of the difference
vanishes on the axis, so the bound of its horizontal derivative gives the factor `x₀`
(`abs_horizontalVelocityRemainder_le`); the vertical quadratic term is at most `(E/2) |x|²`; and
`|x|³ ≤ |x|² ≤ |x|` inside the half disc. -/
theorem isVelocityStrainClose_of_expansion {c s m E : ℝ} {ω ω' φ ψ : ℝ^2 → ℝ}
    (hφ : IsRescaledStream c ω φ) (hψ : IsHalfPlaneStream ω' ψ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hE : 0 ≤ E) (hcm : |c * m| ≤ E)
    (hg0 : ∀ z : ℝ^2, 0 < z 1 → ‖z‖ < 1 / 2 → ∀ k : Fin 2,
      |(∂[k] fun w ↦ rescaledVelocity c φ w 0) z -
        (∂[k] fun w ↦ planarStreamVelocity ψ w 0) z - (if k = 0 then s else 0)| ≤ E * ‖z‖ ^ 2)
    (hg1 : ∀ z : ℝ^2, 0 < z 1 → ‖z‖ < 1 / 2 → ∀ k : Fin 2,
      |(∂[k] fun w ↦ rescaledVelocity c φ w 1) z -
        (∂[k] fun w ↦ planarStreamVelocity ψ w 1) z -
          (if k = 0 then 0 else -s + c * m * z 1)| ≤ E * ‖z‖ ^ 2)
    (hv : ∀ z : ℝ^2, 0 < z 1 → ‖z‖ < 1 / 2 →
      |rescaledVelocity c φ z 1 - planarStreamVelocity ψ z 1 + s * z 1 - c * m / 2 * z 1 ^ 2| ≤
        E * ‖z‖ ^ 3)
    {x : ℝ^2} (hx : x ∈ quadrant) (hxr : ‖x‖ < 1 / 2) :
    IsVelocityStrainClose (rescaledVelocity c φ) (planarStreamVelocity ψ) s (2 * E) x := by
  have hx0 : 0 < x 0 := hx.1
  have hx1 : 0 < x 1 := hx.2
  have hn := norm_nonneg x
  have hx1n : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
  have hr2 : ‖x‖ ^ 2 ≤ ‖x‖ := by nlinarith
  have hr3 : ‖x‖ ^ 3 ≤ ‖x‖ ^ 2 := pow_le_pow_of_le_one hn (by linarith) (by norm_num)
  have hE2 : E * ‖x‖ ^ 2 ≤ 2 * E * ‖x‖ := by nlinarith [mul_nonneg hE hn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- the horizontal component vanishes on the axis, which gives the factor `x₀`
  · have h := abs_horizontalVelocityRemainder_le hφ hψ hc hc1 hE
      (fun z hz1 hz ↦ by simpa using hg0 z hz1 hz 0) hx1 hxr
    rw [abs_of_pos hx0] at h
    calc _ ≤ E * x 0 * ‖x‖ ^ 2 := h
      _ = E * x 0 * ‖x‖ * ‖x‖ := by ring
      _ ≤ E * x 0 * ‖x‖ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 2 * E * (x 0 * ‖x‖) := by nlinarith [mul_nonneg (mul_nonneg hE hx0.le) hn]
  -- the vertical component: the cubic remainder and the quadratic term `(c m/2) x₁²`
  · have h := hv x hx1 hxr
    have hq : |c * m / 2 * x 1 ^ 2| ≤ E / 2 * ‖x‖ ^ 2 := by
      rw [abs_mul, abs_div, abs_pow, abs_two]
      have : |x 1| ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx1n 2
      exact mul_le_mul (by linarith) this (by positivity) (by positivity)
    have e : rescaledVelocity c φ x 1 - planarStreamVelocity ψ x 1 + s * x 1 =
        (rescaledVelocity c φ x 1 - planarStreamVelocity ψ x 1 + s * x 1 -
          c * m / 2 * x 1 ^ 2) + c * m / 2 * x 1 ^ 2 := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : E * ‖x‖ ^ 3 ≤ E * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hr3 hE
    have h4 : 0 ≤ E * ‖x‖ ^ 2 := by positivity
    have h5 : E / 2 * ‖x‖ ^ 2 = E * ‖x‖ ^ 2 / 2 := by ring
    have h6 : 2 * E * ‖x‖ ^ 2 = 2 * (E * ‖x‖ ^ 2) := by ring
    rw [h6]
    linarith
  -- the four derivatives: `E |x|² ≤ 2 E |x|`, with `|c m x₁| ≤ E |x|` for `∂₁` of the vertical one
  · have h := hg0 x hx1 hxr 0
    simp only [ite_true] at h
    exact h.trans hE2
  · have h := hg1 x hx1 hxr 0
    simp only [ite_true, sub_zero] at h
    exact h.trans hE2
  · have h := hg0 x hx1 hxr 1
    simp only [one_ne_zero, ite_false, sub_zero] at h
    exact h.trans hE2
  · have h := hg1 x hx1 hxr 1
    simp only [one_ne_zero, ite_false] at h
    have hcmx : |c * m * x 1| ≤ E * ‖x‖ := by
      rw [abs_mul]; exact mul_le_mul hcm hx1n (abs_nonneg _) hE
    have e : (∂[(1 : Fin 2)] fun w ↦ rescaledVelocity c φ w 1) x -
          (∂[(1 : Fin 2)] fun w ↦ planarStreamVelocity ψ w 1) x + s =
        ((∂[(1 : Fin 2)] fun w ↦ rescaledVelocity c φ w 1) x -
          (∂[(1 : Fin 2)] fun w ↦ planarStreamVelocity ψ w 1) x - (-s + c * m * x 1)) +
          c * m * x 1 := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : E * ‖x‖ ^ 2 ≤ E * ‖x‖ := mul_le_mul_of_nonneg_left hr2 hE
    linarith

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- The scale of a bootstrap time is positive and below `δ`: `C_l (1 + S) < δ` by Assumption 1'
and `S ≥ 1`. -/
theorem SplitHistory.IsBootstrapTime.scale_lt (hP : P.Spec) {χ : ℝ → ℝ} {ν ν₂ δ : ℝ}
    {S : SplitHistory} {t : ℝ} (hν0 : 0 < ν) (ht : S.IsBootstrapTime P D χ ν B ν₂ δ t) :
    0 < S.scale t ∧ S.scale t < δ := by
  have hS := ht.history.toIsSupportedHistory
  have hc : 0 < S.scale t := (hS.isSupportedRescaledStream_perturbation hP hν0 ht.mem).scale_pos
  have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
  have h1 : S.scale t * (1 + S.support t) < δ := (hS.support t ht.mem).trans_le (min_le_left _ _)
  have h2 : S.scale t ≤ S.scale t * (1 + S.support t) :=
    le_mul_of_one_le_right hc.le (by linarith)
  exact ⟨hc, by linarith⟩

/-- **The velocities of the finite-rank part are close to the strain near the origin**: from
`P.Spec`, the certificate bundle and the vorticity budgets of the modes there are `K ≥ 0`,
`ν₁ > 0` and `r₀ > 0` (`r₀ = 1/2` in the proof) such that at every bootstrap time, on the quadrant
inside `|x| < r₀`, the 3D velocity of
`φ₂ = φ - φ₁` and the planar velocity of `ψ₂` are `K (δ + ν^{-γ})`-close to the strain
`s = u_x(φ₂)(0) - c_ω(ψ₂)`: the hypothesis `hmode` of
`InnerComparisons.exists_finiteRankVelocity_of_parts` (used in
`exists_onePointComparisons`). Proof: the expansion of the velocities of `ω̂₂` with the error
`K_v δ` (`exists_finiteRankVelocity_expansion`), then `isVelocityStrainClose_of_expansion` and
`δ ≤ δ + ν^{-γ}`. -/
theorem exists_isVelocityStrainClose_finiteRankPart (hP : P.Spec) (C : Certificates P D B)
    {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b) {χ : ℝ → ℝ} {ν₂ γ : ℝ} :
    ∃ K ν₁ r₀, 0 ≤ K ∧ 0 < ν₁ ∧ 0 < r₀ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ →
      ∀ (S : SplitHistory) (t : ℝ), S.IsBootstrapTime P D χ ν B ν₂ δ t →
      ∀ x ∈ quadrant, ‖x‖ < r₀ →
        IsVelocityStrainClose
          (rescaledVelocity (S.scale t) fun y ↦ S.stream t y - S.remainderStream t y)
          (planarStreamVelocity (S.modeStream t))
          (rescaledStrain (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y) -
            streamStrain (S.modeStream t)) (K * (δ + ν ^ (-γ))) x := by
  obtain ⟨Kv, ν₁, hKv, hν₁, hexp⟩ :=
    exists_finiteRankVelocity_expansion hP C hV (χ := χ) (ν₂ := ν₂)
  refine ⟨2 * Kv, ν₁, 1 / 2, by positivity, by linarith, by norm_num,
    fun ν hν δ hδ S t ht x hx hxr ↦ ?_⟩
  have hν0 : 0 < ν := by linarith
  have hδ1 : δ ≤ 1 := hδ.trans (inv_le_one_of_one_le₀ hν₁)
  obtain ⟨hc, hcδ⟩ := ht.scale_lt hP hν0
  have hS := ht.history.toIsSupportedHistory
  obtain ⟨hφ, hψ, -⟩ := hS.finiteRankStreams C ht.mem
  obtain ⟨-, hcm, hv, -⟩ := hexp ν hν δ hδ S t ht
  have hδ0 : 0 ≤ δ := hc.le.trans hcδ.le
  have hrs := partialDeriv_rescaledVelocity_zero_zero hφ
  have h := isVelocityStrainClose_of_expansion hφ hψ hc (by linarith) (by positivity) hcm
    (fun z hz1 hz ↦ (hv z hz1 hz).1) (fun z hz1 hz ↦ (hv z hz1 hz).2.1)
    (fun z hz1 hz ↦ (hv z hz1 hz).2.2.2.1) hx hxr
  have hs : rescaledStrain (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y) -
      streamStrain (S.modeStream t) = -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
        (fun w ↦ S.stream t w - S.remainderStream t w))) 0 - streamStrain (S.modeStream t) := by
    rw [← hrs]; rfl
  rw [hs]
  refine h.mono ?_ hx.1.le
  have : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  calc 2 * (Kv * δ) = 2 * Kv * δ := by ring
    _ ≤ 2 * Kv * (δ + ν ^ (-γ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **The remainder as an `X₁` source with its streams at a bootstrap time**: for a threshold
`ν' > 0` of the scale, from `P.Spec` and the certificates there are `K, M₀, M_w ≥ 0` and `ν₀ ≥ 1`
such that at every bootstrap time, for every half-plane stream `ψ` of `ω`, the even extension `f`
of `ω₁` has `‖f‖_{X₁} ≤ M₀` and the weighted bounds `M_w` of the `w₂` class, its error source
`Ω(f) - f` is `K σ`-small in `X₁` (`exists_remainderComparisons`), `ψ - ψ₂` is a half-plane stream
of `f`, and the scale has `0 < C_l ≤ σ`, `C_l ≤ 1` and `C_l (1 + S') < ν'`. -/
private theorem exists_remainder_source (hP : P.Spec) (C : Certificates P D B) {χ : ℝ → ℝ}
    {ν₂ γ ν' : ℝ} (hν' : 0 < ν') :
    ∃ K ν₀ M₀ Mw, 0 ≤ K ∧ 1 ≤ ν₀ ∧ 0 ≤ M₀ ∧ 0 ≤ Mw ∧ ∀ ν, ν₀ ≤ ν → ∀ δ, δ ≤ ν₀⁻¹ →
      ∀ (S : SplitHistory) (t : ℝ), S.IsBootstrapTime P D χ ν B ν₂ δ t →
      ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
        0 < S.scale t ∧ S.scale t ≤ δ + ν ^ (-γ) ∧ S.scale t ≤ 1 ∧ ∃ S',
          IsSupportedRescaledStream (S.scale t) S'
            (PDE.Analysis.evenReflection (S.remainder t).omega) (S.remainderStream t) ∧
          S.scale t * (1 + S') < ν' ∧
          sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) *
            PDE.Analysis.evenReflection (S.remainder t).omega x) ≤ ENNReal.ofReal Mw ∧
          (∀ y : ℝ^2, 0 < y 1 →
            |PDE.Analysis.evenReflection (S.remainder t).omega y| ≤ Mw * ‖y‖) ∧
          IsSource (fun z ↦ mainSource (S.scale t)
              (PDE.Analysis.evenReflection (S.remainder t).omega) (S.remainderStream t) z -
            PDE.Analysis.evenReflection (S.remainder t).omega z) (K * (δ + ν ^ (-γ))) ∧
          IsSource (PDE.Analysis.evenReflection (S.remainder t).omega) M₀ ∧
          IsHalfPlaneStream (PDE.Analysis.evenReflection (S.remainder t).omega)
            (fun y ↦ ψ y - S.modeStream t y) := by
  obtain ⟨K, νs, hK, hνs, hcmp⟩ := exists_remainderComparisons hP C (χ := χ) (ν₂ := ν₂) (γ := γ)
  set L := max B.spaceTime.support 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  set K₁' := 1 + (EnergyComponent.grow 0).scale⁻¹ + (EnergyComponent.holder 0).scale⁻¹ with hK₁'
  have hK₁'0 : 0 ≤ K₁' := by
    have := inv_pos.2 (EnergyComponent.grow 0).scale_pos
    have := inv_pos.2 (EnergyComponent.holder 0).scale_pos
    rw [hK₁']; linarith
  set M₀ := E * K₁' + 5 / 3 * E with hM₀
  set Mw := 28 * (E * K₁') + 5 / 3 * E with hMw
  have hM₀0 : 0 ≤ M₀ := by positivity
  have hMw0 : 0 ≤ Mw := by positivity
  have hMw' : 5 / 3 * E ≤ Mw := by
    have := mul_nonneg hE0 hK₁'0
    rw [hMw]; linarith
  set A := 2 * (1 + L) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨K, max νs (A / ν'), M₀, Mw, hK, le_max_of_le_left hνs, hM₀0, hMw0,
    fun ν hν δ hδ S t ht ψ hψ ↦ ?_⟩
  have hνs' : νs ≤ ν := (le_max_left _ _).trans hν
  have hν0 : 0 < ν := by linarith
  have hδs : δ ≤ νs⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _))
  have hδ1 : δ ≤ 1 := hδs.trans (inv_le_one_of_one_le₀ hνs)
  have hδA : A * δ ≤ ν' := by
    have h := hδ.trans (inv_anti₀ (by positivity) (le_max_right _ _))
    rw [inv_div, le_div_iff₀ hA0] at h
    linarith
  obtain ⟨hc, hcδ⟩ := ht.scale_lt hP hν0
  have hS := ht.history.toIsSupportedHistory
  have hEt : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t ⟨ht.mem.1, le_rfl⟩).trans
      ht.energy_lt.le
  -- `ω₁` in the weighted class: its even extension has the stream `φ₁` and `X₁` norm at most `M₀`
  obtain ⟨-, -, hIS, hcS', hsn0, hsnw, hlin⟩ :=
    hS.remainder_omega_mem_weighted hP C hν0 ht.mem hEt
  have hσ0 : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  set c := S.scale t with hcdef
  set ω₁ := (S.remainder t).omega with hω₁
  set f := PDE.Analysis.evenReflection ω₁ with hf
  set φ₁ := S.remainderStream t with hφ₁
  have hf₁ : ∀ y : ℝ^2, 0 ≤ y 1 → f y = ω₁ y := fun y hy ↦
    PDE.Analysis.evenReflection_of_nonneg hy
  refine ⟨hc, by linarith, by linarith, _, hIS, hcS'.trans_le hδA, hsnw,
    fun y hy ↦ (hlin y hy).trans (mul_le_mul_of_nonneg_right hMw' (norm_nonneg _)), ?_,
    ⟨hM₀0, hIS.continuous.continuousOn, hIS.odd, hsn0⟩, ?_⟩
  -- the error source `Ω(f) - f` is `K σ`-small in `X₁`: on the quadrant it is that of `ω₁`
  · have hδ0 : 0 ≤ δ := hc.le.trans hcδ.le
    refine ⟨mul_nonneg hK (by linarith),
      ((continuous_mainSource hIS).sub hIS.continuous).continuousOn,
      fun y hy ↦ by simp only [mainSource_coordinateReflection hIS hy, hIS.odd y hy]; ring, ?_⟩
    have hm : EqOn (fun x ↦ mainSource c ω₁ φ₁ x - ω₁ x) (fun x ↦ mainSource c f φ₁ x - f x)
        quadrant := fun y hy ↦ by
      simp only [mainSource, weightedVorticity, hf₁ y hy.2.le]
    rw [← sourceNorm_congr hm]
    exact (hcmp ν hνs' δ hδs S t ⟨ht.history, ht.mem, hEt⟩).1
  -- `ψ - ψ₂` is a half-plane stream of `ω - ω̂₂ = ω₁`
  · obtain ⟨-, hψ₂, -⟩ := hS.finiteRankStreams C ht.mem
    refine (hψ.sub hψ₂).congr_vorticity fun y hy ↦ ?_
    rw [hf₁ y (le_of_lt (show (0 : ℝ) < y 1 from hy)), hω₁, hS.split.eq_sub t ht.mem,
      PerturbationState.sub_omega]

/-- The constant of the strain expansion of the remainder: with the expansion constant `C_E`, the
Taylor constant `C_T` of the planar stream and `‖Ω(f) - f‖_{X₁} ≤ K σ`,
`C_E (K σ + c (2 C_T M₀ + K σ)) + c (C_T M₀ + 66 K σ) ≤ K₂ σ` for `c ≤ σ`, `c ≤ 1`. -/
private theorem remainder_expansion_constant_le {CE K CT M₀ c σ : ℝ} (hCE : 0 ≤ CE)
    (hK : 0 ≤ K) (hT : 0 ≤ CT * M₀) (hσ : 0 ≤ σ) (hcσ : c ≤ σ) (hc1 : c ≤ 1) :
    CE * (K * σ + c * (CT * M₀ + CT * M₀ + K * σ)) + c * (CT * M₀ + 66 * (K * σ)) ≤
      (2 * CE * K + 2 * CE * (CT * M₀) + CT * M₀ + 66 * K) * σ := by
  have hMD : 0 ≤ K * σ := mul_nonneg hK hσ
  have e1 : c * (CT * M₀ + CT * M₀ + K * σ) ≤ 2 * (CT * M₀) * σ + K * σ := by
    have h1 : c * (CT * M₀ + CT * M₀) ≤ σ * (CT * M₀ + CT * M₀) :=
      mul_le_mul_of_nonneg_right hcσ (by positivity)
    have h2 : c * (K * σ) ≤ K * σ := mul_le_of_le_one_left hMD hc1
    calc c * (CT * M₀ + CT * M₀ + K * σ) = c * (CT * M₀ + CT * M₀) + c * (K * σ) := by ring
      _ ≤ σ * (CT * M₀ + CT * M₀) + K * σ := add_le_add h1 h2
      _ = 2 * (CT * M₀) * σ + K * σ := by ring
  have e2 : c * (CT * M₀ + 66 * (K * σ)) ≤ CT * M₀ * σ + 66 * (K * σ) := by
    have h1 : c * (CT * M₀) ≤ σ * (CT * M₀) := mul_le_mul_of_nonneg_right hcσ hT
    have h2 : c * (66 * (K * σ)) ≤ 66 * (K * σ) := mul_le_of_le_one_left (by positivity) hc1
    calc c * (CT * M₀ + 66 * (K * σ)) = c * (CT * M₀) + c * (66 * (K * σ)) := by ring
      _ ≤ σ * (CT * M₀) + 66 * (K * σ) := add_le_add h1 h2
      _ = CT * M₀ * σ + 66 * (K * σ) := by ring
  have e3 : CE * (K * σ + c * (CT * M₀ + CT * M₀ + K * σ)) ≤
      CE * (K * σ + (2 * (CT * M₀) * σ + K * σ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hCE
  calc _ ≤ CE * (K * σ + (2 * (CT * M₀) * σ + K * σ)) + (CT * M₀ * σ + 66 * (K * σ)) :=
        add_le_add e3 e2
    _ = (2 * CE * K + 2 * CE * (CT * M₀) + CT * M₀ + 66 * K) * σ := by ring

/-- **The velocities of the remainder are close to the strain near the origin**: from `P.Spec` and
the certificate bundle there are `K ≥ 0`, `ν₁ > 0` and `r₀ > 0` (`r₀ = 1/2` in the proof) such that
at every bootstrap time, for
every half-plane stream `ψ` of `ω`, on the quadrant inside `|x| < r₀`, the 3D velocity of `φ₁` and
the planar velocity of `ψ - ψ₂` (the stream of `ω₁`) are `K (δ + ν^{-γ})`-close to the strain
`s = u_x(φ₁)(0) - c_ω(ψ - ψ₂)`: the hypothesis `hrem` of
`InnerComparisons.exists_finiteRankVelocity_of_parts` (used in
`exists_onePointComparisons`). Proof: the expansion
`exists_rescaledVelocity_sub_planarStreamVelocity_expansion` for the even extension of `ω₁`
across the wall. The error source `Ω(ω₁) - ω₁` is `O(δ + ν^{-γ})` in
`X₁` (`exists_remainderComparisons`); the planar stream of the `X₁` source `ω₁` has the Taylor
bounds of `exists_taylor_of_isSource` with constant `C ‖ω₁‖_{X₁}`; and the scale is at most
`δ + ν^{-γ}`. -/
theorem exists_isVelocityStrainClose_remainder (hP : P.Spec) (C : Certificates P D B)
    {χ : ℝ → ℝ} {ν₂ γ : ℝ} :
    ∃ K ν₁ r₀, 0 ≤ K ∧ 0 < ν₁ ∧ 0 < r₀ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ →
      ∀ (S : SplitHistory) (t : ℝ), S.IsBootstrapTime P D χ ν B ν₂ δ t →
      ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ x ∈ quadrant, ‖x‖ < r₀ →
        IsVelocityStrainClose (rescaledVelocity (S.scale t) (S.remainderStream t))
          (planarStreamVelocity fun y ↦ ψ y - S.modeStream t y)
          (rescaledStrain (S.scale t) (S.remainderStream t) -
            streamStrain fun y ↦ ψ y - S.modeStream t y) (K * (δ + ν ^ (-γ))) x := by
  obtain ⟨νE, CE, hνE, hCE, hB1⟩ := exists_rescaledVelocity_sub_planarStreamVelocity_expansion
  obtain ⟨CT, hCT, hTay⟩ := exists_taylor_of_isSource
  obtain ⟨K, ν₀, M₀, Mw, hK, hν₀, hM₀0, hMw0, hsrc⟩ :=
    exists_remainder_source hP C (χ := χ) (ν₂ := ν₂) (γ := γ) hνE
  set K₂ := 2 * CE * K + 2 * CE * (CT * M₀) + CT * M₀ + 66 * K with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨2 * K₂, ν₀, 1 / 2, by positivity, by linarith, by norm_num,
    fun ν hν δ hδ S t ht ψ hψ x hx hxr ↦ ?_⟩
  obtain ⟨hc, hcσ, hc1, S', hIS, hcS, hsnw, hlin, hsrcD, hsrcf, hψ'⟩ :=
    hsrc ν hν δ hδ S t ht ψ hψ
  set c := S.scale t with hcdef
  set φ₁ := S.remainderStream t with hφ₁
  set σ := δ + ν ^ (-γ) with hσ
  have hσ0 : 0 ≤ σ := hc.le.trans hcσ
  have hCT0 : 0 ≤ CT * M₀ := by positivity
  obtain ⟨-, hT⟩ := hTay hsrcf hψ'
  obtain ⟨hmb, hexp⟩ := hB1 hIS hcS hMw0 hsnw hlin hsrcD hψ' hCT0 hCT0
    (fun y hy1 hy ↦ (hT y hy1 hy).1) (fun y hy1 hy ↦ (hT y hy1 hy).2.1)
    (fun y hy1 hy ↦ (hT y hy1 hy).2.2)
  set m := (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ₁)) 0 with hm
  set Ex := CE * (K * σ + c * (CT * M₀ + CT * M₀ + K * σ)) + c * (CT * M₀ + 66 * (K * σ))
    with hEx
  have hMD0 : 0 ≤ K * σ := mul_nonneg hK hσ0
  have hEx0 : 0 ≤ Ex := by positivity
  have hcm : |c * m| ≤ Ex := by
    rw [abs_mul, abs_of_pos hc]
    have : c * |m| ≤ c * (CT * M₀ + 66 * (K * σ)) := mul_le_mul_of_nonneg_left hmb hc.le
    have : 0 ≤ CE * (K * σ + c * (CT * M₀ + CT * M₀ + K * σ)) := by positivity
    linarith
  have hEle : CE * (K * σ + c * (CT * M₀ + CT * M₀ + K * σ)) ≤ Ex := by
    have : 0 ≤ c * (CT * M₀ + 66 * (K * σ)) := by positivity
    linarith
  have hK₂σ : Ex ≤ K₂ * σ :=
    remainder_expansion_constant_le hCE hK hCT0 hσ0 hcσ hc1
  have h := isVelocityStrainClose_of_expansion hIS.stream hψ' hc hc1 hEx0 hcm
    (fun z hz1 hz k ↦ ((hexp z hz1 hz).1 k).trans
      (mul_le_mul_of_nonneg_right hEle (by positivity)))
    (fun z hz1 hz k ↦ ((hexp z hz1 hz).2.1 k).trans
      (mul_le_mul_of_nonneg_right hEle (by positivity)))
    (fun z hz1 hz ↦ (hexp z hz1 hz).2.2.2.trans
      (mul_le_mul_of_nonneg_right hEle (by positivity))) hx hxr
  have hrs := partialDeriv_rescaledVelocity_zero_zero hIS.stream
  have hs : rescaledStrain c φ₁ - streamStrain (fun y ↦ ψ y - S.modeStream t y) =
      -m - streamStrain (fun y ↦ ψ y - S.modeStream t y) := by
    rw [← hrs]; rfl
  rw [hs]
  refine h.mono ?_ hx.1.le
  linarith

/-- **The increments of the velocity gradients of the remainder near the origin**: from `P.Spec`
and the certificate bundle there are `K ≥ 0` and `ν₁ > 0` such that at every bootstrap time, for
every half-plane stream `ψ` of `ω`, at `x₁, z₁ > 0` with `32 |x - z| ≤ |x| < 1/4`, every entry of
the gradient of the 3D velocity of `φ₁` minus the planar velocity of `ψ - ψ₂` has increment at most
`K (δ + ν^{-γ}) |x|^{1/2} |x - z|^{1/2}`. The Hölder form of the comparison near the origin uses
it through `exists_perturbationVelocity_increment`, which adds the increments of the finite-rank
part. Proof: the strain part is constant; the vertical quadratic
term `(C_l m/2) x₁²` contributes `C_l |m| |x - z|`, and the rest is the increment estimate
`exists_rescaledVelocity_sub_planarStreamVelocity_increment` with the Hessian increments of the
planar potential of the `X₁` source `ω₁` (`exists_abs_hessian_quadrantPotential_sub_le`). -/
theorem exists_remainderVelocity_increment (hP : P.Spec) (C : Certificates P D B)
    {χ : ℝ → ℝ} {ν₂ γ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 0 < ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ →
      ∀ (S : SplitHistory) (t : ℝ), S.IsBootstrapTime P D χ ν B ν₂ δ t →
      ∀ ψ, IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ →
      ∀ x z : ℝ^2, 0 < x 1 → 0 < z 1 → ‖x‖ < 1 / 4 → 32 * ‖x - z‖ ≤ ‖x‖ → ∀ j k : Fin 2,
        |((∂[k] fun y ↦ rescaledVelocity (S.scale t) (S.remainderStream t) y j) x -
              (∂[k] fun y ↦ planarStreamVelocity (fun y ↦ ψ y - S.modeStream t y) y j) x) -
            ((∂[k] fun y ↦ rescaledVelocity (S.scale t) (S.remainderStream t) y j) z -
              (∂[k] fun y ↦ planarStreamVelocity (fun y ↦ ψ y - S.modeStream t y) y j) z)| ≤
          K * (δ + ν ^ (-γ)) * ‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨νE, CE, hνE, hCE, hB1⟩ := exists_rescaledVelocity_sub_planarStreamVelocity_expansion
  obtain ⟨νI, CB, hνI, hCB, hB2⟩ := exists_rescaledVelocity_sub_planarStreamVelocity_increment
  obtain ⟨CI, hCI, hHI⟩ := exists_abs_hessian_quadrantPotential_sub_le
  obtain ⟨CT, hCT, hTay⟩ := exists_taylor_of_isSource
  obtain ⟨K, ν₀, M₀, Mw, hK, hν₀, hM₀0, hMw0, hsrc⟩ :=
    exists_remainder_source hP C (χ := χ) (ν₂ := ν₂) (γ := γ) (lt_min hνE hνI)
  set K₂ := 2 * CE * K + 2 * CE * (CT * M₀) + CT * M₀ + 66 * K with hK₂
  set K₃ := CB * (2 * K + (2 * CT + CI) * M₀) with hK₃
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hK₃0 : 0 ≤ K₃ := by positivity
  refine ⟨K₂ + K₃, ν₀, by positivity, by linarith,
    fun ν hν δ hδ S t ht ψ hψ x z hx1 hz1 hx hxz ↦ ?_⟩
  obtain ⟨hc, hcσ, hc1, S', hIS, hcS, hsnw, hlin, hsrcD, hsrcf, hψ'⟩ :=
    hsrc ν hν δ hδ S t ht ψ hψ
  set c := S.scale t with hcdef
  set φ₁ := S.remainderStream t with hφ₁
  set f := PDE.Analysis.evenReflection (S.remainder t).omega with hf
  set σ := δ + ν ^ (-γ) with hσ
  have hσ0 : 0 ≤ σ := hc.le.trans hcσ
  have hMD0 : 0 ≤ K * σ := mul_nonneg hK hσ0
  have hCT0 : 0 ≤ CT * M₀ := by positivity
  obtain ⟨-, hT⟩ := hTay hsrcf hψ'
  -- the mixed coefficient `m` of `φ₁` from the expansion
  have hmb := (hB1 hIS (hcS.trans_le (min_le_left _ _)) hMw0 hsnw hlin hsrcD hψ' hCT0 hCT0
    (fun y hy1 hy ↦ (hT y hy1 hy).1) (fun y hy1 hy ↦ (hT y hy1 hy).2.1)
    (fun y hy1 hy ↦ (hT y hy1 hy).2.2)).1
  set m := (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ₁)) 0 with hm
  have hcm : |c * m| ≤ K₂ * σ := by
    rw [abs_mul, abs_of_pos hc]
    have h1 : c * |m| ≤ c * (CT * M₀ + 66 * (K * σ)) := mul_le_mul_of_nonneg_left hmb hc.le
    have h2 : 0 ≤ CE * (K * σ + c * (CT * M₀ + CT * M₀ + K * σ)) := by positivity
    have h3 := remainder_expansion_constant_le hCE hK hCT0 hσ0 hcσ hc1
    linarith
  -- the Hessian increments of `ψ - ψ₂`, the potential of `f`
  have hψ'q := hψ'.eqOn hsrcf.isHalfPlaneStream
  have hd2 : ∀ y : ℝ^2, 0 < y 1 → ∀ k l : Fin 2,
      (∂[l] (∂[k] (fun y ↦ ψ y - S.modeStream t y))) y =
        (∂[l] (∂[k] (GreenFunction.quadrantPotential f))) y := by
    intro y hy k l
    refine partialDeriv_congr_nhds l ?_
    filter_upwards [isOpen_upperHalfPlane.mem_nhds (show y ∈ upperHalfPlane from hy)] with w hw
    exact partialDeriv_congr_nhds k (Filter.eventuallyEq_of_mem
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hw) hψ'q)
  set M₃ := (CT + CI) * M₀ with hM₃
  have hM₃0 : 0 ≤ M₃ := by positivity
  have hCTM : CT * M₀ ≤ M₃ := by
    rw [hM₃]; exact mul_le_mul_of_nonneg_right (by linarith) hM₀0
  have h32 : ∀ y : ℝ^2, ‖y‖ ≤ 1 → ‖y‖ ^ (3 / 2 : ℝ) ≤ ‖y‖ ^ (1 / 2 : ℝ) := fun y hy ↦
    rpow_three_halves_le_rpow_half (norm_nonneg y) hy
  have hH3 : ∀ x z : ℝ^2, 0 < x 1 → 0 < z 1 → ‖x‖ < 1 → 32 * ‖x - z‖ ≤ ‖x‖ →
      ∀ k l : Fin 2, |(∂[l] (∂[k] (fun y ↦ ψ y - S.modeStream t y))) x -
        (∂[l] (∂[k] (fun y ↦ ψ y - S.modeStream t y))) z| ≤
          M₃ * ‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    intro x z hx1 hz1 hx hxz k l
    rw [hd2 x hx1 k l, hd2 z hz1 k l]
    refine (hHI hsrcf x z hx1 hz1 hx.le hxz k l).trans ?_
    have hCIM : CI * M₀ ≤ M₃ := by
      rw [hM₃]; exact mul_le_mul_of_nonneg_right (by linarith) hM₀0
    have h1 : CI * M₀ * ‖x‖ ^ (3 / 2 : ℝ) ≤ M₃ * ‖x‖ ^ (1 / 2 : ℝ) :=
      mul_le_mul hCIM (h32 x hx.le) (by positivity) hM₃0
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hinc := hB2 hIS (hcS.trans_le (min_le_right _ _)) hMw0 hsnw hlin hsrcD hψ' hCT0 hM₃0
    (fun y hy1 hy ↦ (hT y hy1 hy).1)
    (fun y hy1 hy k l ↦ ((hT y hy1 hy).2.1 k l).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)))
    (fun y hy1 hy k ↦ ((hT y hy1 hy).2.2 k).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))) hH3 x z hx1 hz1 hx hxz
  have hEI : CB * (K * σ + c * (CT * M₀ + M₃ + K * σ)) ≤ K₃ * σ := by
    have h1 : c * (CT * M₀ + M₃ + K * σ) ≤ (CT * M₀ + M₃) * σ + K * σ := by
      have a1 : c * (CT * M₀ + M₃) ≤ σ * (CT * M₀ + M₃) :=
        mul_le_mul_of_nonneg_right hcσ (by positivity)
      have a2 : c * (K * σ) ≤ K * σ := mul_le_of_le_one_left hMD0 hc1
      calc c * (CT * M₀ + M₃ + K * σ) = c * (CT * M₀ + M₃) + c * (K * σ) := by ring
        _ ≤ σ * (CT * M₀ + M₃) + K * σ := add_le_add a1 a2
        _ = (CT * M₀ + M₃) * σ + K * σ := by ring
    calc CB * (K * σ + c * (CT * M₀ + M₃ + K * σ)) ≤
          CB * (K * σ + ((CT * M₀ + M₃) * σ + K * σ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCB
      _ = K₃ * σ := by rw [hK₃, hM₃]; ring
  -- from `|x|^{3/2} |x - z|^{1/2}` to `|x|^{1/2} |x - z|^{1/2}`, restoring `C_l m x₁`
  have ht0 := norm_nonneg (x - z)
  have htx : ‖x - z‖ ≤ ‖x‖ := by linarith
  have hq0 : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
  have ht12 : ‖x - z‖ ≤ ‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    le_rpow_half_mul_rpow_half ht0 htx
  set Wh := ‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) with hWh
  have hWh0 : 0 ≤ Wh := by positivity
  have hK₃σ : CB * (K * σ + c * (CT * M₀ + M₃ + K * σ)) * ‖x‖ ^ (3 / 2 : ℝ) *
      ‖x - z‖ ^ (1 / 2 : ℝ) ≤ K₃ * σ * Wh := by
    rw [mul_assoc]
    exact mul_le_mul hEI (mul_le_mul_of_nonneg_right (h32 x (by linarith)) hq0) (by positivity)
      (by positivity)
  have hcmx : |c * m * x 1 - c * m * z 1| ≤ K₂ * σ * Wh := by
    rw [show c * m * x 1 - c * m * z 1 = c * m * (x 1 - z 1) by ring, abs_mul]
    have h1 : |x 1 - z 1| ≤ ‖x - z‖ := by simpa using PiLp.norm_apply_le (x - z) 1
    exact mul_le_mul hcm (h1.trans ht12) (abs_nonneg _) (by positivity)
  have hK3le : K₃ * σ * Wh ≤ (K₂ + K₃) * σ * Wh :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hσ0) hWh0
  have hgoal : K₃ * σ * Wh + K₂ * σ * Wh = (K₂ + K₃) * σ * Wh := by ring
  have c00 := ((hinc 0).1.trans hK₃σ).trans hK3le
  have c10 := ((hinc 1).1.trans hK₃σ).trans hK3le
  have c01 := (hinc 0).2
  simp only [ite_true, sub_zero] at c01
  have c01' := (c01.trans hK₃σ).trans hK3le
  have c11 := (hinc 1).2
  simp only [one_ne_zero, ite_false] at c11
  have c11' : |((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ₁ y 1) x -
        (∂[(1 : Fin 2)] fun y ↦ planarStreamVelocity (fun y ↦ ψ y - S.modeStream t y) y 1) x) -
      ((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ₁ y 1) z -
        (∂[(1 : Fin 2)] fun y ↦ planarStreamVelocity (fun y ↦ ψ y - S.modeStream t y) y 1)
          z)| ≤ (K₂ + K₃) * σ * Wh := by
    have e : ((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ₁ y 1) x -
          (∂[(1 : Fin 2)] fun y ↦ planarStreamVelocity (fun y ↦ ψ y - S.modeStream t y) y 1)
            x) -
        ((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ₁ y 1) z -
          (∂[(1 : Fin 2)] fun y ↦ planarStreamVelocity (fun y ↦ ψ y - S.modeStream t y) y 1)
            z) =
        (((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ₁ y 1) x -
          (∂[(1 : Fin 2)] fun y ↦ planarStreamVelocity (fun y ↦ ψ y - S.modeStream t y) y 1)
            x - c * m * x 1) -
        ((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ₁ y 1) z -
          (∂[(1 : Fin 2)] fun y ↦ planarStreamVelocity (fun y ↦ ψ y - S.modeStream t y) y 1)
            z - c * m * z 1)) + (c * m * x 1 - c * m * z 1) := by ring
    rw [e, ← hgoal]
    exact (abs_add_le _ _).trans (add_le_add (c11.trans hK₃σ) hcmx)
  have key : (K₂ + K₃) * σ * Wh =
      (K₂ + K₃) * σ * ‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    rw [hWh]; ring
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨c00.trans_eq key, c10.trans_eq key⟩,
    Fin.forall_fin_two.2 ⟨c01'.trans_eq key, c11'.trans_eq key⟩⟩

end Euler.BoundaryBlowup
