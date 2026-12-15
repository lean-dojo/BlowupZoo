/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankVorticity
public import PDE.LinearAlgebra.PointEvaluation
public import PDE.Spaces.Holder.On
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The finite-rank vorticity in the span of the modes

## Motivation

The finite-rank part `Ŵ₂` of the Euler split is a time integral of the modes against coefficients
that depend on the solution. Which norms of `Ŵ₂(t)` are bounded uniformly in time once its
coefficients, or finitely many of its point values, are bounded? This module proves the bounds
of Part I (6.92) that the comparisons of the Euler terms on `Ŵ₂` with their Boussinesq
counterparts use (step 4 of the Euler outline, questions `bb-steps` and `bb-euler`).

## The idea

The vorticity `ω̂₂(t) = ∑_m ∫₀ᵗ a_m(s) ω̂_m(t - s) ds` of the finite-rank part of a split lies in
the span `V` of the vorticities `ω̂_m(τ)`, `τ ≥ 0`, of the approximate space-time solutions, which
is finite-dimensional: it lies in the span of the finitely many spatial fields of a separated
representation. On a finite-dimensional space of functions finitely many point values determine
the function: for a set `U` there are finitely many functions `vᵢ ∈ V` and weights `cᵢ` on
finitely many points of `U` with `g = ∑ᵢ (∑ᵤ cᵢ(u) g(u)) vᵢ` on `U` for every `g ∈ V`. The formula
passes through the time integral. So the pointwise bound `|ω̂₂(t, y)| ≤ A |y|` of Part I (6.92)
at finitely many points controls every seminorm that is finite on `V`, uniformly in time, with a
constant that depends on the modes and not on the coefficients.

Two such seminorms are used by the inner estimates of 3D Euler (Part I, Sections 6.4.8 and
6.4.9): the `X₁` norm of `x₁ ω̂₂` (one order more vanishing than the weighted class
`‖w₂ ω̂₂‖_{X₁} < ∞`), and the `1/2`-Hölder seminorm on the closed upper half-plane. Both are finite
for each `ω̂_m(τ)`, which is `C⁴`, odd in `x₀`, vanishes to second order at the origin and is
supported in a fixed box. For the first, if `g` is such a function then `x₁ g` has vanishing jets
of order at most two at the origin and vanishes on the axis, so `|x₁ g(x)| ≲ x₀ |x|²` and
`‖∇(x₁ g)(x)‖ ≲ |x|²`, which the weights of `X₁` allow. For the second, a `C¹` function that
vanishes outside a disc is Lipschitz and bounded on the closed half-plane.

The same formula for every component of `Ŵ₂`, with the point values bounded by the coefficient
bounds and the time-integrated budgets of the modes, gives the regularity of (6.92): `Ŵ₂(t)` is
`C⁴`, its derivatives through order four are bounded on the closed upper half-plane and its
fourth derivative is Lipschitz there, with one constant for all times. Only the budgets of order
zero enter, at points off the axis: the derivatives fall on the fixed functions `vᵢ`, and the
bounds pass to the axis and to the wall by continuity.

## Main results

* `exists_duhamelSum_component_eq_sum`: the reproducing formula
  `Ŵ₂(t)_j(y) = ∑ᵢ (∑ᵤ cᵢ(u) Ŵ₂(t)_j(u)) vᵢ(y)` on a set `U`, with finitely many fixed functions
  `vᵢ` that inherit any property of the modes that is preserved by linear combinations (all data
  with the bundle, all components, all sets `U`, all coefficients continuous on `[0, t]`).
* `exists_duhamelSum_omega_le`: the uniform bounds `‖x₁ ω̂₂(t)‖_{X₁} ≤ C₁ A` and
  `|ω̂₂(t, y) - ω̂₂(t, z)| ≤ L A |y - z|^{1/2}` on the closed upper half-plane from
  `|ω̂₂(t, y)| ≤ A |y|` (all data with the bundle, all coefficients continuous on `[0, t]`; `C₁`
  and `L` exist and do not depend on the coefficients, on `t` or on `A`).
* `exists_duhamelSum_component_iteratedFDeriv_le`: for coefficients with `|a_m| ≤ A_m` on
  `[0, t]`, every component of `Ŵ₂(t)` is `C⁴`, its derivatives through order four are at most
  `∑_m A_m κ_m` on the closed upper half-plane and its fourth derivative is Lipschitz there with
  the same constant (all data with the bundle, all such coefficients; the `κ_m` exist and do not
  depend on the coefficients, on `t` or on the `A_m`).
* `SplitHistory.exists_finiteRankPart_omega_le`: the bounds of `exists_duhamelSum_omega_le` for
  the finite-rank part of a split history (all supported histories, all times of the horizon).
* `SplitHistory.exists_finiteRankPart_iteratedFDeriv_le`: Part I (6.92), `Ŵ₂(t)` is in `C^{4,1}`
  on the closed upper half-plane with one constant `K` for all times, under the bootstrap
  assumption (all profiles with `P.Spec`, all data and budgets with the bundle, all supported
  histories; `K` and the threshold exist and are chosen before `ν`, `δ`, the history and the
  time).
* `SplitHistory.IsSupportedHistory.isSupportedRescaledStream_finiteRankPart`: at a time with
  `E_{4,m} ≤ E_*`, on the closed upper half-plane `ω̂₂` is the difference of the even extensions of
  `ω` and `ω₁` across the wall, and this difference has the rescaled stream `φ - φ₁` and the
  support radius `S' = 2 S(t) + 2 L + 1` (all supported histories).
* `exists_sourceNorm_le_of_vanishing`: `‖D‖_{X₁} ≤ C ε` for `D` vanishing beyond a fixed radius
  with `|D(x)| ≤ ε x₀ |x|²` and `‖∇D(x)‖ ≤ ε |x|²` on the quadrant (all such functions).
* `exists_sourceNorm_height_mul_le`: `‖x₁ g‖_{X₁} < ∞` for `g` of class `C³`, odd, vanishing to
  second order at the origin and outside a disc on the closed upper half-plane (all such
  functions).
* `exists_holder_of_contDiff`: a `C¹` function vanishing outside a disc on the closed upper
  half-plane is `1/2`-Hölder there (all such functions).
* `VanishesToOrder.fderiv_eq_zero`, declared in the namespace of the Boussinesq library:
  second-order vanishing at the origin within the closed upper half-plane forces a zero
  derivative there (all functions differentiable at the origin).

`sourceNorm_sum_mul_le`, the `X₁` norm of a finite combination, is auxiliary.

## Relations

The reproducing formula on a finite-dimensional space is `Submodule.exists_eq_sum_eval` of
PDEAtlas. The separated representation is the field `separated` of `FiniteRankData.Spec`, and the
properties of the modes are the fields `regular`, `odd`, `even`, `vanishes` and `support` of
`SpaceTimeSpec`. The point values are bounded by `FiniteRankData.ofReal_abs_duhamelSum_le`
(`BoussinesqBlowup/Boundary/FiniteRank/Bounds.lean`) and the budgets
`SpaceTimeBounds.derivative_le` of order zero. Near the origin the weights of `X₁` are bounded by
`exists_decayWeight_le`, `exists_growWeight_le` and `exists_holder_sub_le`, and the Taylor bounds
of `x₁ g` are `abs_le_and_norm_fderiv_le_of_vanishing`
(`BoussinesqBlowup/Boundary/Analysis/EnergyContinuity.lean`). The coefficients of the split are
bounded by `exists_abs_coefficient_le` (`FiniteRankVorticity.lean`).
`SplitHistory.exists_finiteRankPart_omega_le` and
`SplitHistory.exists_finiteRankPart_iteratedFDeriv_le` are corollaries of
`exists_duhamelSum_omega_le` and `exists_duhamelSum_component_iteratedFDeriv_le`, for the
coefficients of a split history.

Later modules use the results as follows. With the pointwise bound of `ω̂₂` from
`finiteRankVorticityBound_of_certificates` (`FiniteRankVorticityBound.lean`),
`SplitHistory.exists_finiteRankPart_omega_le` and
`SplitHistory.IsSupportedHistory.isSupportedRescaledStream_finiteRankPart` enter
`exists_modeSourceComparison` (`ModeSourceComparison.lean`, the field `modeSource` of
`InnerComparisons`), `exists_perturbationVelocityHolderComparison`
(`PerturbationHolderComparison.lean`, the field `perturbationVelocityHolder`),
`exists_velocity_far_le` (`FarCouplingComparison.lean`, for the field `farXi`),
`exists_holderWeight_mul_abs_hessian_stream_sub_le` (`FarXiVelocity.lean`),
`SplitHistory.exists_finiteRankVelocityComparison` (`FiniteRankNonlocalVelocity.lean`) and
`exists_finiteRankVelocity_expansion` (`FiniteRankVelocity.lean`);
`exists_perturbationVelocity_increment` (`FiniteRankVelocityNear.lean`) uses the second alone.
`SplitHistory.exists_finiteRankPart_iteratedFDeriv_le` is used by
`exists_finiteRankVelocity_expansion`, `SplitHistory.exists_finiteRankPart_jet_le`
(`FiniteRankNearOrigin.lean`), `SplitHistory.exists_hasFarBounds_finiteRankPart`
(`FiniteRankLocalFar.lean`) and `SplitHistory.exists_tailStreamBounds_modeStream`
(`FiniteRankTailStream.lean`); these serve the field `finiteRank` of `InnerComparisons` and the
comparisons of the velocity terms on `Ŵ₂`. `VanishesToOrder.fderiv_eq_zero` is used in
`FiniteRankNearOrigin.lean` and `ModeRangeBounds.lean`. No other module uses the remaining
results.

## What stays open

The bundle `Certificates P D B` is a hypothesis, and so is `P.Spec` in the statements on
supported histories. The pointwise bound `|ω̂₂(t, y)| ≤ A |y|` is a hypothesis of
`exists_duhamelSum_omega_le` and of `SplitHistory.exists_finiteRankPart_omega_le`; under the
bootstrap assumption it follows from `P.Spec` and the bundle
(`finiteRankVorticityBound_of_certificates`). The constants are not computed: the functions `vᵢ`
and the points come from a basis of a finite-dimensional space, which is not explicit. The bounds
of the derivatives hold on the closed upper half-plane, not on the whole plane.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.92), Sections 6.4.8, 6.4.9.
-/

@[expose] public noncomputable section

open EuclideanSpace (norm_le_abs_add_abs_fin_two)
namespace Euler.BoundaryBlowup

open Set Filter MeasureTheory Asymptotics Boussinesq Boussinesq.BoundaryBlowup
open PDE.Hyperbolic.Transport
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

local notation "𝐑" => PDE.Common.coordinateReflection

/-! ### The `X₁` norm of a function vanishing to third order -/

/-- **The `X₁` norm of a function vanishing to third order**: for `R > 0` there is `C` such that
every `D` differentiable on the quadrant, vanishing there beyond the radius `R`, with
`|D(x)| ≤ ε x₀ |x|²` and `‖∇D(x)‖ ≤ ε |x|²` on the quadrant, has `‖D‖_{X₁} ≤ C ε`. It is the
criterion by which `x₁ g` is in `X₁` for a mode-like function `g`
(`exists_sourceNorm_height_mul_le`). Proof: on the disc the weights `φ₁` and `φ_{g,1}` are at most
a constant times `(x₀^{-1/2} + 1) |x|^{-5/2}`, which the factor `x₀ |x|²` absorbs, and the
weighted Hölder seminorm is bounded by `exists_holder_sub_le`. -/
theorem exists_sourceNorm_le_of_vanishing {R : ℝ} (hR : 0 < R) : ∃ C, 0 ≤ C ∧
    ∀ (D : ℝ^2 → ℝ) (ε : ℝ), 0 ≤ ε → DifferentiableOn ℝ D quadrant →
      (∀ x ∈ quadrant, R ≤ ‖x‖ → D x = 0) →
      (∀ x ∈ quadrant, |D x| ≤ ε * (x 0 * ‖x‖ ^ 2)) →
      (∀ x ∈ quadrant, ‖fderiv ℝ D x‖ ≤ ε * ‖x‖ ^ 2) →
      sourceNorm D ≤ ENNReal.ofReal (C * ε) := by
  obtain ⟨B₁, hB₁, h₁⟩ := exists_decayWeight_le 0 hR.le
  obtain ⟨B₂, hB₂, h₂⟩ := exists_growWeight_le 0 hR.le
  obtain ⟨C₃, hC₃, h₃⟩ := exists_holder_sub_le 0 hR
  set K := (B₁ + B₂) * (1 + R ^ (1 / 2 : ℝ)) + C₃ with hK
  have hR2 : 0 ≤ R ^ (1 / 2 : ℝ) := by positivity
  refine ⟨K, by positivity, fun D ε hε hD hfar hv hd ↦ ?_⟩
  -- a sup weight `ρ` that is `O((x₀^{-1/2} + 1) |x|^{-5/2})` on the disc: `|D| ρ` is bounded,
  -- because `|D| ≤ ε x₀ |x|²` on the disc and `D` vanishes beyond it
  have hsup : ∀ (ρ : ℝ^2 → ℝ) (B : ℝ), 0 ≤ B →
      (∀ x : ℝ^2, x ≠ 0 → ‖x‖ ≤ R →
        |ρ x| ≤ B * (|x 0| ^ (-(1 / 2 : ℝ)) + 1) * ‖x‖ ^ (-(5 / 2 : ℝ))) →
      (∀ x, 0 ≤ ρ x) → ∀ x ∈ quadrant, |D x| * ρ x ≤ ε * (B * (1 + R ^ (1 / 2 : ℝ))) := by
    intro ρ B hB hρ hρ0 x hx
    by_cases hxR : R ≤ ‖x‖
    · rw [hfar x hx hxR, abs_zero, zero_mul]; positivity
    push Not at hxR
    have hm := mul_abs_le_of_abs_le hB hx hxR.le (hρ x (ne_zero_of_mem_quadrant hx) hxR.le)
    rw [abs_of_nonneg (hρ0 x)] at hm
    calc |D x| * ρ x ≤ ε * (x 0 * ‖x‖ ^ 2) * ρ x :=
          mul_le_mul_of_nonneg_right (hv x hx) (hρ0 x)
      _ = ε * (x 0 * ‖x‖ ^ 2 * ρ x) := by ring
      _ ≤ ε * (B * (1 + R ^ (1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hm hε
  have hKB₁ : ε * (B₁ * (1 + R ^ (1 / 2 : ℝ))) ≤ K * ε := by
    have : 0 ≤ ε * (B₂ * (1 + R ^ (1 / 2 : ℝ))) := by positivity
    have : 0 ≤ C₃ * ε := by positivity
    rw [hK]; nlinarith
  have hKB₂ : ε * (B₂ * (1 + R ^ (1 / 2 : ℝ))) ≤ K * ε := by
    have : 0 ≤ ε * (B₁ * (1 + R ^ (1 / 2 : ℝ))) := by positivity
    have : 0 ≤ C₃ * ε := by positivity
    rw [hK]; nlinarith
  -- the two weighted sup norms and the weighted Hölder seminorm of `X₁`
  refine sourceNorm_le_ofReal (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx z hz ↦ ?_)
  · exact (hsup _ _ hB₁ h₁ decayWeight_zero_nonneg x hx).trans hKB₁
  · exact (hsup _ _ hB₂ h₂ growWeight_zero_nonneg x hx).trans hKB₂
  · have h := h₃ D ε hε hD hfar
      (fun y hy ↦ (hv y hy).trans (mul_le_mul_of_nonneg_left (apply_zero_mul_norm_sq_le y) hε))
      hd x hx z hz
    rw [abs_mul, abs_of_nonneg (show 0 ≤ holderGap 0 (x - z) from
      anisotropicWeight_nonneg (holderGapCoeff_pos 0) _)] at h
    refine h.trans ?_
    have : 0 ≤ (B₁ + B₂) * (1 + R ^ (1 / 2 : ℝ)) * ε := by positivity
    rw [hK]; nlinarith

/-! ### The derivative at the origin of a function vanishing to second order -/

/-- **Second-order vanishing gives a zero derivative at the origin**: a function differentiable at
the origin that is `O(|x|²)` there within the closed upper half-plane has `∇g(0) = 0`. The Taylor
bounds near the origin use it: here for `x₁ g`, and in `FiniteRankNearOrigin.lean` and
`ModeRangeBounds.lean`. Proof: along each ray `t ↦ t v`, `t ≥ 0`, in the closed upper half-plane
the one-sided derivative is both `∇g(0) v` and `0`; the rays through `(1, 0)` and `(0, 1)` give
all directions. -/
theorem _root_.Boussinesq.BoundaryBlowup.VanishesToOrder.fderiv_eq_zero {g : ℝ^2 → ℝ}
    (hv : VanishesToOrder 2 g) (hd : DifferentiableAt ℝ g 0) : fderiv ℝ g 0 = 0 := by
  have hg0 : g 0 = 0 := by
    have h : g =O[𝓝[{x : ℝ^2 | 0 ≤ x 1}] 0] fun x ↦ ‖x - 0‖ ^ 2 := by
      simp only [sub_zero]; exact hv
    exact h.eq_zero_of_norm_pow_within (by simp) (by norm_num)
  -- `∇g(0) v = 0` for every direction `v` of the closed upper half-plane: along the ray
  -- `t ↦ t v`, `t ≥ 0`, the one-sided derivative of `g` is `∇g(0) v` and, by the vanishing, `0`
  have hray : ∀ v : ℝ^2, 0 ≤ v 1 → fderiv ℝ g 0 v = 0 := by
    intro v hv1
    set γ : ℝ → ℝ^2 := fun t ↦ t • v with hγdef
    have hγ : HasDerivAt γ v 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hγ0 : γ 0 = 0 := by simp [hγdef]
    have h1 : HasDerivWithinAt (g ∘ γ) (fderiv ℝ g 0 v) (Ici 0) 0 := by
      have hd' : DifferentiableAt ℝ g (γ 0) := by rwa [hγ0]
      have := hd'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
      rw [hγ0] at this
      exact this.hasDerivWithinAt
    have htend : Tendsto γ (𝓝[Ici 0] 0) (𝓝[{x : ℝ^2 | 0 ≤ x 1}] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ ?_ ?_
      · have hc : Continuous γ := by simp only [hγdef]; fun_prop
        simpa [hγ0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        change 0 ≤ (t • v) 1
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact mul_nonneg ht hv1
    have hO : (g ∘ γ) =O[𝓝[Ici 0] 0] fun t ↦ ‖γ t‖ ^ 2 := hv.comp_tendsto htend
    have hsq : (fun t : ℝ ↦ ‖γ t‖ ^ 2) =o[𝓝[Ici 0] 0] fun t ↦ t - 0 := by
      have hpow : (fun t : ℝ ↦ t ^ 2) =o[𝓝 0] fun t ↦ t :=
        isLittleO_pow_id (by norm_num)
      have e : (fun t : ℝ ↦ ‖γ t‖ ^ 2) = fun t ↦ ‖v‖ ^ 2 * t ^ 2 := by
        funext t; simp only [hγdef, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      rw [e, show (fun t : ℝ ↦ t - 0) = fun t ↦ t by funext t; ring]
      exact (hpow.const_mul_left _).mono nhdsWithin_le_nhds
    have h2 : HasDerivWithinAt (g ∘ γ) 0 (Ici 0) 0 := by
      rw [hasDerivWithinAt_iff_isLittleO]
      have e : (fun t ↦ (g ∘ γ) t - (g ∘ γ) 0 - (t - 0) • (0 : ℝ)) = g ∘ γ := by
        funext t; simp [hγ0, hg0]
      rw [e]
      exact hO.trans_isLittleO hsq
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 h2
  -- the directions `(1, 0)` and `(0, 1)` span the plane
  ext v
  have hv' : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [hv', map_add, map_smul, map_smul, hray _ (by simp), hray _ (by simp)]
  simp

/-! ### One function of the span: the class of `x₁ g` and the Hölder bound -/

/-- **A mode-like function has finite `‖x₁ g‖_{X₁}`**: if `g` is `C³`, odd in `x₀` on the closed
upper half-plane, vanishes to second order at the origin and vanishes on the closed upper
half-plane outside the disc of radius `R`, then `‖x₁ g‖_{X₁} < ∞`. It gives the `X₁` bounds of the
functions `x₁ vᵢ` in `exists_duhamelSum_omega_le`. Proof: the function `x₁ g` is `C³` with
vanishing jets of order at most two at the origin and vanishes on the axis, so
`|x₁ g(x)| ≲ x₀ |x|²` and `‖∇(x₁ g)(x)‖ ≲ |x|²` (`abs_le_and_norm_fderiv_le_of_vanishing`), and
`exists_sourceNorm_le_of_vanishing` applies. -/
theorem exists_sourceNorm_height_mul_le {g : ℝ^2 → ℝ} (hg : ContDiff ℝ 3 g)
    (hodd : IsTangentiallyOdd g) (hv : VanishesToOrder 2 g) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → R ≤ ‖x‖ → g x = 0) :
    ∃ B, 0 ≤ B ∧ sourceNorm (fun x ↦ x 1 * g x) ≤ ENNReal.ofReal B := by
  set F : ℝ^2 → ℝ := fun x ↦ x 1 * g x with hFdef
  have hp : ContDiff ℝ 3 fun x : ℝ^2 ↦ x 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have hF : ContDiff ℝ 3 F := hp.mul hg
  have hg0 : g 0 = 0 := by
    have h : g =O[𝓝[{x : ℝ^2 | 0 ≤ x 1}] 0] fun x ↦ ‖x - 0‖ ^ 2 := by
      simp only [sub_zero]; exact hv
    exact h.eq_zero_of_norm_pow_within (by simp) (by norm_num)
  have hdg : fderiv ℝ g 0 = 0 :=
    VanishesToOrder.fderiv_eq_zero hv (hg.differentiable (by norm_num) 0)
  -- the jets of `F` at the origin
  have hjet : ∀ j < 3, iteratedFDeriv ℝ j F 0 = 0 := by
    intro j hj
    have hle := norm_iteratedFDeriv_mul_le (f := fun x : ℝ^2 ↦ x 1) (g := g) hp hg 0
      (n := j) (show ((j : ℕ) : WithTop ℕ∞) ≤ 3 by exact_mod_cast hj.le)
    have hterm : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun x : ℝ^2 ↦ x 1) 0‖ * ‖iteratedFDeriv ℝ (j - i) g 0‖ = 0 := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · have hji : j - i = 0 ∨ j - i = 1 := by
          have := Finset.mem_range.1 hi; omega
        rcases hji with h | h
        · rw [h, norm_iteratedFDeriv_zero, hg0]; simp
        · rw [h, norm_iteratedFDeriv_one, hdg]; simp
    rw [Finset.sum_eq_zero hterm] at hle
    exact norm_le_zero_iff.1 hle
  -- the axis
  have haxis : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → F y = 0 := fun y hy0 hy1 ↦ by
    simp [hFdef, eq_zero_of_apply_zero_eq_zero hodd hy1 hy0]
  -- the third derivative on the disc
  obtain ⟨δ, hδ⟩ := (isCompact_closedBall (0 : ℝ^2) R).exists_bound_of_continuousOn
    (hF.continuous_iteratedFDeriv (m := 3) (by norm_num)).continuousOn
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 (Metric.mem_closedBall_self hR.le))
  -- beyond the disc `F` vanishes near every point of the quadrant
  have hfar : ∀ x ∈ quadrant, R < ‖x‖ → F =ᶠ[𝓝 x] fun _ ↦ 0 := by
    intro x hx hxR
    have hopen : IsOpen {y : ℝ^2 | 0 < y 1 ∧ R < ‖y‖} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).and
        (isOpen_lt continuous_const continuous_norm)
    filter_upwards [hopen.mem_nhds ⟨hx.2, hxR⟩] with y hy
    simp [hFdef, hsupp y hy.1.le hy.2.le]
  -- the Taylor bounds of `F` on the quadrant: inside the disc from the vanishing jets and the
  -- vanishing on the axis, beyond the disc `F = 0`
  have hbound : ∀ x ∈ quadrant, |F x| ≤ δ * (x 0 * ‖x‖ ^ 2) ∧ ‖fderiv ℝ F x‖ ≤ δ * ‖x‖ ^ 2 := by
    intro x hx
    by_cases hxR : ‖x‖ ≤ R
    · exact abs_le_and_norm_fderiv_le_of_vanishing hF hjet haxis
        (fun z _ _ hzR ↦ hδ z (mem_closedBall_zero_iff.2 hzR)) hx hxR
    push Not at hxR
    have hev := hfar x hx hxR
    rw [hev.self_of_nhds, hev.fderiv_eq, fderiv_const_apply]
    have : 0 ≤ δ * (x 0 * ‖x‖ ^ 2) := mul_nonneg hδ0 (mul_nonneg hx.1.le (by positivity))
    refine ⟨by simpa using this, by simpa using mul_nonneg hδ0 (sq_nonneg ‖x‖)⟩
  obtain ⟨C, hC, hX⟩ := exists_sourceNorm_le_of_vanishing hR
  exact ⟨C * δ, by positivity, hX F δ hδ0 (hF.differentiable (by norm_num)).differentiableOn
    (fun x hx hxR ↦ by simp [hFdef, hsupp x hx.2.le hxR])
    (fun x hx ↦ (hbound x hx).1) (fun x hx ↦ (hbound x hx).2)⟩

/-- **A `C¹` function vanishing outside a disc on the closed upper half-plane is `1/2`-Hölder
there.** It gives the Hölder constants of the functions `vᵢ` in `exists_duhamelSum_omega_le`.
Proof: its gradient vanishes on the closed half-plane outside the disc (on the open half-plane
the function vanishes nearby, on the boundary by continuity), so it is Lipschitz on the convex
closed half-plane, and it is bounded. -/
theorem exists_holder_of_contDiff {g : ℝ^2 → ℝ} (hg : ContDiff ℝ 1 g) {R : ℝ}
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → R ≤ ‖x‖ → g x = 0) :
    ∃ L, 0 ≤ L ∧ ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |g y - g z| ≤ L * ‖y - z‖ ^ (1 / 2 : ℝ) := by
  set H := {y : ℝ^2 | 0 ≤ y 1} with hH
  have hdc : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  obtain ⟨Λ, hΛ⟩ := (isCompact_closedBall (0 : ℝ^2) R).exists_bound_of_continuousOn
    hdc.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ^2) R).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  -- the gradient is bounded on the open half-plane: inside the disc by `Λ`, and it vanishes
  -- beyond the disc
  have hΛ' : ∀ w : ℝ^2, 0 < w 1 → ‖fderiv ℝ g w‖ ≤ max Λ 0 := by
    intro w hw
    by_cases hwR : ‖w‖ ≤ R
    · exact (hΛ w (mem_closedBall_zero_iff.2 hwR)).trans (le_max_left _ _)
    push Not at hwR
    have hopen : IsOpen {y : ℝ^2 | 0 < y 1 ∧ R < ‖y‖} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).and
        (isOpen_lt continuous_const continuous_norm)
    have hev : g =ᶠ[𝓝 w] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds ⟨hw, hwR⟩] with y hy
      exact hsupp y hy.1.le hy.2.le
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    exact le_max_right _ _
  -- the bound passes to the closed half-plane by continuity
  have hΛH : ∀ y ∈ H, ‖fderiv ℝ g y‖ ≤ max Λ 0 := fun y hy ↦
    le_of_forall_upper (F := fun w ↦ ‖fderiv ℝ g w‖) (hdc.norm.continuousOn) hy
      continuousAt_const hΛ'
  have hBH : ∀ y ∈ H, ‖g y‖ ≤ max B 0 := by
    intro y hy
    by_cases hyR : ‖y‖ ≤ R
    · exact (hB y (mem_closedBall_zero_iff.2 hyR)).trans (le_max_left _ _)
    push Not at hyR
    rw [hsupp y hy hyR.le, norm_zero]
    exact le_max_right _ _
  -- `g` is Lipschitz on the convex closed half-plane and bounded there, hence `1/2`-Hölder
  have hconv : Convex ℝ H := convex_halfSpace_ge
    (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.isLinear 0
  have hlip : LipschitzOnWith (Real.toNNReal (max Λ 0)) g H :=
    hconv.lipschitzOnWith_of_nnNorm_fderiv_le (fun y _ ↦ hg.differentiable (by norm_num) y)
      fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
        exact hΛH y hy
  have hhol := LipschitzOnWith.holderOnWith_of_norm_le hlip (C := Real.toNNReal (max B 0))
    (fun y hy ↦ by rw [Real.coe_toNNReal _ (le_max_right _ _)]; exact hBH y hy)
    (r := 1 / 2) (by norm_num)
  set K : ℝ≥0 := (2 * Real.toNNReal (max B 0)) ^ ((1 - (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ) *
    Real.toNNReal (max Λ 0) ^ ((1 / 2 : ℝ≥0) : ℝ) with hK
  refine ⟨K, K.val_nonneg, fun y z hy hz ↦ ?_⟩
  have h := hhol.dist_le hy hz
  rw [Real.dist_eq, dist_eq_norm] at h
  simpa using h

/-! ### The uniform bounds -/

/-- **The `X₁` norm of a finite combination**: `‖∑ᵢ βᵢ fᵢ‖_{X₁} ≤ ∑ᵢ |βᵢ| Bᵢ` when
`‖fᵢ‖_{X₁} ≤ Bᵢ`. -/
theorem sourceNorm_sum_mul_le {ι : Type*} (s : Finset ι) (β : ι → ℝ) (f : ι → ℝ^2 → ℝ)
    {B : ι → ℝ} (hB : ∀ i ∈ s, 0 ≤ B i) (hf : ∀ i ∈ s, sourceNorm (f i) ≤ ENNReal.ofReal (B i)) :
    sourceNorm (fun x ↦ ∑ i ∈ s, β i * f i x) ≤ ENNReal.ofReal (∑ i ∈ s, |β i| * B i) := by
  have he : (fun x ↦ ∑ i ∈ s, β i * f i x) = ∑ i ∈ s, β i • f i := by
    funext x; simp [Finset.sum_apply]
  have hmode : ∀ n : Fin 3, n.val ≤ 2 → modeNorm n 0 (∑ i ∈ s, β i • f i) ≤
      ENNReal.ofReal (∑ i ∈ s, |β i| * B i) := by
    intro n _
    refine (modeNorm_sum_le s _ n 0).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ mul_nonneg (abs_nonneg _) (hB i hi)]
    refine Finset.sum_le_sum fun i hi ↦ (modeNorm_smul_le n 0 (β i) (f i)).trans ?_
    rw [ENNReal.ofReal_mul (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
    refine mul_le_mul' le_rfl ?_
    have h := hf i hi
    rw [sourceNorm_eq_modeNorm] at h
    fin_cases n
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans h
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans h
    · exact (le_max_right _ _).trans h
  rw [he, sourceNorm_eq_modeNorm]
  exact max_le (max_le (hmode 0 (by norm_num)) (hmode 1 (by norm_num))) (hmode 2 (by norm_num))

/-- The integral of `a` against a finite combination of point values. -/
private theorem integral_mul_sum_eq {ι : Type*} {a : ℝ → ℝ} {f : ℝ → ι → ℝ} {t : ℝ}
    (s : Finset ι) (w : ι → ℝ)
    (hint : ∀ u ∈ s, IntervalIntegrable (fun r ↦ a r * f r u) volume 0 t) :
    ∫ r in 0..t, a r * ∑ u ∈ s, w u * f r u = ∑ u ∈ s, w u * ∫ r in 0..t, a r * f r u := by
  calc ∫ r in 0..t, a r * ∑ u ∈ s, w u * f r u
      = ∫ r in 0..t, ∑ u ∈ s, w u * (a r * f r u) := by
        congr 1; funext r; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by ring
    _ = ∑ u ∈ s, ∫ r in 0..t, w u * (a r * f r u) :=
        intervalIntegral.integral_finsetSum fun u hu ↦ (hint u hu).const_mul _
    _ = ∑ u ∈ s, w u * ∫ r in 0..t, a r * f r u :=
        Finset.sum_congr rfl fun u _ ↦ intervalIntegral.integral_const_mul _ _

/-- **The finite-rank part is reproduced from finitely many of its point values**: for a component
`j`, a set `U` and a property `Pr` of functions that holds for `0`, is preserved by sums and scalar
multiples and holds for every component `(F̂_m(τ))_j`, `τ ≥ 0`, of the approximate space-time
solutions, there are finitely many functions `vᵢ` with `Pr` and finitely supported weights `cᵢ` on
`U` such that, for coefficients `a` continuous on `[0, t]`, the Duhamel sum satisfies
`Ŵ₂(t)_j(y) = ∑ᵢ (∑ᵤ cᵢ(u) Ŵ₂(t)_j(u)) vᵢ(y)` at every `y ∈ U`. It turns bounds of finitely many
point values of `Ŵ₂(t)` into bounds of every seminorm that is finite on the `vᵢ`, uniformly in
time. Proof: the components `(F̂_m(τ))_j` span a finite-dimensional space (inside the span of the
spatial fields of a separated representation), which `Submodule.exists_eq_sum_eval` reproduces
from point values; `Ŵ₂(t)_j` is a pointwise integral of elements of that space, so the formula
passes through the integrals. -/
theorem exists_duhamelSum_component_eq_sum {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (C : Certificates P D B) (j : Fin 3) (U : Set (ℝ^2))
    (Pr : (ℝ^2 → ℝ) → Prop) (h0 : Pr 0) (hadd : ∀ f g, Pr f → Pr g → Pr (f + g))
    (hsmul : ∀ (r : ℝ) f, Pr f → Pr (r • f))
    (hmode : ∀ m τ, 0 ≤ τ → Pr ((D.solution m τ).component j)) :
    ∃ (n : ℕ) (v : Fin n → ℝ^2 → ℝ) (c : Fin n → U →₀ ℝ), (∀ i, Pr (v i)) ∧
      ∀ (a : D.Mode → ℝ → ℝ) (t : ℝ), 0 ≤ t → (∀ m, ContinuousOn (a m) (Icc 0 t)) →
        ∀ y ∈ U, (D.duhamelSum a t).component j y =
          ∑ i, ((c i).sum fun u r ↦ r * (D.duhamelSum a t).component j u) * v i y := by
  obtain ⟨R, -, -, -, -⟩ := C.separated.exists_separated
  -- the span of the modes is finite-dimensional
  set V : Submodule ℝ (ℝ^2 → ℝ) := Submodule.span ℝ
    (Set.range fun p : D.Mode × {τ : ℝ // 0 ≤ τ} ↦ (D.solution p.1 p.2).component j) with hV
  set W : Submodule ℝ (ℝ^2 → ℝ) := Submodule.span ℝ
    (Set.range fun p : Σ m, Fin (R.size m) ↦ (R.field p.1 p.2).component j) with hW
  have hsol : ∀ m τ, (D.solution m τ).component j =
      ∑ k, R.coeff m k τ • (R.field m k).component j := by
    intro m τ
    rw [R.solution_eq m τ, PerturbationState.sum_component]
    exact Finset.sum_congr rfl fun k _ ↦ PerturbationState.smul_component _ _ j
  have hVW : V ≤ W := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨m, τ⟩, rfl⟩
    change (D.solution m τ).component j ∈ W
    rw [hsol]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, k⟩, rfl⟩)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le hVW
  -- the reproducing formula on `U` for the functions of the span; they all have the property `Pr`
  obtain ⟨n, v, c, hvV, hrep⟩ := Submodule.exists_eq_sum_eval V U
  have hprop : ∀ g ∈ V, Pr g := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg => obtain ⟨⟨m, τ⟩, rfl⟩ := hg; exact hmode m τ τ.property
    | zero => exact h0
    | add f g _ _ hf hg => exact hadd f g hf hg
    | smul r g _ hg => exact hsmul r g hg
  refine ⟨n, v, c, fun i ↦ hprop _ (hvV i), fun a t ht hc y hy ↦ ?_⟩
  -- the reproducing formula passes to the Duhamel sum
  have hint : ∀ m x, IntervalIntegrable (fun s ↦ a m s * (D.solution m (t - s)).component j x)
      volume 0 t := by
    intro m x
    have hk : ∀ k, IntervalIntegrable (fun s ↦ a m s * R.coeff m k (t - s) *
        (R.field m k).component j x) volume 0 t := fun k ↦
      (FiniteRankData.intervalIntegrable_mul_kernel ht (R.aestronglyMeasurable_coeff m k t)
        (R.bounded_coeff m k t) (hc m)).mul_const _
    have hsumk := IntervalIntegrable.sum (Finset.univ : Finset (Fin (R.size m))) fun k _ ↦ hk k
    refine hsumk.congr fun s _ ↦ ?_
    simp only [Finset.sum_apply, hsol m (t - s), Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  set E : Fin n → (ℝ^2 → ℝ) → ℝ := fun i g ↦ (c i).sum fun u r ↦ r * g u with hE
  have hEsum : ∀ i (f : D.Mode → ℝ^2 → ℝ), E i (fun u ↦ ∑ m, f m u) = ∑ m, E i (f m) := by
    intro i f
    simp only [hE, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_comm
  set G := (D.duhamelSum a t).component j with hGdef
  have hGeq : ∀ x, G x = ∑ m, ∫ s in 0..t, a m s * (D.solution m (t - s)).component j x := by
    intro x
    rw [hGdef, FiniteRankData.duhamelSum, PerturbationState.sum_component, Finset.sum_apply]
    exact Finset.sum_congr rfl fun m _ ↦ duhamel_component _ _ t j x
  -- one mode: the formula holds for every integrand `(F̂_m(t - s))_j`, and the point values and
  -- the finite sums commute with the time integral
  have hmodeU : ∀ m, (∫ s in 0..t, a m s * (D.solution m (t - s)).component j y) =
      ∑ i, E i (fun u ↦ ∫ s in 0..t, a m s * (D.solution m (t - s)).component j u) * v i y := by
    intro m
    have hmem : ∀ s ∈ Set.uIcc 0 t, (D.solution m (t - s)).component j ∈ V := by
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      exact Submodule.subset_span ⟨⟨m, ⟨t - s, by linarith [hs.2]⟩⟩, rfl⟩
    have hEint : ∀ i, IntervalIntegrable
        (fun s ↦ a m s * E i ((D.solution m (t - s)).component j)) volume 0 t := by
      intro i
      simp only [hE, Finsupp.sum, Finset.mul_sum]
      refine (IntervalIntegrable.sum (c i).support fun (u : U) _ ↦
        (hint m (u : ℝ^2)).const_mul (c i u)).congr fun s _ ↦ ?_
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    have hEI : ∀ i, (∫ s in 0..t, a m s * E i ((D.solution m (t - s)).component j)) =
        E i (fun u ↦ ∫ s in 0..t, a m s * (D.solution m (t - s)).component j u) := by
      intro i
      simp only [hE, Finsupp.sum]
      exact integral_mul_sum_eq (f := fun s (u : U) ↦ (D.solution m (t - s)).component j u)
        (c i).support (c i) fun u _ ↦ hint m u
    calc (∫ s in 0..t, a m s * (D.solution m (t - s)).component j y)
        = ∫ s in 0..t, a m s * ∑ i, E i ((D.solution m (t - s)).component j) * v i y :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [← hrep _ (hmem s hs) y hy]
      _ = ∫ s in 0..t, ∑ i, a m s * E i ((D.solution m (t - s)).component j) * v i y := by
          congr 1; funext s; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i, ∫ s in 0..t, a m s * E i ((D.solution m (t - s)).component j) * v i y :=
          intervalIntegral.integral_finsetSum fun i _ ↦ (hEint i).mul_const _
      _ = ∑ i, E i (fun u ↦ ∫ s in 0..t, a m s * (D.solution m (t - s)).component j u) *
            v i y :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [intervalIntegral.integral_mul_const, hEI i]
  -- the sum over the modes
  change G y = ∑ i, E i G * v i y
  rw [hGeq y, Finset.sum_congr rfl fun m _ ↦ hmodeU m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul,
    ← hEsum i (fun m u ↦ ∫ s in 0..t, a m s * (D.solution m (t - s)).component j u),
    show (fun u ↦ ∑ m, ∫ s in 0..t, a m s * (D.solution m (t - s)).component j u) = G from
      funext fun u ↦ (hGeq u).symm]

/-- **The uniform bounds of the finite-rank vorticity**: from the certificate bundle there are
`C₁, L ≥ 0` such that for coefficients `a` continuous on `[0, t]` whose Duhamel sum
`ω̂₂(t) = ∑_m ∫₀ᵗ a_m(s) ω̂_m(t - s) ds` satisfies `|ω̂₂(t, y)| ≤ A |y|` on the open upper
half-plane, `‖x₁ ω̂₂(t)‖_{X₁} ≤ C₁ A` and `|ω̂₂(t, y) - ω̂₂(t, z)| ≤ L A |y - z|^{1/2}` on the
closed upper half-plane. The comparison of the main source `Ω(ω̂₂)` with `ω̂₂` uses the first bound
and the two-point comparisons of the velocities of `ω̂₂` use the second, through
`SplitHistory.exists_finiteRankPart_omega_le`. Proof: on the closed half-plane
`ω̂₂(t) = ∑ᵢ (∑ᵤ cᵢ(u) ω̂₂(t, u)) vᵢ` (`exists_duhamelSum_component_eq_sum`). Each `vᵢ` is `C³`,
odd, vanishes to second order at the origin and outside a disc, so `‖x₁ vᵢ‖_{X₁}` and its Hölder
constant are finite, and the coefficients are at most `A ∑ᵤ |cᵢ(u)| |u|`. -/
theorem exists_duhamelSum_omega_le {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (C : Certificates P D B) :
    ∃ C₁ L : ℝ, 0 ≤ C₁ ∧ 0 ≤ L ∧ ∀ (a : D.Mode → ℝ → ℝ) (t A : ℝ), 0 ≤ t →
      (∀ m, ContinuousOn (a m) (Icc 0 t)) →
      (∀ y : ℝ^2, 0 < y 1 → |(D.duhamelSum a t).omega y| ≤ A * ‖y‖) →
      sourceNorm (fun x ↦ x 1 * (D.duhamelSum a t).omega x) ≤ ENNReal.ofReal (C₁ * A) ∧
      ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
        |(D.duhamelSum a t).omega y - (D.duhamelSum a t).omega z| ≤
          L * A * ‖y - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨R, -, -, -, -⟩ := C.separated.exists_separated
  have hST := C.spaceTime
  set H := {y : ℝ^2 | 0 ≤ y 1} with hH
  set ρ := 2 * max B.spaceTime.support 0 + 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  -- the properties of the modes that the functions `vᵢ` keep: `C³`, odd in `x₀`, vanishing to
  -- second order at the origin and beyond the radius `ρ` on the closed upper half-plane
  set Pr : (ℝ^2 → ℝ) → Prop := fun g ↦ ContDiff ℝ 3 g ∧ IsTangentiallyOdd g ∧
    VanishesToOrder 2 g ∧ ∀ x : ℝ^2, 0 ≤ x 1 → ρ ≤ ‖x‖ → g x = 0 with hPr
  obtain ⟨n, v, c, hvP, hrep⟩ := exists_duhamelSum_component_eq_sum C 0 H Pr
    ⟨contDiff_const, fun x _ ↦ by simp, Asymptotics.isBigO_zero _ _, fun x _ _ ↦ rfl⟩
    (fun f g hf hg ↦ ⟨hf.1.add hg.1, fun x hx ↦ by
        simp only [Pi.add_apply, hf.2.1 x hx, hg.2.1 x hx]; ring,
      VanishesToOrder.add hf.2.2.1 hg.2.2.1, fun x hx hxρ ↦ by
        simp [hf.2.2.2 x hx hxρ, hg.2.2.2 x hx hxρ]⟩)
    (fun r g hg ↦ ⟨hg.1.const_smul r, fun x hx ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, hg.2.1 x hx]; ring,
      VanishesToOrder.const_mul r hg.2.2.1, fun x hx hxρ ↦ by simp [hg.2.2.2 x hx hxρ]⟩)
    (fun m τ hτ ↦ by
      refine ⟨(hST.regular m τ 0 hτ).1.of_le (by norm_num), (hST.odd m τ hτ).1,
        hST.vanishes m τ 0 hτ, fun x hx hxρ ↦ hST.support.2 m τ 0 x hτ hx ?_⟩
      have h1 := norm_le_abs_add_abs_fin_two x
      have h2 := le_max_left B.spaceTime.support 0
      by_contra hcon
      push Not at hcon
      rw [abs_of_nonneg hx] at h1
      linarith [hcon.1, hcon.2])
  -- the class bound and the Hölder constant of each `vᵢ`
  have hB : ∀ i, ∃ Bᵢ, 0 ≤ Bᵢ ∧ sourceNorm (fun x ↦ x 1 * v i x) ≤ ENNReal.ofReal Bᵢ := fun i ↦
    have h := hvP i
    exists_sourceNorm_height_mul_le h.1 h.2.1 h.2.2.1 hρ0 h.2.2.2
  have hL : ∀ i, ∃ Lᵢ, 0 ≤ Lᵢ ∧ ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |v i y - v i z| ≤ Lᵢ * ‖y - z‖ ^ (1 / 2 : ℝ) := fun i ↦
    have h := hvP i
    exists_holder_of_contDiff (h.1.of_le (by norm_num)) h.2.2.2
  choose Bv hBv0 hBv using hB
  choose Lv hLv0 hLv using hL
  set κ : Fin n → ℝ := fun i ↦ (c i).sum fun u r ↦ |r| * ‖(u : ℝ^2)‖ with hκ
  have hκ0 : ∀ i, 0 ≤ κ i := fun i ↦ Finset.sum_nonneg fun u _ ↦ by positivity
  refine ⟨∑ i, κ i * Bv i, ∑ i, κ i * Lv i,
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hκ0 i) (hBv0 i),
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hκ0 i) (hLv0 i), fun a t A ht hc hA ↦ ?_⟩
  set G := (D.duhamelSum a t).omega with hGdef
  have hGc : Continuous G := R.continuous_duhamelSum_omega ht hc
  have hA0 : 0 ≤ A := by
    have h := hA (EuclideanSpace.single 1 1) (by simp)
    rw [PiLp.norm_single, norm_one, mul_one] at h
    exact (abs_nonneg _).trans h
  -- the bound `|ω̂₂(t, u)| ≤ A |u|` passes to the closed half-plane by continuity
  have hGH : ∀ u ∈ H, |G u| ≤ A * ‖u‖ := fun u hu ↦
    le_of_forall_upper (F := fun w ↦ |G w|) hGc.abs.continuousOn hu
      (continuous_const.mul continuous_norm).continuousAt hA
  set E : Fin n → (ℝ^2 → ℝ) → ℝ := fun i g ↦ (c i).sum fun u r ↦ r * g u with hE
  have hGrep : ∀ y ∈ H, G y = ∑ i, E i G * v i y := fun y hy ↦ hrep a t ht hc y hy
  -- the coefficients
  have hEG : ∀ i, |E i G| ≤ A * κ i := by
    intro i
    simp only [hE, hκ, Finsupp.sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
    rw [abs_mul]
    calc |c i u| * |G u| ≤ |c i u| * (A * ‖(u : ℝ^2)‖) :=
          mul_le_mul_of_nonneg_left (hGH u u.property) (abs_nonneg _)
      _ = A * (|c i u| * ‖(u : ℝ^2)‖) := by ring
  refine ⟨?_, fun y z hy hz ↦ ?_⟩
  -- the `X₁` norm of `x₁ ω̂₂(t)`, then the Hölder bound
  · have hq : EqOn (fun x ↦ x 1 * G x) (fun x ↦ ∑ i, E i G * (x 1 * v i x)) quadrant := by
      intro x hx
      simp only
      rw [hGrep x hx.2.le, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [sourceNorm_congr hq]
    refine (sourceNorm_sum_mul_le _ _ _ (fun i _ ↦ hBv0 i) fun i _ ↦ hBv i).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc |E i G| * Bv i ≤ A * κ i * Bv i := mul_le_mul_of_nonneg_right (hEG i) (hBv0 i)
      _ = κ i * Bv i * A := by ring
  · rw [hGrep y hy, hGrep z hz, ← Finset.sum_sub_distrib]
    have hs : 0 ≤ ‖y - z‖ ^ (1 / 2 : ℝ) := by positivity
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_sub, abs_mul]
    calc |E i G| * |v i y - v i z| ≤ (A * κ i) * (Lv i * ‖y - z‖ ^ (1 / 2 : ℝ)) :=
          mul_le_mul (hEG i) (hLv i y z hy hz) (abs_nonneg _) (mul_nonneg hA0 (hκ0 i))
      _ = κ i * Lv i * A * ‖y - z‖ ^ (1 / 2 : ℝ) := by ring

/-- The components of the modes keep their absolute values under the reflection `x₀ ↦ -x₀` of the
closed upper half-plane: `ω̂`, `η̂` are odd and `ξ̂` is even in `x₀`. -/
private theorem abs_solution_component_reflection {P : FrozenProfile} {D : FiniteRankData}
    {s : ℝ} {b : SpaceTimeBudget D} (hST : SpaceTimeCertificates P D s b) (m : D.Mode) {τ : ℝ}
    (hτ : 0 ≤ τ) (j : Fin 3) {x : ℝ^2} (hx : 0 ≤ x 1) :
    |(D.solution m τ).component j (PDE.Common.coordinateReflection 0 x)| =
      |(D.solution m τ).component j x| := by
  fin_cases j
  · simp [(hST.odd m τ hτ).1 x hx]
  · simp [(hST.odd m τ hτ).2 x hx]
  · simp [(hST.even m τ hτ).1 x hx]

/-- Every point of the closed upper half-plane is a limit of points with `x₁ > 0` and `x₀ ≠ 0`. -/
private theorem mem_closure_offAxis {x : ℝ^2} (hx : 0 ≤ x 1) :
    x ∈ closure {y : ℝ^2 | 0 < y 1 ∧ y 0 ≠ 0} := by
  set w : ℝ^2 := if x 0 = 0 then EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    else EuclideanSpace.single 1 1 with hw
  have hlim : Tendsto (fun s : ℝ ↦ x + s • w) (𝓝[>] 0) (𝓝 x) := by
    have h : Tendsto (fun s : ℝ ↦ x + s • w) (𝓝 0) (𝓝 (x + (0 : ℝ) • w)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  by_cases h0 : x 0 = 0
  · simp only [hw, h0, ite_true, smul_add, PiLp.add_apply, PiLp.smul_apply, ne_eq, one_ne_zero,
      zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, PiLp.single_eq_same, smul_eq_mul,
      mul_zero, mul_one, zero_add, add_zero]
    exact ⟨by linarith, hs.ne'⟩
  · simp only [hw, h0, ite_false, PiLp.add_apply, PiLp.smul_apply, ne_eq, zero_ne_one,
      not_false_eq_true, PiLp.single_eq_of_ne, PiLp.single_eq_same, smul_eq_mul, mul_zero,
      mul_one, add_zero]
    exact ⟨by linarith, trivial⟩

/-- **The point values of `Ŵ₂(t)_j` off the axis**: for coefficients `|a_m| ≤ A_m` on `[0, t]`,
`|Ŵ₂(t)_j(u)|` is at most `∑_m A_m (b_m(u) + b_m(σu))`, with the zeroth-order budgets `b_m` of the
modes at `u` and at its reflection `σu` in the quadrant. -/
private theorem abs_duhamelSum_component_le_offAxis {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (C : Certificates P D B) (j : Fin 3) {a : D.Mode → ℝ → ℝ} {t : ℝ}
    {A : D.Mode → ℝ} (ht : 0 ≤ t) (hA : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ A m) {u : ℝ^2}
    (hu : 0 < u 1 ∧ u 0 ≠ 0) :
    |(D.duhamelSum a t).component j u| ≤ ∑ m, A m * (B.spaceTime.derivative m j 0 u +
      B.spaceTime.derivative m j 0 (PDE.Common.coordinateReflection 0 u)) := by
  have hST := C.spaceTime
  have hA0 : ∀ m, 0 ≤ A m := fun m ↦ (abs_nonneg _).trans (hA m 0 ⟨le_rfl, ht⟩)
  have hbd0 : ∀ m, 0 ≤ B.spaceTime.derivative m j 0 u +
      B.spaceTime.derivative m j 0 (PDE.Common.coordinateReflection 0 u) := fun m ↦
    add_nonneg (hST.derivative_nonneg m j 0 u) (hST.derivative_nonneg m j 0 _)
  have h := FiniteRankData.ofReal_abs_duhamelSum_le ht hA j u
  have h2 : ∑ m, ENNReal.ofReal (A m) *
      ∫⁻ τ in Ioi 0, ENNReal.ofReal |(D.solution m τ).component j u| ≤
        ENNReal.ofReal (∑ m, A m * (B.spaceTime.derivative m j 0 u +
          B.spaceTime.derivative m j 0 (PDE.Common.coordinateReflection 0 u))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ mul_nonneg (hA0 m) (hbd0 m)]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [ENNReal.ofReal_mul (hA0 m)]
    refine mul_le_mul' le_rfl ?_
    have hle : ∀ w ∈ quadrant, ∫⁻ τ in Ioi 0, ENNReal.ofReal |(D.solution m τ).component j w| ≤
        ENNReal.ofReal (B.spaceTime.derivative m j 0 w) := fun w hw ↦
      (lintegral_mono fun τ ↦ by
        rw [show ((0 : Fin 3) : ℕ) = 0 from rfl, ← ofReal_norm, norm_iteratedFDeriv_zero,
          Real.norm_eq_abs]).trans (hST.derivative_le m j 0 w hw)
    have h0 := hST.derivative_nonneg m j 0 u
    have h1 := hST.derivative_nonneg m j 0 (PDE.Common.coordinateReflection 0 u)
    rcases lt_or_gt_of_ne hu.2 with hneg | hpos
    · -- reflect into the quadrant
      have hσ : PDE.Common.coordinateReflection 0 u ∈ quadrant := by
        refine ⟨?_, ?_⟩
        · rw [PDE.Common.coordinateReflection_apply_same]; linarith
        · rw [PDE.Common.coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide)]
          exact hu.1
      have e : ∫⁻ τ in Ioi 0, ENNReal.ofReal |(D.solution m τ).component j u| =
          ∫⁻ τ in Ioi 0, ENNReal.ofReal
            |(D.solution m τ).component j (PDE.Common.coordinateReflection 0 u)| :=
        setLIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by
          rw [abs_solution_component_reflection hST m hτ.le j hu.1.le]
      rw [e]
      exact (hle _ hσ).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · exact (hle u ⟨hpos, hu.1⟩).trans (ENNReal.ofReal_le_ofReal (by linarith))
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun m _ ↦
    mul_nonneg (hA0 m) (hbd0 m))).1 (h.trans h2)

/-- **Bounds off the axis pass to the closed upper half-plane**: for a `C⁴` function, bounds of
the derivatives through order four and a Lipschitz bound of the fourth derivative on
`{y₁ > 0, y₀ ≠ 0}` hold on `{y₁ ≥ 0}`, by continuity. -/
private theorem iteratedFDeriv_bounds_of_offAxis {G : ℝ^2 → ℝ} (hG : ContDiff ℝ 4 G) {Kt : ℝ}
    (hU : (∀ k ≤ 4, ∀ x ∈ {y : ℝ^2 | 0 < y 1 ∧ y 0 ≠ 0}, ‖iteratedFDeriv ℝ k G x‖ ≤ Kt) ∧
      ∀ x ∈ {y : ℝ^2 | 0 < y 1 ∧ y 0 ≠ 0}, ∀ y ∈ {y : ℝ^2 | 0 < y 1 ∧ y 0 ≠ 0},
        ‖iteratedFDeriv ℝ 4 G x - iteratedFDeriv ℝ 4 G y‖ ≤ Kt * ‖x - y‖) :
    (∀ k ≤ 4, ∀ x : ℝ^2, 0 ≤ x 1 → ‖iteratedFDeriv ℝ k G x‖ ≤ Kt) ∧
      ∀ x : ℝ^2, 0 ≤ x 1 → ∀ y : ℝ^2, 0 ≤ y 1 →
        ‖iteratedFDeriv ℝ 4 G x - iteratedFDeriv ℝ 4 G y‖ ≤ Kt * ‖x - y‖ := by
  set U : Set (ℝ^2) := {y | 0 < y 1 ∧ y 0 ≠ 0}
  refine ⟨fun k hk x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have hcont : Continuous fun y ↦ ‖iteratedFDeriv ℝ k G y‖ :=
      (hG.continuous_iteratedFDeriv (m := k) (by exact_mod_cast hk)).norm
    have h : x ∈ {y | ‖iteratedFDeriv ℝ k G y‖ ≤ Kt} :=
      closure_minimal (fun y hy ↦ hU.1 k hk y hy) (isClosed_le hcont continuous_const)
        (mem_closure_offAxis hx)
    change _ ≤ Kt
    exact h
  · have hcont : Continuous (iteratedFDeriv ℝ 4 G) :=
      hG.continuous_iteratedFDeriv (m := 4) (by norm_num)
    have hS : IsClosed {p : ℝ^2 × ℝ^2 |
        ‖iteratedFDeriv ℝ 4 G p.1 - iteratedFDeriv ℝ 4 G p.2‖ ≤ Kt * ‖p.1 - p.2‖} :=
      isClosed_le ((hcont.comp continuous_fst).sub (hcont.comp continuous_snd)).norm
        (continuous_const.mul (continuous_fst.sub continuous_snd).norm)
    have hsub := closure_minimal (s := U ×ˢ U) (fun p hp ↦ hU.2 p.1 hp.1 p.2 hp.2) hS
    rw [closure_prod_eq] at hsub
    have h : (x, y) ∈ {p : ℝ^2 × ℝ^2 |
        ‖iteratedFDeriv ℝ 4 G p.1 - iteratedFDeriv ℝ 4 G p.2‖ ≤ Kt * ‖p.1 - p.2‖} :=
      hsub ⟨mem_closure_offAxis hx, mem_closure_offAxis hy⟩
    change _ ≤ Kt * ‖x - y‖
    exact h

/-- **Uniform bounds of the finite-rank part through order four**, Part I (6.92) with
`Ŵ₂ ∈ C^{4,1}`: from the certificate bundle, for each component `j` there are `κ_m ≥ 0` such that
for coefficients `a` continuous on `[0, t]` with `|a_m| ≤ A_m` there, `Ŵ₂(t)_j` is `C⁴` on the
plane, every derivative of order at most four is bounded on the closed upper half-plane by
`∑_m A_m κ_m`, and the fourth derivative is `∑_m A_m κ_m`-Lipschitz there. It is the general form
of `SplitHistory.exists_finiteRankPart_iteratedFDeriv_le`, which inserts the coefficient bounds of
the split. Proof: on the plane `Ŵ₂(t)_j` is a combination of finitely many `C⁴` mode values. Off
the axis, on `x₁ > 0`, `Ŵ₂(t)_j = ∑ᵢ βᵢ vᵢ` with fixed `vᵢ ∈ C^{4,1}` vanishing outside a disc
(`exists_duhamelSum_component_eq_sum`), and the coefficients `βᵢ` are finite combinations of point
values `|Ŵ₂(t)_j(u)| ≤ ∑_m A_m ∫₀^∞ |F̂_{m,j}(τ, u)| dτ`, bounded by the budgets of
`SpaceTimeBounds.derivative_le` at `u` or at its reflection in the quadrant. The bounds pass to
the axis and the wall by continuity. -/
theorem exists_duhamelSum_component_iteratedFDeriv_le {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (C : Certificates P D B) (j : Fin 3) :
    ∃ κ : D.Mode → ℝ, (∀ m, 0 ≤ κ m) ∧ ∀ (a : D.Mode → ℝ → ℝ) (t : ℝ) (A : D.Mode → ℝ),
      0 ≤ t → (∀ m, ContinuousOn (a m) (Icc 0 t)) → (∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ A m) →
      ContDiff ℝ 4 ((D.duhamelSum a t).component j) ∧
      (∀ k ≤ 4, ∀ x : ℝ^2, 0 ≤ x 1 →
        ‖iteratedFDeriv ℝ k ((D.duhamelSum a t).component j) x‖ ≤ ∑ m, A m * κ m) ∧
      ∀ x : ℝ^2, 0 ≤ x 1 → ∀ y : ℝ^2, 0 ≤ y 1 →
        ‖iteratedFDeriv ℝ 4 ((D.duhamelSum a t).component j) x -
            iteratedFDeriv ℝ 4 ((D.duhamelSum a t).component j) y‖ ≤
          (∑ m, A m * κ m) * ‖x - y‖ := by
  have hST := C.spaceTime
  set ρ := 2 * max B.spaceTime.support 0 + 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  -- the properties of the modes that the functions `vᵢ` keep: `C⁴` with a Lipschitz fourth
  -- derivative, and vanishing beyond the radius `ρ` on the closed upper half-plane
  set Pr : (ℝ^2 → ℝ) → Prop := fun g ↦ ContDiff ℝ 4 g ∧
    (∃ K, LipschitzWith K (iteratedFDeriv ℝ 4 g)) ∧
    ∀ x : ℝ^2, 0 ≤ x 1 → ρ ≤ ‖x‖ → g x = 0 with hPr
  have hP0 : Pr 0 := ⟨contDiff_const, ⟨0, by
    have : iteratedFDeriv ℝ 4 (0 : ℝ^2 → ℝ) = fun _ ↦ 0 := by
      rw [show (0 : ℝ^2 → ℝ) = fun _ ↦ (0 : ℝ) from rfl, iteratedFDeriv_fun_zero]
    rw [this]; exact LipschitzWith.const 0⟩, fun x _ _ ↦ rfl⟩
  have hPadd : ∀ f g, Pr f → Pr g → Pr (f + g) := by
    intro f g hf hg
    obtain ⟨Kf, hKf⟩ := hf.2.1
    obtain ⟨Kg, hKg⟩ := hg.2.1
    refine ⟨hf.1.add hg.1, ⟨Kf + Kg, ?_⟩, fun x hx hxρ ↦ by
      simp [hf.2.2 x hx hxρ, hg.2.2 x hx hxρ]⟩
    have e : iteratedFDeriv ℝ 4 (f + g) =
        fun x ↦ iteratedFDeriv ℝ 4 f x + iteratedFDeriv ℝ 4 g x := by
      funext x; exact iteratedFDeriv_add_apply hf.1.contDiffAt hg.1.contDiffAt
    rw [e]; exact hKf.add hKg
  have hPsmul : ∀ (r : ℝ) f, Pr f → Pr (r • f) := by
    intro r f hf
    obtain ⟨K, hK⟩ := hf.2.1
    refine ⟨hf.1.const_smul r, ⟨‖r‖₊ * K, ?_⟩, fun x hx hxρ ↦ by simp [hf.2.2 x hx hxρ]⟩
    have e : iteratedFDeriv ℝ 4 (r • f) = fun x ↦ r • iteratedFDeriv ℝ 4 f x := by
      funext x; exact iteratedFDeriv_const_smul_apply hf.1.contDiffAt
    rw [e]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnNorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hK.dist_le_mul x y)
      (norm_nonneg _)
  have hPmode : ∀ m τ, 0 ≤ τ → Pr ((D.solution m τ).component j) := by
    intro m τ hτ
    refine ⟨(hST.regular m τ j hτ).1, (hST.regular m τ j hτ).2,
      fun x hx hxρ ↦ hST.support.2 m τ j x hτ hx ?_⟩
    have h1 := norm_le_abs_add_abs_fin_two x
    have h2 := le_max_left B.spaceTime.support 0
    by_contra hcon
    push Not at hcon
    rw [abs_of_nonneg hx] at h1
    linarith [hcon.1, hcon.2]
  -- on the plane, for the regularity
  obtain ⟨n', v', c', hv'P, hrep'⟩ := exists_duhamelSum_component_eq_sum C j univ
    (fun g ↦ ContDiff ℝ 4 g) contDiff_const (fun f g hf hg ↦ hf.add hg)
    (fun r f hf ↦ hf.const_smul r) fun m τ hτ ↦ (hPmode m τ hτ).1
  -- off the axis, for the bounds
  set U : Set (ℝ^2) := {y | 0 < y 1 ∧ y 0 ≠ 0}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).and
      (isOpen_ne_fun (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)
  obtain ⟨n, v, c, hvP, hrep⟩ := exists_duhamelSum_component_eq_sum C j U Pr hP0 hPadd
    hPsmul hPmode
  -- the bounds of each `vᵢ`
  have hopen : ∀ x : ℝ^2, 0 < x 1 → ρ < ‖x‖ → ∀ i, ∀ k : ℕ, iteratedFDeriv ℝ k (v i) x = 0 := by
    intro x hx hxρ i k
    have hU : IsOpen {y : ℝ^2 | 0 < y 1 ∧ ρ < ‖y‖} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).and
        (isOpen_lt continuous_const continuous_norm)
    have hev : v i =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU.mem_nhds ⟨hx, hxρ⟩] with y hy
      exact (hvP i).2.2 y hy.1.le hy.2.le
    rw [(hev.iteratedFDeriv ℝ k).self_of_nhds, iteratedFDeriv_fun_zero]
  have hbd : ∀ i (k : Fin 5), ∃ b, 0 ≤ b ∧ ∀ x : ℝ^2, 0 < x 1 →
      ‖iteratedFDeriv ℝ (k : ℕ) (v i) x‖ ≤ b := by
    intro i k
    obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : ℝ^2) ρ).exists_bound_of_continuousOn
      ((hvP i).1.continuous_iteratedFDeriv (m := (k : ℕ))
        (by exact_mod_cast (show (k : ℕ) ≤ 4 by omega))).continuousOn
    refine ⟨max b 0, le_max_right _ _, fun x hx ↦ ?_⟩
    by_cases hxρ : ‖x‖ ≤ ρ
    · exact (hb x (mem_closedBall_zero_iff.2 hxρ)).trans (le_max_left _ _)
    · push Not at hxρ
      rw [hopen x hx hxρ i k, norm_zero]
      exact le_max_right _ _
  choose Bv hBv0 hBv using hbd
  have hlip : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ^2,
      ‖iteratedFDeriv ℝ 4 (v i) x - iteratedFDeriv ℝ 4 (v i) y‖ ≤ K * ‖x - y‖ := by
    intro i
    obtain ⟨K, hK⟩ := (hvP i).2.1
    exact ⟨K, K.val_nonneg, fun x y ↦ by
      rw [← dist_eq_norm, ← dist_eq_norm]; exact hK.dist_le_mul x y⟩
  choose Kv hKv0 hKv using hlip
  set Bs : Fin n → ℝ := fun i ↦ ∑ k, Bv i k with hBs
  have hBs0 : ∀ i, 0 ≤ Bs i := fun i ↦ Finset.sum_nonneg fun k _ ↦ hBv0 i k
  have hBsle : ∀ i (k : Fin 5), Bv i k ≤ Bs i := fun i k ↦
    Finset.single_le_sum (f := fun k ↦ Bv i k) (fun k _ ↦ hBv0 i k) (Finset.mem_univ k)
  -- the weights of the coefficients
  set bd : D.Mode → ℝ^2 → ℝ := fun m u ↦ B.spaceTime.derivative m j 0 u +
    B.spaceTime.derivative m j 0 (PDE.Common.coordinateReflection 0 u) with hbd'
  have hbd0 : ∀ m u, 0 ≤ bd m u := fun m u ↦
    add_nonneg (hST.derivative_nonneg m j 0 u) (hST.derivative_nonneg m j 0 _)
  set lam : Fin n → D.Mode → ℝ := fun i m ↦ (c i).sum fun u r ↦ |r| * bd m u with hlam
  have hlam0 : ∀ i m, 0 ≤ lam i m := fun i m ↦
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (abs_nonneg _) (hbd0 m u)
  refine ⟨fun m ↦ ∑ i, lam i m * (Bs i + Kv i), fun m ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hlam0 i m) (add_nonneg (hBs0 i) (hKv0 i)), fun a t A ht hc hA ↦ ?_⟩
  set G := (D.duhamelSum a t).component j with hGdef
  -- the point values
  have hval : ∀ u ∈ U, |G u| ≤ ∑ m, A m * bd m u := fun u hu ↦
    abs_duhamelSum_component_le_offAxis C j ht hA hu
  -- the coefficients `βᵢ` of the formula, finite combinations of the point values
  set β : Fin n → ℝ := fun i ↦ (c i).sum fun u r ↦ r * G u with hβ
  have hβle : ∀ i, |β i| ≤ ∑ m, A m * lam i m := by
    intro i
    simp only [hβ, hlam, Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
    rw [abs_mul]
    calc |c i u| * |G u| ≤ |c i u| * ∑ m, A m * bd m u :=
          mul_le_mul_of_nonneg_left (hval u u.property) (abs_nonneg _)
      _ = ∑ m, A m * (|c i u| * bd m u) := by rw [Finset.mul_sum]; ring_nf
  -- the derivatives off the axis are those of the combination `∑ᵢ βᵢ vᵢ`
  have hcd : ∀ i, ContDiff ℝ 4 (fun y ↦ β i * v i y) := fun i ↦ contDiff_const.mul (hvP i).1
  have hder : ∀ k ≤ 4, ∀ x ∈ U,
      iteratedFDeriv ℝ k G x = ∑ i, β i • iteratedFDeriv ℝ k (v i) x := by
    intro k hk x hx
    have hev : G =ᶠ[𝓝 x] fun y ↦ ∑ i, β i * v i y := by
      filter_upwards [hUo.mem_nhds hx] with y hy
      exact hrep a t ht hc y hy
    rw [(hev.iteratedFDeriv ℝ k).self_of_nhds,
      iteratedFDeriv_sum (fun i _ ↦ (hcd i).of_le (by exact_mod_cast hk)), Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact iteratedFDeriv_const_smul_apply' (a := β i)
      (((hvP i).1.of_le (by exact_mod_cast hk)).contDiffAt)
  have hfin : ∑ i, |β i| * (Bs i + Kv i) ≤ ∑ m, A m * ∑ i, lam i m * (Bs i + Kv i) := by
    calc ∑ i, |β i| * (Bs i + Kv i) ≤ ∑ i, (∑ m, A m * lam i m) * (Bs i + Kv i) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hβle i) (add_nonneg (hBs0 i) (hKv0 i))
      _ = ∑ m, A m * ∑ i, lam i m * (Bs i + Kv i) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  set Kt := ∑ m, A m * ∑ i, lam i m * (Bs i + Kv i) with hKt
  have hG : ContDiff ℝ 4 G := by
    have e : G = fun y ↦ ∑ i, ((c' i).sum fun u r ↦ r * G u) * v' i y := by
      funext y; exact hrep' a t ht hc y (mem_univ y)
    rw [e]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (hv'P i)
  -- it is enough to prove the bounds off the axis: the derivatives are continuous, so the bounds
  -- pass to the closure, the closed upper half-plane
  suffices hU : (∀ k ≤ 4, ∀ x ∈ U, ‖iteratedFDeriv ℝ k G x‖ ≤ Kt) ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖iteratedFDeriv ℝ 4 G x - iteratedFDeriv ℝ 4 G y‖ ≤ Kt * ‖x - y‖ from
    ⟨hG, iteratedFDeriv_bounds_of_offAxis hG hU⟩
  -- the bounds off the axis, from the bounds of the functions `vᵢ` and of the coefficients `βᵢ`
  refine ⟨fun k hk x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [hder k hk x hx]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans hfin)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hk5 : k < 5 := by omega
    have h := hBv i ⟨k, hk5⟩ x hx.1
    have := hBsle i ⟨k, hk5⟩
    linarith [hKv0 i]
  · rw [hder 4 le_rfl x hx, hder 4 le_rfl y hy, ← Finset.sum_sub_distrib]
    have hxy : 0 ≤ ‖x - y‖ := norm_nonneg _
    calc ‖∑ i, (β i • iteratedFDeriv ℝ 4 (v i) x - β i • iteratedFDeriv ℝ 4 (v i) y)‖
        ≤ ∑ i, ‖β i • iteratedFDeriv ℝ 4 (v i) x - β i • iteratedFDeriv ℝ 4 (v i) y‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i, |β i| * (Bs i + Kv i) * ‖x - y‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ‖iteratedFDeriv ℝ 4 (v i) x - iteratedFDeriv ℝ 4 (v i) y‖ ≤ Kv i * ‖x - y‖ :=
                hKv i x y
            _ ≤ (Bs i + Kv i) * ‖x - y‖ :=
                mul_le_mul_of_nonneg_right (by linarith [hBs0 i]) hxy
      _ = (∑ i, |β i| * (Bs i + Kv i)) * ‖x - y‖ := by rw [Finset.sum_mul]
      _ ≤ (∑ m, A m * ∑ i, lam i m * (Bs i + Kv i)) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right hfin hxy

/-! ### The finite-rank part of a supported history -/

namespace SplitHistory

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
  {χ : ℝ → ℝ} {ν ν₂ δ : ℝ}

/-- **The finite-rank vorticity as a supported source**: at a time of the horizon of a supported
history with `E_{4,m}(t) ≤ E_*`, the difference of the even extensions of `ω` and `ω₁` across the
wall is `ω̂₂` on the closed upper half-plane, and it has the rescaled stream `φ - φ₁` with the
support radius `S' = 2 S(t) + 2 L + 1` (`L` the box of the modes). The comparisons of a 3D
velocity with a planar velocity are stated for supported sources with a rescaled stream, and this
puts `ω̂₂` in that form. Proof: the perturbation and `ω₁` are such sources with the streams `φ` and
`φ₁` (`IsSupportedHistory.isSupportedRescaledStream_perturbation`,
`IsSupportedHistory.remainder_omega_mem_weighted`), and `ω̂₂ = ω - ω₁` on the horizon. -/
theorem IsSupportedHistory.isSupportedRescaledStream_finiteRankPart
    (hS : S.IsSupportedHistory P D χ ν ν₂ δ) (hP : P.Spec) (C : Certificates P D B) (hν0 : 0 < ν)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hEt : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold) :
    IsSupportedRescaledStream (S.scale t) (2 * S.support t + 2 * max B.spaceTime.support 0 + 1)
      (fun y ↦ PDE.Analysis.evenReflection (S.perturbation P χ ν t).omega y -
        PDE.Analysis.evenReflection (S.remainder t).omega y)
      (fun y ↦ S.stream t y - S.remainderStream t y) ∧
    ∀ y : ℝ^2, 0 ≤ y 1 →
      PDE.Analysis.evenReflection (S.perturbation P χ ν t).omega y -
        PDE.Analysis.evenReflection (S.remainder t).omega y =
      (S.finiteRankPart P D χ ν t).omega y := by
  obtain ⟨-, -, hIS₁, -, -, -, -⟩ := hS.remainder_omega_mem_weighted hP C hν0 ht hEt
  have hIS := hS.isSupportedRescaledStream_perturbation hP hν0 ht
  set e := PDE.Analysis.evenReflection with hedef
  have he : ∀ f : ℝ^2 → ℝ, ∀ y : ℝ^2, 0 ≤ y 1 → e f y = f y := fun f y hy ↦
    PDE.Analysis.evenReflection_of_nonneg hy
  have hdec : ∀ y, (S.finiteRankPart P D χ ν t).omega y =
      (S.perturbation P χ ν t).omega y - (S.remainder t).omega y := fun y ↦ by
    have h' := congrFun (congrArg PerturbationState.omega (hS.split.eq_sub t ht)) y
    simp only [PerturbationState.sub_omega, Pi.sub_apply] at h'
    linarith
  have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
  refine ⟨{ scale_pos := hIS.scale_pos
            one_le := hIS₁.one_le
            stream := hIS.stream.sub hIS₁.stream
            continuous := hIS.continuous.sub hIS₁.continuous
            odd := isTangentiallyOdd_sub hIS.odd hIS₁.odd
            support := fun x hx hxS ↦ by
              rw [hIS.support x hx (by linarith [le_max_right B.spaceTime.support 0]),
                hIS₁.support x hx hxS, sub_zero] }, fun y hy ↦ ?_⟩
  rw [he _ y hy, he _ y hy, hdec y]

/-- **The finite-rank vorticity in the class `x₁ ω̂₂ ∈ X₁` and Hölder, uniformly**: from the
certificate bundle there are `C₁, L ≥ 0` such that at every time of the horizon of a supported
history at which `|ω̂₂(t, y)| ≤ A |y|` on the open upper half-plane, `‖x₁ ω̂₂(t)‖_{X₁} ≤ C₁ A` and
`ω̂₂(t)` is `1/2`-Hölder with constant `L A` on the closed upper half-plane. The comparisons that
involve `ω̂₂` use it with the weighted bound of `ω̂₂` (`FiniteRankVorticityBound`) for `A`. Proof:
`exists_duhamelSum_omega_le` with the coefficients of the split, which are continuous on the
horizon. -/
theorem exists_finiteRankPart_omega_le (C : Certificates P D B) :
    ∃ C₁ L : ℝ, 0 ≤ C₁ ∧ 0 ≤ L ∧ ∀ (χ : ℝ → ℝ) (ν ν₂ δ : ℝ) (S : SplitHistory),
      S.IsSupportedHistory P D χ ν ν₂ δ → ∀ t ∈ Icc 0 S.horizon, ∀ A : ℝ,
        (∀ y : ℝ^2, 0 < y 1 → |(S.finiteRankPart P D χ ν t).omega y| ≤ A * ‖y‖) →
        sourceNorm (fun x ↦ x 1 * (S.finiteRankPart P D χ ν t).omega x) ≤
            ENNReal.ofReal (C₁ * A) ∧
          ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
            |(S.finiteRankPart P D χ ν t).omega y - (S.finiteRankPart P D χ ν t).omega z| ≤
              L * A * ‖y - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, L, hC₁, hL, hU⟩ := exists_duhamelSum_omega_le C
  refine ⟨C₁, L, hC₁, hL, fun χ ν ν₂ δ S hS t ht A hA ↦ ?_⟩
  exact hU (S.coefficient P D χ ν) t A ht.1
    (fun m ↦ (hS.split.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.2)) hA

/-- **The finite-rank part in `C^{4,1}`, uniformly in time**, Part I (6.92): from `P.Spec` and the
certificate bundle there are `K ≥ 0` and `ν₁' ≥ ν₁` such that for `ν ≥ ν₁'`, `δ ≤ ν₁'⁻¹`, every
supported history and every time of the horizon with the running maximum of `E_{4,m}` below `E_*`
and the bounds (6.91) of the nonlinear modes on `[0, t)`, every component of `Ŵ₂(t)` is `C⁴`, has
its derivatives through order four bounded by `K` on the closed upper half-plane, and its fourth
derivative is `K`-Lipschitz there. The bounds of `Ŵ₂` near the origin (`FiniteRankNearOrigin.lean`)
and away from it (`FiniteRankLocalFar.lean`) and the bounds of its planar stream `ψ₂`
(`FiniteRankVelocity.lean`, `FiniteRankTailStream.lean`) use it. Proof: the coefficients of the
split are bounded on `[0, t]` (`exists_abs_coefficient_le`; the nonlinear modes at `t` by
continuity), and `exists_duhamelSum_component_iteratedFDeriv_le` applies. -/
theorem exists_finiteRankPart_iteratedFDeriv_le (hP : P.Spec) (C : Certificates P D B)
    {ν₁ : ℝ} (hν₁ : 1 ≤ ν₁) :
    ∃ K ν₁', 0 ≤ K ∧ ν₁ ≤ ν₁' ∧ ∀ ν, ν₁' ≤ ν → ∀ δ, δ ≤ ν₁'⁻¹ → ∀ S : SplitHistory,
      S.IsSupportedHistory P D χ ν ν₂ δ → ∀ t ∈ Icc 0 S.horizon,
      runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
      (∀ s ∈ Ico 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < B.scalar.nonlinearModeBound k) →
      ∀ j, ContDiff ℝ 4 ((S.finiteRankPart P D χ ν t).component j) ∧
        (∀ k ≤ 4, ∀ x : ℝ^2, 0 ≤ x 1 →
          ‖iteratedFDeriv ℝ k ((S.finiteRankPart P D χ ν t).component j) x‖ ≤ K) ∧
        ∀ x : ℝ^2, 0 ≤ x 1 → ∀ y : ℝ^2, 0 ≤ y 1 →
          ‖iteratedFDeriv ℝ 4 ((S.finiteRankPart P D χ ν t).component j) x -
              iteratedFDeriv ℝ 4 ((S.finiteRankPart P D χ ν t).component j) y‖ ≤ K * ‖x - y‖ := by
  obtain ⟨A, ν₁', hA0, hν₁', hA⟩ := exists_abs_coefficient_le hP C (χ := χ) (ν₂ := ν₂) hν₁
  have hκ := fun j ↦ exists_duhamelSum_component_iteratedFDeriv_le C j
  choose κ hκ0 hκ using hκ
  set K := ∑ j : Fin 3, ∑ m, A m * κ j m with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun m _ ↦
    mul_nonneg (hA0 m) (hκ0 j m)
  have hKj : ∀ j, ∑ m, A m * κ j m ≤ K := fun j ↦
    Finset.single_le_sum (f := fun j ↦ ∑ m, A m * κ j m)
      (fun j _ ↦ Finset.sum_nonneg fun m _ ↦ mul_nonneg (hA0 m) (hκ0 j m)) (Finset.mem_univ j)
  refine ⟨K, ν₁', hK0, hν₁', fun ν hν δ hδ S hS t ht hrun hmode j ↦ ?_⟩
  have hc : ∀ m, ContinuousOn (S.coefficient P D χ ν m) (Icc 0 t) :=
    fun m ↦ (hS.split.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.2)
  rcases ht.1.eq_or_lt with h0 | htpos
  · -- at `t = 0` the finite-rank part vanishes
    subst h0
    have hz : S.finiteRankPart P D χ ν 0 = 0 := D.duhamelSum_zero _
    rw [hz, PerturbationState.zero_component]
    refine ⟨contDiff_const, fun k _ x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
    · rw [show (0 : ℝ^2 → ℝ) = fun _ ↦ (0 : ℝ) from rfl, iteratedFDeriv_fun_zero]
      simpa using hK0
    · rw [show (0 : ℝ^2 → ℝ) = fun _ ↦ (0 : ℝ) from rfl, iteratedFDeriv_fun_zero]
      simpa using mul_nonneg hK0 (norm_nonneg (x - y))
  -- the coefficients of the split are bounded on `[0, t]`; the nonlinear modes at `t` by continuity
  have hmodes := hS.abs_nonlinearCoefficient_le ht htpos hmode
  have hb : ∀ m, ∀ s ∈ Icc 0 t, |S.coefficient P D χ ν m s| ≤ A m := fun m s hs ↦
    hA ν hν δ hδ S hS s ⟨hs.1, hs.2.trans ht.2⟩
      ((le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) s hs).trans hrun.le)
      (hmodes s hs) m
  obtain ⟨h0, h1, h2⟩ := hκ j (S.coefficient P D χ ν) t A ht.1 hc hb
  refine ⟨h0, fun k hk x hx ↦ (h1 k hk x hx).trans (hKj j), fun x hx y hy ↦ (h2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right (hKj j) (norm_nonneg _))⟩

end SplitHistory

end Euler.BoundaryBlowup
