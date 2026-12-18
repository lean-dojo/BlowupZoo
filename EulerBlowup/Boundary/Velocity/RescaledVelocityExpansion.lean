/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.RescaledVelocityComparison
public import EulerBlowup.Boundary.Velocity.MainTermsWeighted
public import PDE.Analysis.Calculus.Taylor.HalfDisc
public import PDE.FDeriv.PartialDeriv.Energy
public import EulerBlowup.Boundary.Stability.RescaledParticleField
public import PDE.FDeriv.PartialDeriv.WithinVanishing
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import PDE.Analysis.Calculus.PowerBounds

/-!
# The second-order expansion of the 3D velocity against the planar velocity near the origin

## Motivation

For the finite-rank part, Part I, Section 6.4.9 subtracts from the difference of the Euler and
the Boussinesq operators its second-order jet at the origin, and what is left must vanish to
third order. What is the second-order jet of the difference `u - u_2D` of the two velocities at
the origin, and how large is the remainder? (step 2 of the Euler outline, the elliptic estimates;
question `bb-euler`)

## The idea

Near the wall point the 3D velocity `u` of a rescaled stream `φ` and the planar velocity
`u_2D = ∇^⊥ψ` of a half-plane stream `ψ` of the same vorticity differ by the strain mode, an
explicit quadratic term and a cubic remainder (Part I, Section 6.4.9):

`u - u_2D = s (x₀, -x₁) + (0, (c m / 2) x₁²) + R`, `|R| ≤ C ε |x|³`, `|∇R| ≤ C ε |x|²`,

with `s = u_x(φ)(0) - c_ω(ψ)`, `m = φ_xy(0)` and `ε = M_D + c (M₂ + M₃ + M_D)`, where `M_D` bounds
the `X₁` norm of the difference `D = Ω - ω` of the main source and the vorticity, `M₂` bounds the
second derivatives of `ψ` near the origin and `M₃` the constant of its second-order Taylor bounds
there (`exists_rescaledVelocity_sub_planarStreamVelocity_expansion`). On the disc `|x| < R₄` the
3D velocity is `(-P_y w + (c/2) P w³, P_x w)` with the near stream `P = Ψ + Ψ₂` and
`w = r^{-1/2}` (`RescaledVelocity.lean`); the germ of `P - ψ` is that of `(-Δ)⁻¹D + Ψ₂`
(`nearStream_sub_eq`), whose Hessian is `m_D (1 - δₖₗ) + O(M_D |x|²)` by the Hessian expansion of
an `X₁` source (`exists_hessian_expansion`), and `Ψ₂ = O(c² |x|⁴)`. The horizontal quadratic
terms `-P_y (w - 1)` and `(c/2) P w³` cancel, since `w - 1 = (c/2) x₁ + O(c² x₁²)`; the vertical
one `P_x (w - 1) = (c m/2) x₁² + O(c |x|³)` does not.

The expansion needs no third derivatives of the main stream: only its Hessian enters, through
the expansion. Of `ψ` only the Taylor bounds enter; for a jet stream they follow from bounded
third derivatives (`IsJetStream.abs_partialDeriv_sub_le`). The bound of the gradient of `R` is
proved first, entry by entry, and the bound of `R` follows by integration from the origin, where
both velocities tend to zero.

## Main results

* `exists_rescaledVelocity_sub_planarStreamVelocity_expansion`: there are `ν > 0` and `C` such
  that, for **all** supported rescaled streams `φ` of `f` with `C_l (1 + S) < ν`, `f` in the
  weighted class (`‖|x|²/⟨x⟩² f‖_{X₁} ≤ M`, `|f(y)| ≤ M |y|`), `D = Ω - f` an `X₁` source with
  `‖D‖_{X₁} ≤ M_D`, and all half-plane streams `ψ` of `f` with the Taylor bounds above,
  `|m| ≤ M₂ + 66 M_D` and at every `x` with `x₁ > 0`, `|x| < 1/2` the remainder `R` has
  `|∇R| ≤ C ε |x|²` and `|R| ≤ C ε |x|³`.
* `nearStream_taylor`: the Taylor bounds of the near stream `P` at the origin under the same
  hypotheses: `m = ψ_xy(0) + c_D`, the Hessian of `P - ψ` is `c_D (1 - δₖₗ) + O(|x|²)`, the
  Hessian of `P` is `m (1 - δₖₗ) + O(|x|)`, its gradient `m (x₁, x₀) + O(|x|²)` and
  `P = m x₀ x₁ + O(|x|³)`, with explicit constants.
* `exists_taylor_of_isSource`: every half-plane stream `ψ` of an `X₁` source `Ω` with
  `‖Ω‖_{X₁} ≤ M` has `ψ_xy(0) = c_Ω` and the Taylor bounds with `M₂ = M₃ = C M` (**all** `X₁`
  sources and their streams).
* `exists_abs_partialDeriv_quadrantPotential_sub_le`: the gradient of the quadrant potential of
  an `X₁` source is `c_Ω (x₁, x₀) + O(M |x|³)` on `{x₁ > 0, |x| < 1}`.
* `IsJetStream.abs_partialDeriv_sub_le`: the Taylor bounds of a jet stream whose third
  derivatives are at most `M₃` on `{x₁ > 0, |x| < 1}`.
* `abs_inverseFactor_sub_le`: `|w - 1 - (c/2) x₁| ≤ 4 (c x₁)²` and `|w³ - 1| ≤ 8 |c x₁|` for
  `|c x₁| ≤ 1/4`.
* `abs_partialDeriv_correctionProfile_le`, `hessian_correctionProfile_eq`: on the unit disc
  `κ = -x₀ x₁³/6`, so `|∂ₖκ| ≤ |x|³`, `|∂ₗ∂ₖκ| ≤ |x|²`, and the Hessian of `κ` is explicit.

## Relations

The formulas of the velocity gradient are in `RescaledVelocity.lean`, the germ of `P - ψ`
(`nearStream_sub_eq`) in `RescaledVelocityComparison.lean`, the Hessian expansion
`exists_hessian_expansion` and the decay bounds `exists_decay_of_source` of the quadrant
potential in `HessianExpansion.lean`, and the weighted form of (6.42)
(`exists_sourceNorm_weight_mainSource_sub_le`) in `MainTermsWeighted.lean`.

`Stability/FiniteRankVelocityStrain.lean` and `Stability/FiniteRankVelocity.lean` use the
expansion, with `exists_taylor_of_isSource` or `IsJetStream.abs_partialDeriv_sub_le` for the
Taylor bounds of `ψ`. `RescaledVelocityIncrement.lean` uses `nearStream_taylor` and
`exists_abs_partialDeriv_quadrantPotential_sub_le`, and `IncrementBounds.lean` uses
`abs_inverseFactor_sub_le` and `hessian_correctionProfile_eq`.

## What stays open

Nothing in this module. The threshold `ν` and the constant `C` are not computed. The bounds
`‖D‖_{X₁} ≤ M_D` and the Taylor bounds of `ψ` are hypotheses of the expansion. The expansion
holds on the half disc `{x₁ > 0, |x| < 1/2}`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.40)-(6.49), Lemma 6.11,
  Section 6.4.9.
-/

@[expose] public noncomputable section

open Set Filter Metric IncompressibleFlow Boussinesq Boussinesq.BoundaryBlowup GreenFunction
open scoped Topology

open PDE (partialDeriv_add partialDeriv_comp_coord partialDeriv_congr_nhds partialDeriv_const_smul
  partialDeriv_coord partialDeriv_mul partialDeriv_neg partialDeriv_sub)

open PDE (partialDeriv_const)

open PDE.Analysis (partialDeriv_coord_pow)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-! ### The inverse integrating factor near the wall -/

/-- **The expansion of `w = r^{-1/2}`**: for `|c x₁| ≤ 1/4`,
`|w - 1 - (c/2) x₁| ≤ 4 (c x₁)²` and `|w³ - 1| ≤ 8 |c x₁|`. -/
theorem abs_inverseFactor_sub_le {c : ℝ} {x : ℝ^2} (hx : |c * x 1| ≤ 1 / 4) :
    |inverseFactor c x - 1 - c / 2 * x 1| ≤ 4 * (c * x 1) ^ 2 ∧
      |inverseFactor c x ^ 3 - 1| ≤ 8 * |c * x 1| := by
  set t := c * x 1 with ht
  have hr : radius c x = 1 - t := rfl
  have ht1 : -(1 / 4) ≤ t ∧ t ≤ 1 / 4 := abs_le.1 hx
  set q := Real.sqrt (1 - t) with hq
  have hq2 : q ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqlo : 1 / 2 ≤ q := by nlinarith
  have hqhi : q ≤ 2 := by nlinarith
  have hw : inverseFactor c x = q⁻¹ := by
    simp only [inverseFactor, integratingFactor, hr, hq]
  have hqne : q ≠ 0 := by positivity
  rw [hw]
  constructor
  · -- `q⁻¹ - 1 - t/2 = t² (2 + q) / (2 q (1 + q)²)`
    have e : q⁻¹ - 1 - c / 2 * x 1 = t ^ 2 * (2 + q) / (2 * q * (1 + q) ^ 2) := by
      have h1 : t = 1 - q ^ 2 := by linarith
      rw [show c / 2 * x 1 = t / 2 by rw [ht]; ring, h1]
      field_simp
      ring
    rw [e, abs_div, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 * (2 + q)),
      abs_of_pos (by positivity : 0 < 2 * q * (1 + q) ^ 2), div_le_iff₀ (by positivity)]
    have : (2 + q) ≤ 4 * (2 * q * (1 + q) ^ 2) := by nlinarith
    nlinarith [sq_nonneg t]
  · -- `q⁻³ - 1 = (1 - q³)/q³` and `|1 - q³| ≤ 7 |1 - q| ≤ 7 |t|`
    have e : (q⁻¹) ^ 3 - 1 = (1 - q) * (1 + q + q ^ 2) / q ^ 3 := by
      field_simp
      ring
    have h1q : |1 - q| ≤ |t| := by
      have : (1 - q) * (1 + q) = t := by nlinarith
      rw [← this, abs_mul, abs_of_pos (by linarith : 0 < 1 + q)]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    rw [e, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 1 + q + q ^ 2),
      abs_of_pos (by positivity : 0 < q ^ 3), div_le_iff₀ (by positivity)]
    have hqlo' : 17 / 20 ≤ q := by nlinarith
    have hqhi' : q ≤ 28 / 25 := by nlinarith
    have hq3 : 1 / 2 ≤ q ^ 3 := by nlinarith
    have hpoly : 1 + q + q ^ 2 ≤ 4 := by nlinarith
    calc |1 - q| * (1 + q + q ^ 2) ≤ |t| * 4 :=
          mul_le_mul h1q hpoly (by positivity) (abs_nonneg _)
      _ ≤ 8 * |t| * q ^ 3 := by nlinarith [abs_nonneg t]

/-! ### The correction profile near the origin -/

/-- The derivatives of the coordinate monomial `x₀ x₁ⁿ`. -/
private theorem partialDeriv_monomial (n : ℕ) (k : Fin 2) (z : ℝ^2) :
    (∂[k] fun y : ℝ^2 ↦ y 0 * y 1 ^ n) z =
      (if k = 0 then z 1 ^ n else 0) + (if k = 1 then (n : ℝ) * z 0 * z 1 ^ (n - 1) else 0) := by
  have h0 : DifferentiableAt ℝ (fun y : ℝ^2 ↦ y 0) z :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have hp : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ n) (z 1) := differentiableAt_pow n
  have h1 : DifferentiableAt ℝ (fun y : ℝ^2 ↦ y 1 ^ n) z :=
    hp.comp z (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  rw [partialDeriv_mul h0 h1, partialDeriv_coord, partialDeriv_comp_coord k 1 hp]
  fin_cases k
  · simp
  · simp; ring

/-- **The correction profile near the origin**: on the unit disc `κ = -x₀ x₁³/6`, so
`|∂ₖκ| ≤ |x|³` and `|∂ₗ∂ₖκ| ≤ |x|²`. -/
theorem abs_partialDeriv_correctionProfile_le {y : ℝ^2} (hy : ‖y‖ < 1) :
    (∀ k : Fin 2, |(∂[k] correctionProfile) y| ≤ ‖y‖ ^ 3) ∧
      ∀ k l : Fin 2, |(∂[l] (∂[k] correctionProfile)) y| ≤ ‖y‖ ^ 2 := by
  -- near `y` the cutoff is `1`, so the profile is the monomial `q = -x₀ x₁³/6`
  set q : ℝ^2 → ℝ := fun z ↦ -(1 / 6) * (z 0 * z 1 ^ 3) with hqdef
  have hev : correctionProfile =ᶠ[𝓝 y] q := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
    rw [correctionProfile, SobolevSpace.Approximation.radialCutoff_eq_one one_pos
      (mem_ball_zero_iff.1 hz).le, hqdef]
    ring
  -- the derivatives of `q`: `q_x = -x₁³/6`, `q_y = -x₀ x₁²/2`, `q_xx = 0`, `q_xy = -x₁²/2`,
  -- `q_yy = -x₀ x₁`
  have hq0 : ∂[0] q = fun z ↦ -(1 / 6) * z 1 ^ 3 := by
    funext z; rw [partialDeriv_const_mul_apply, partialDeriv_monomial]; simp
  have hq1 : ∂[1] q = fun z ↦ -(1 / 2) * (z 0 * z 1 ^ 2) := by
    funext z; rw [partialDeriv_const_mul_apply, partialDeriv_monomial]; norm_num; ring
  have hq00 : ∀ z, (∂[0] (∂[0] q)) z = 0 := fun z ↦ by
    rw [hq0, partialDeriv_const_mul_apply, partialDeriv_coord_pow]; simp
  have hq01 : ∀ z, (∂[1] (∂[0] q)) z = -(1 / 2) * z 1 ^ 2 := fun z ↦ by
    rw [hq0, partialDeriv_const_mul_apply, partialDeriv_coord_pow]; norm_num; ring
  have hq10 : ∀ z, (∂[0] (∂[1] q)) z = -(1 / 2) * z 1 ^ 2 := fun z ↦ by
    rw [hq1, partialDeriv_const_mul_apply, partialDeriv_monomial]; simp
  have hq11 : ∀ z, (∂[1] (∂[1] q)) z = -(z 0 * z 1) := fun z ↦ by
    rw [hq1, partialDeriv_const_mul_apply, partialDeriv_monomial]; norm_num; ring
  have h0 : |y 0| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 0
  have h1 : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
  have hn : 0 ≤ ‖y‖ := norm_nonneg y
  have hy2 : |y 1| ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hy3 : |y 1| ^ 3 ≤ ‖y‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
  have hy01 : |y 0| * |y 1| ≤ ‖y‖ ^ 2 := by nlinarith [abs_nonneg (y 0), abs_nonneg (y 1)]
  have hy012 : |y 0| * |y 1| ^ 2 ≤ ‖y‖ ^ 3 := by
    calc |y 0| * |y 1| ^ 2 ≤ ‖y‖ * ‖y‖ ^ 2 :=
          mul_le_mul h0 hy2 (by positivity) hn
      _ = ‖y‖ ^ 3 := by ring
  refine ⟨fun k ↦ ?_, fun k l ↦ ?_⟩
  · rw [partialDeriv_congr_nhds k hev]
    fin_cases k
    · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, hq0, abs_mul, abs_pow,
        show |(-(1 / 6) : ℝ)| = 1 / 6 by norm_num]
      nlinarith [hy3, pow_nonneg (abs_nonneg (y 1)) 3]
    · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, hq1, abs_mul, abs_mul, abs_pow,
        show |(-(1 / 2) : ℝ)| = 1 / 2 by norm_num]
      nlinarith [hy012, mul_nonneg (abs_nonneg (y 0)) (pow_nonneg (abs_nonneg (y 1)) 2)]
  · rw [partialDeriv_congr_nhds l (hev.partialDeriv k)]
    fin_cases k <;> fin_cases l
    · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, hq00, abs_zero]; positivity
    · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl,
        show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, hq01, abs_mul, abs_pow,
        show |(-(1 / 2) : ℝ)| = 1 / 2 by norm_num]
      nlinarith [hy2, pow_nonneg (abs_nonneg (y 1)) 2]
    · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl,
        show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, hq10, abs_mul, abs_pow,
        show |(-(1 / 2) : ℝ)| = 1 / 2 by norm_num]
      nlinarith [hy2, pow_nonneg (abs_nonneg (y 1)) 2]
    · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, hq11, abs_neg, abs_mul]
      exact hy01

/-- **The Hessian of the correction profile on the unit disc**: `κ = -x₀ x₁³/6` there, so
`∂₀²κ = 0`, `∂₀∂₁κ = ∂₁∂₀κ = -x₁²/2` and `∂₁²κ = -x₀ x₁`. -/
theorem hessian_correctionProfile_eq {y : ℝ^2} (hy : ‖y‖ < 1) (k l : Fin 2) :
    (∂[l] (∂[k] correctionProfile)) y =
      if k = l then (if k = 0 then 0 else -(y 0 * y 1)) else -(1 / 2) * y 1 ^ 2 := by
  set q : ℝ^2 → ℝ := fun z ↦ -(1 / 6) * (z 0 * z 1 ^ 3) with hqdef
  have hev : correctionProfile =ᶠ[𝓝 y] q := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
    rw [correctionProfile, SobolevSpace.Approximation.radialCutoff_eq_one one_pos
      (mem_ball_zero_iff.1 hz).le, hqdef]
    ring
  have hq0 : ∂[0] q = fun z ↦ -(1 / 6) * z 1 ^ 3 := by
    funext z; rw [partialDeriv_const_mul_apply, partialDeriv_monomial]; simp
  have hq1 : ∂[1] q = fun z ↦ -(1 / 2) * (z 0 * z 1 ^ 2) := by
    funext z; rw [partialDeriv_const_mul_apply, partialDeriv_monomial]; norm_num; ring
  rw [partialDeriv_congr_nhds l (hev.partialDeriv k)]
  fin_cases k <;> fin_cases l
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, hq0, partialDeriv_const_mul_apply,
      partialDeriv_coord_pow]
    simp
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl,
      show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, hq0, partialDeriv_const_mul_apply,
      partialDeriv_coord_pow]
    norm_num; ring
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl,
      show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, hq1, partialDeriv_const_mul_apply,
      partialDeriv_monomial]
    simp
  · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, hq1, partialDeriv_const_mul_apply,
      partialDeriv_monomial]
    norm_num; ring

/-! ### Taylor bounds of the streams at the origin -/

/-- **The Taylor bounds of a jet stream at the origin**: for a jet stream `ψ` whose third
derivatives are at most `M₃` on `{x₁ > 0, |x| < 1}`, with `m_ψ = ψ_xy(0)` (the limit from the
open upper half-plane), on that set `|∂ₗ∂ₖψ - m_ψ (1 - δₖₗ)| ≤ 2 M₃ |x|` and
`|∂ₖψ - m_ψ x₁₋ₖ| ≤ 4 M₃ |x|²`: the limits at the origin are `0` for an even number of
horizontal derivatives (oddness and the boundary condition) and `m_ψ` for the mixed ones. -/
theorem _root_.Boussinesq.IsJetStream.abs_partialDeriv_sub_le {ψ : ℝ^2 → ℝ} (hψ : IsJetStream ψ)
    {M₃ : ℝ} (hM₃ : 0 ≤ M₃)
    (h3 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ j k l : Fin 2, |(∂[j] (∂[l] (∂[k] ψ))) y| ≤ M₃)
    {y : ℝ^2} (hy1 : 0 < y 1) (hy : ‖y‖ < 1) :
    (∀ k l : Fin 2, |(∂[l] (∂[k] ψ)) y - (if k = l then 0 else mixedDerivAtOrigin ψ)| ≤
        2 * M₃ * ‖y‖) ∧
      ∀ k : Fin 2, |(∂[k] ψ) y - mixedDerivAtOrigin ψ * (if k = 0 then y 1 else y 0)| ≤
        4 * M₃ * ‖y‖ ^ 2 := by
  have hd2 : ∀ k l : Fin 2, ∀ z : ℝ^2, 0 < z 1 → DifferentiableAt ℝ (∂[l] (∂[k] ψ)) z :=
    fun k l z hz ↦ hψ.differentiableAt [l, k] (by simp) hz
  have hd1 : ∀ k : Fin 2, ∀ z : ℝ^2, 0 < z 1 → DifferentiableAt ℝ (∂[k] ψ) z :=
    fun k z hz ↦ hψ.differentiableAt [k] (by simp) hz
  have hlim2 : ∀ k l : Fin 2, Tendsto (∂[l] (∂[k] ψ)) (𝓝[upperHalfPlane] 0)
      (𝓝 (if k = l then 0 else mixedDerivAtOrigin ψ)) := by
    have h01 : Tendsto (∂[0] (∂[1] ψ)) (𝓝[upperHalfPlane] 0) (𝓝 (mixedDerivAtOrigin ψ)) :=
      tendsto_originLimit (hψ.exists_tendsto [0, 1] (by simp))
    intro k l
    fin_cases k <;> fin_cases l
    · exact hψ.tendsto_of_parity [0, 0] (by simp) (by decide)
    · refine h01.congr' (eventuallyEq_nhdsWithin_of_eqOn ?_)
      exact fun z hz ↦ (hψ.eqOn_comm [] (by simp) hz).symm
    · exact h01
    · exact hψ.tendsto_of_parity [1, 1] (by simp) (by decide)
  have hlim1 : ∀ k : Fin 2, Tendsto (∂[k] ψ) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    intro k
    fin_cases k
    · exact hψ.tendsto_x
    · exact hψ.tendsto_of_parity [1] (by simp) (by decide)
  -- the second derivatives
  have hsecond : ∀ k l : Fin 2, ∀ z : ℝ^2, 0 < z 1 → ‖z‖ < 1 →
      |(∂[l] (∂[k] ψ)) z - (if k = l then 0 else mixedDerivAtOrigin ψ)| ≤ 2 * M₃ * ‖z‖ := by
    intro k l z hz1 hz
    set a := if k = l then (0 : ℝ) else mixedDerivAtOrigin ψ
    have hl : Tendsto (fun w ↦ (∂[l] (∂[k] ψ)) w - a) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      have := (hlim2 k l).sub_const a
      rwa [show (if k = l then (0 : ℝ) else mixedDerivAtOrigin ψ) - a = 0 from sub_self _] at this
    have h := PDE.Analysis.abs_le_mul_pow_succ_of_partialDeriv_le
      (g := fun w ↦ (∂[l] (∂[k] ψ)) w - a)
      (r := 1) (m := 0) (fun w hw _ ↦ (hd2 k l w hw).sub_const a)
      hl hM₃ (fun w hw1 hw j ↦ by
        rw [partialDeriv_sub (hd2 k l w hw1) (differentiableAt_const a), partialDeriv_const,
          sub_zero, pow_zero, mul_one]
        exact h3 w hw1 hw j k l) hz1 hz
    simpa using h
  refine ⟨fun k l ↦ hsecond k l y hy1 hy, fun k ↦ ?_⟩
  set m := mixedDerivAtOrigin ψ
  have hlin : ∀ w : ℝ^2, DifferentiableAt ℝ (fun z : ℝ^2 ↦ m * (if k = 0 then z 1 else z 0)) w :=
    fun w ↦ by
      split_ifs
      · exact (differentiableAt_const m).mul
          (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
      · exact (differentiableAt_const m).mul
          (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have hlin0 : Tendsto (fun z : ℝ^2 ↦ m * (if k = 0 then z 1 else z 0)) (𝓝[upperHalfPlane] 0)
      (𝓝 0) := by
    have hc : Continuous fun z : ℝ^2 ↦ m * (if k = 0 then z 1 else z 0) := by
      split_ifs
      · exact continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous
      · exact continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := upperHalfPlane))
    simpa using this
  have h := PDE.Analysis.abs_le_mul_pow_succ_of_partialDeriv_le
    (g := fun w ↦ (∂[k] ψ) w - m * (if k = 0 then w 1 else w 0)) (r := 1) (m := 1)
    (fun w hw _ ↦ (hd1 k w hw).sub (hlin w))
    (by have h := (hlim1 k).sub hlin0; rw [sub_zero] at h; exact h)
    (by positivity : (0 : ℝ) ≤ 2 * M₃)
    (fun w hw1 hw l ↦ by
      rw [partialDeriv_sub (hd1 k w hw1) (hlin w), partialDeriv_const_mul_apply, pow_one]
      have hcoord : (∂[l] fun z : ℝ^2 ↦ if k = 0 then z 1 else z 0) w =
          if k = l then 0 else 1 := by
        fin_cases k <;> fin_cases l <;> simp [partialDeriv_coord]
      rw [hcoord]
      have := hsecond k l w hw1 hw
      split_ifs at this ⊢ <;> simpa using this) hy1 hy
  calc _ ≤ 2 * (2 * M₃) * ‖y‖ ^ (1 + 1) := h
    _ = 4 * M₃ * ‖y‖ ^ 2 := by ring

/-- **The Taylor bound of the potential of an `X₁` source at the origin**: there is `C` such that
for every `X₁` source `Ω` with `‖Ω‖_{X₁} ≤ M`, on `{x₁ > 0, |x| < 1}` the potential
`Φ = quadrantPotential Ω` has `|∂ₖΦ - m x₁₋ₖ| ≤ C M |x|³`, `m = mixedCoefficient Ω`: its Hessian is
`m (1 - δₖₗ) + O(M |x|²)` (`exists_hessian_expansion`) and its gradient tends to `0` at the origin
(`exists_decay_of_source`). -/
theorem exists_abs_partialDeriv_quadrantPotential_sub_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M → ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ k : Fin 2,
      |(∂[k] (quadrantPotential Ω)) y - mixedCoefficient Ω * (if k = 0 then y 1 else y 0)| ≤
        C * M * ‖y‖ ^ 3 := by
  obtain ⟨CH, hCH, hH⟩ := exists_hessian_expansion
  obtain ⟨Cd, hCd, hdec⟩ := exists_decay_of_source
  refine ⟨2 * CH, by positivity, fun Ω M h y hy1 hy k ↦ ?_⟩
  have hM := h.nonneg
  set Φ := quadrantPotential Ω
  set m := mixedCoefficient Ω
  have hΦ := h.isHalfPlaneStream.contDiffOn
  have hd1 : ∀ z : ℝ^2, 0 < z 1 → DifferentiableAt ℝ (∂[k] Φ) z := fun z hz ↦
    ((hΦ.contDiffAt (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hz)).partialDeriv k
      (by norm_num : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hlin : ∀ w : ℝ^2, DifferentiableAt ℝ (fun z : ℝ^2 ↦ m * (if k = 0 then z 1 else z 0)) w :=
    fun w ↦ by
      split_ifs
      · exact (differentiableAt_const m).mul
          (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
      · exact (differentiableAt_const m).mul
          (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have hlin0 : Tendsto (fun z : ℝ^2 ↦ m * (if k = 0 then z 1 else z 0)) (𝓝[upperHalfPlane] 0)
      (𝓝 0) := by
    have hc : Continuous fun z : ℝ^2 ↦ m * (if k = 0 then z 1 else z 0) := by
      split_ifs
      · exact continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous
      · exact continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := upperHalfPlane))
    simpa using this
  -- the gradient tends to zero at the origin
  have hlimΦ : Tendsto (∂[k] Φ) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    have hb : ∀ z : ℝ^2, 0 < z 1 → |(∂[k] Φ) z| ≤ Cd * M * ‖z‖ := by
      intro z hz
      have hρ : (1 + ‖z‖) ^ (-(1 / 32) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by norm_num)
      have h0 : |z 0| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z 0
      have h1 : z 1 ≤ ‖z‖ := (le_abs_self _).trans (by simpa using PiLp.norm_apply_le z 1)
      obtain ⟨-, hv, hu, -⟩ := hdec h z hz
      have hCM : 0 ≤ Cd * M := by positivity
      fin_cases k
      · calc _ ≤ Cd * M * z 1 * (1 + ‖z‖) ^ (-(1 / 32) : ℝ) := hu
          _ ≤ Cd * M * z 1 * 1 := mul_le_mul_of_nonneg_left hρ (mul_nonneg hCM hz.le)
          _ ≤ Cd * M * ‖z‖ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h1 hCM
      · calc _ ≤ Cd * M * |z 0| * (1 + ‖z‖) ^ (-(1 / 32) : ℝ) := hv
          _ ≤ Cd * M * |z 0| * 1 :=
            mul_le_mul_of_nonneg_left hρ (mul_nonneg hCM (abs_nonneg _))
          _ ≤ Cd * M * ‖z‖ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h0 hCM
    have hlim : Tendsto (fun z : ℝ^2 ↦ Cd * M * ‖z‖) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      have hc : Continuous fun z : ℝ^2 ↦ Cd * M * ‖z‖ := by fun_prop
      have := (hc.tendsto (0 : ℝ^2)).mono_left (nhdsWithin_le_nhds (s := upperHalfPlane))
      rwa [norm_zero, mul_zero] at this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Real.norm_eq_abs]
    exact hb z hz
  have hg := PDE.Analysis.abs_le_mul_pow_succ_of_partialDeriv_le
    (g := fun w ↦ (∂[k] Φ) w - m * (if k = 0 then w 1 else w 0)) (r := 1) (m := 2)
    (fun w hw _ ↦ (hd1 w hw).sub (hlin w))
    (by have h := hlimΦ.sub hlin0; rw [sub_zero] at h; exact h)
    (by positivity : (0 : ℝ) ≤ CH * M)
    (fun w hw1 hw l ↦ by
      rw [partialDeriv_sub (hd1 w hw1) (hlin w), partialDeriv_const_mul_apply]
      have hcoord : (∂[l] fun z : ℝ^2 ↦ if k = 0 then z 1 else z 0) w =
          if k = l then 0 else 1 := by
        fin_cases k <;> fin_cases l <;> simp [partialDeriv_coord]
      rw [hcoord]
      have hm : min (‖w‖ ^ 2) 1 = ‖w‖ ^ 2 :=
        min_eq_left (by nlinarith [norm_nonneg w])
      have := (hH h).2 w hw1 k l
      rw [hm] at this
      simpa using this) hy1 hy
  calc _ ≤ 2 * (CH * M) * ‖y‖ ^ (2 + 1) := hg
    _ = 2 * CH * M * ‖y‖ ^ 3 := by ring

/-! ### The expansion -/

/-- **The Taylor bounds of the half-plane stream of an `X₁` source**: there is `C` such that for
every `X₁` source `Ω` with `‖Ω‖_{X₁} ≤ M` and every half-plane stream `ψ` of `Ω`, `ψ_xy(0) = c_Ω`
(the mixed coefficient) and on `{x₁ > 0, |x| < 1}` the second derivatives of `ψ` are at most
`C M`, `|D²ψ - c_Ω (1 - δₖₗ)| ≤ 2 C M |x|` and `|∂ₖψ - c_Ω x₁₋ₖ| ≤ 4 C M |x|²`: these are the
hypotheses of `exists_rescaledVelocity_sub_planarStreamVelocity_expansion` with `M₂ = M₃ = C M`.
The stream is the quadrant potential on the closed upper half-plane (`IsHalfPlaneStream.eqOn`),
whose Hessian expansion is `exists_hessian_expansion`. -/
theorem exists_taylor_of_isSource : ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃Ω ψ : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M →
    IsHalfPlaneStream Ω ψ → mixedDerivAtOrigin ψ = mixedCoefficient Ω ∧
      ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 →
        (∀ k l : Fin 2, |(∂[l] (∂[k] ψ)) y| ≤ C * M) ∧
        (∀ k l : Fin 2, |(∂[l] (∂[k] ψ)) y - (if k = l then 0 else mixedDerivAtOrigin ψ)| ≤
          2 * (C * M) * ‖y‖) ∧
        ∀ k : Fin 2, |(∂[k] ψ) y - mixedDerivAtOrigin ψ * (if k = 0 then y 1 else y 0)| ≤
          4 * (C * M) * ‖y‖ ^ 2 := by
  obtain ⟨CH, hCH, hH⟩ := exists_hessian_expansion
  obtain ⟨CΦ, hCΦ, hΦT⟩ := exists_abs_partialDeriv_quadrantPotential_sub_le
  refine ⟨66 + CH + CΦ, by positivity, fun Ω ψ M h hψ ↦ ?_⟩
  have hM := h.nonneg
  set Φ := quadrantPotential Ω with hΦdef
  set m := mixedCoefficient Ω with hmdef
  have hm : |m| ≤ 66 * M :=
    (abs_coefficients_le hM h.continuousOn h.odd
      ((weightedNorm_growWeight_le_sourceNorm Ω).trans h.norm_le)).1
  -- `ψ = Φ` on the closed upper half-plane, so their derivatives agree on the open one
  have heq := hψ.eqOn h.isHalfPlaneStream
  have hev : ∀ z : ℝ^2, 0 < z 1 → ψ =ᶠ[𝓝 z] Φ := fun z hz ↦
    Filter.eventuallyEq_of_mem (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hz) heq
  have hd1 : ∀ z : ℝ^2, 0 < z 1 → ∀ k : Fin 2, (∂[k] ψ) z = (∂[k] Φ) z := fun z hz k ↦
    partialDeriv_congr_nhds k (hev z hz)
  have hd2 : ∀ z : ℝ^2, 0 < z 1 → ∀ k l : Fin 2, (∂[l] (∂[k] ψ)) z = (∂[l] (∂[k] Φ)) z := by
    intro z hz k l
    refine partialDeriv_congr_nhds l ?_
    filter_upwards [isOpen_upperHalfPlane.mem_nhds (show z ∈ upperHalfPlane from hz)] with w hw
    exact hd1 w hw k
  have hite : ∀ (k l : Fin 2), (if k = l then (0 : ℝ) else m) = m * (if k = l then 0 else 1) :=
    fun k l ↦ by split_ifs <;> simp
  -- the mixed jet
  have hmψ : mixedDerivAtOrigin ψ = m := by
    have : (𝓝[upperHalfPlane] (0 : ℝ^2)).NeBot := Boussinesq.neBot_upperHalfPlane
    have hlim : Tendsto (fun z : ℝ^2 ↦ CH * M * ‖z‖ ^ 2) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      have hc : Continuous fun z : ℝ^2 ↦ CH * M * ‖z‖ ^ 2 := by fun_prop
      have := (hc.tendsto (0 : ℝ^2)).mono_left (nhdsWithin_le_nhds (s := upperHalfPlane))
      rwa [norm_zero, zero_pow two_ne_zero, mul_zero] at this
    have ht : Tendsto (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ)) (𝓝[upperHalfPlane] 0) (𝓝 m) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ hlim)
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h1 := (hH h).2 z hz 1 0
      simp only [one_ne_zero, ite_false, mul_one] at h1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, hd2 z hz 1 0]
      exact h1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    exact originLimit_eq_of_tendsto ht
  refine ⟨hmψ, fun y hy1 hy ↦ ?_⟩
  rw [hmψ]
  have hn := norm_nonneg y
  have hy2 : ‖y‖ ^ 2 ≤ ‖y‖ := by nlinarith
  have hy3 : ‖y‖ ^ 3 ≤ ‖y‖ ^ 2 := pow_le_pow_of_le_one hn hy.le (by norm_num)
  have hH2 : ∀ k l : Fin 2, |(∂[l] (∂[k] ψ)) y - (if k = l then 0 else m)| ≤ CH * M * ‖y‖ ^ 2 := by
    intro k l
    rw [hd2 y hy1 k l, hite]
    exact ((hH h).2 y hy1 k l).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have hC : CH * M ≤ (66 + CH + CΦ) * M := by nlinarith
  have hC' : CΦ * M ≤ (66 + CH + CΦ) * M := by nlinarith
  refine ⟨fun k l ↦ ?_, fun k l ↦ ?_, fun k ↦ ?_⟩
  · have h1 := hH2 k l
    have h2 : |(if k = l then (0 : ℝ) else m)| ≤ 66 * M := by split_ifs <;> simp [hm, hM]
    have := abs_sub_abs_le_abs_sub ((∂[l] (∂[k] ψ)) y) (if k = l then (0 : ℝ) else m)
    have : CH * M * ‖y‖ ^ 2 ≤ CH * M := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hn hy.le)
    nlinarith
  · calc _ ≤ CH * M * ‖y‖ ^ 2 := hH2 k l
      _ ≤ CH * M * ‖y‖ := mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ ≤ 2 * ((66 + CH + CΦ) * M) * ‖y‖ := by
        refine mul_le_mul_of_nonneg_right ?_ hn
        have : 0 ≤ (66 + CH + CΦ) * M := by positivity
        linarith
  · rw [hd1 y hy1 k]
    calc _ ≤ CΦ * M * ‖y‖ ^ 3 := hΦT h y hy1 hy k
      _ ≤ CΦ * M * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hy3 (by positivity)
      _ ≤ 4 * ((66 + CH + CΦ) * M) * ‖y‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have : 0 ≤ (66 + CH + CΦ) * M := by positivity
        linarith

/-- **The algebra of the expansion** at one point: for the second derivatives `A i j = ∂ⱼ∂ᵢP` of
the near stream and `B i j = ∂ⱼ∂ᵢψ` of the planar stream, `P₀ = ∂₀P`, `P₁ = ∂₁P`, the value `P`,
the factor `w = r^{-1/2}` and its derivative `∂₁w = (c/2) w³`, the four entries of the gradient of
`u - u_2D - s (x₀, -x₁) - (0, (c m/2) x₁²)`, `s = -m_D`, are at most `K n²` with
`K = X + c N + 8 c² |m| + c N' + 24 c² N''`, from the bounds `|A - B - m_D (1 - δ)| ≤ X n²`,
`|A - m (1 - δ)| ≤ N n`, `|P₀ - m x₁| ≤ N' n²`, `|P| ≤ N'' n²` and the expansion of `w`. -/
private theorem abs_expansion_le {c m mD w n z1 P P0 P1 X N N' N'' : ℝ}
    {A B : Fin 2 → Fin 2 → ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) (hz1 : |z1| ≤ n) (hcn : c * n ≤ 1 / 8)
    (hD : ∀ i j, |A i j - B i j - mD * (if i = j then 0 else 1)| ≤ X * n ^ 2)
    (hA : ∀ i j, |A i j - m * (if i = j then 0 else 1)| ≤ N * n)
    (hP0 : |P0 - m * z1| ≤ N' * n ^ 2) (hP : |P| ≤ N'' * n ^ 2)
    (hw1 : |w - 1| ≤ c * n) (he : |w - 1 - c / 2 * z1| ≤ 4 * c ^ 2 * n ^ 2)
    (hw3 : |w ^ 3 - 1| ≤ 8 * c * n) (hw0 : 0 ≤ w) (hw2 : w ≤ 2) :
    |-(A 1 0 * w + P1 * 0) + c / 2 * (P0 * w ^ 3 + P * (3 * w ^ 2 * 0)) + B 1 0 + mD| ≤
        (X + c * N + 8 * c ^ 2 * |m| + c * N' + 24 * c ^ 2 * N'') * n ^ 2 ∧
      |-(A 1 1 * w + P1 * (c / 2 * w ^ 3)) +
          c / 2 * (P1 * w ^ 3 + P * (3 * w ^ 2 * (c / 2 * w ^ 3))) + B 1 1| ≤
        (X + c * N + 8 * c ^ 2 * |m| + c * N' + 24 * c ^ 2 * N'') * n ^ 2 ∧
      |A 0 0 * w + P0 * 0 - B 0 0| ≤
        (X + c * N + 8 * c ^ 2 * |m| + c * N' + 24 * c ^ 2 * N'') * n ^ 2 ∧
      |A 0 1 * w + P0 * (c / 2 * w ^ 3) - B 0 1 - (mD + c * m * z1)| ≤
        (X + c * N + 8 * c ^ 2 * |m| + c * N' + 24 * c ^ 2 * N'') * n ^ 2 := by
  have hX : 0 ≤ X * n ^ 2 := (abs_nonneg _).trans (hD 0 0)
  have hN : 0 ≤ N * n := (abs_nonneg _).trans (hA 0 0)
  have hN' : 0 ≤ N' * n ^ 2 := (abs_nonneg _).trans hP0
  have hN'' : 0 ≤ N'' * n ^ 2 := (abs_nonneg _).trans hP
  have hw3' : w ^ 3 ≤ 2 := by
    have := (abs_le.1 hw3).2; nlinarith
  have hw30 : 0 ≤ w ^ 3 := pow_nonneg hw0 3
  have hw5 : w ^ 2 * w ^ 3 ≤ 32 := by
    have : w ^ 2 ≤ 4 := by nlinarith
    nlinarith
  set e := w - 1 - c / 2 * z1 with hedef
  have hm := abs_nonneg m
  -- the common bounds of the pieces
  have t1 : ∀ i j, |(A i j - m * (if i = j then 0 else 1)) * (w - 1)| ≤ c * N * n ^ 2 := by
    intro i j
    rw [abs_mul]
    calc _ ≤ N * n * (c * n) := mul_le_mul (hA i j) hw1 (abs_nonneg _) hN
      _ = c * N * n ^ 2 := by ring
  have t2 : |m * e| ≤ 4 * c ^ 2 * |m| * n ^ 2 := by
    rw [abs_mul]
    calc _ ≤ |m| * (4 * c ^ 2 * n ^ 2) := mul_le_mul_of_nonneg_left he hm
      _ = 4 * c ^ 2 * |m| * n ^ 2 := by ring
  have t3 : |c / 2 * (P0 - m * z1) * w ^ 3| ≤ c * N' * n ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / 2), abs_of_nonneg hw30]
    calc _ ≤ c / 2 * (N' * n ^ 2) * 2 := by gcongr
      _ = c * N' * n ^ 2 := by ring
  have t4 : |c / 2 * m * z1 * (w ^ 3 - 1)| ≤ 4 * c ^ 2 * |m| * n ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / 2)]
    calc _ ≤ c / 2 * |m| * n * (8 * c * n) := by gcongr
      _ = 4 * c ^ 2 * |m| * n ^ 2 := by ring
  have t5 : |3 * c ^ 2 / 4 * P * (w ^ 2 * w ^ 3)| ≤ 24 * c ^ 2 * N'' * n ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * c ^ 2 / 4),
      abs_of_nonneg (by positivity : 0 ≤ w ^ 2 * w ^ 3)]
    calc _ ≤ 3 * c ^ 2 / 4 * (N'' * n ^ 2) * 32 := by gcongr
      _ = 24 * c ^ 2 * N'' * n ^ 2 := by ring
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have hcN : 0 ≤ c * N * n ^ 2 := by
    have : 0 ≤ c * (N * n) * n := mul_nonneg (mul_nonneg hc hN) hn
    calc (0 : ℝ) ≤ c * (N * n) * n := this
      _ = c * N * n ^ 2 := by ring
  have hcN' : 0 ≤ c * N' * n ^ 2 := by
    calc (0 : ℝ) ≤ c * (N' * n ^ 2) := mul_nonneg hc hN'
      _ = c * N' * n ^ 2 := by ring
  have hcm : 0 ≤ c ^ 2 * |m| * n ^ 2 := by positivity
  have hcN'' : 0 ≤ c ^ 2 * N'' * n ^ 2 := by
    calc (0 : ℝ) ≤ c ^ 2 * (N'' * n ^ 2) := mul_nonneg hc2 hN''
      _ = c ^ 2 * N'' * n ^ 2 := by ring
  have d10 : |A 1 0 - B 1 0 - mD| ≤ X * n ^ 2 := by simpa using hD 1 0
  have d01 : |A 0 1 - B 0 1 - mD| ≤ X * n ^ 2 := by simpa using hD 0 1
  have d00 : |A 0 0 - B 0 0| ≤ X * n ^ 2 := by simpa using hD 0 0
  have d11 : |A 1 1 - B 1 1| ≤ X * n ^ 2 := by simpa using hD 1 1
  have s10 : |(A 1 0 - m) * (w - 1)| ≤ c * N * n ^ 2 := by simpa using t1 1 0
  have s01 : |(A 0 1 - m) * (w - 1)| ≤ c * N * n ^ 2 := by simpa using t1 0 1
  have s00 : |A 0 0 * (w - 1)| ≤ c * N * n ^ 2 := by simpa using t1 0 0
  have s11 : |A 1 1 * (w - 1)| ≤ c * N * n ^ 2 := by simpa using t1 1 1
  have a2 := abs_le.1 t2
  have a3 := abs_le.1 t3
  have a4 := abs_le.1 t4
  have a5 := abs_le.1 t5
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e0 : -(A 1 0 * w + P1 * 0) + c / 2 * (P0 * w ^ 3 + P * (3 * w ^ 2 * 0)) + B 1 0 + mD =
        -(A 1 0 - B 1 0 - mD) - (A 1 0 - m) * (w - 1) - m * e +
          c / 2 * (P0 - m * z1) * w ^ 3 + c / 2 * m * z1 * (w ^ 3 - 1) := by
      simp only [hedef]; ring
    rw [e0]
    have b1 := abs_le.1 d10
    have b2 := abs_le.1 s10
    rw [abs_le]
    constructor <;> linarith
  · have e1 : -(A 1 1 * w + P1 * (c / 2 * w ^ 3)) +
          c / 2 * (P1 * w ^ 3 + P * (3 * w ^ 2 * (c / 2 * w ^ 3))) + B 1 1 =
        -(A 1 1 - B 1 1) - A 1 1 * (w - 1) + 3 * c ^ 2 / 4 * P * (w ^ 2 * w ^ 3) := by
      ring
    rw [e1]
    have b1 := abs_le.1 d11
    have b2 := abs_le.1 s11
    rw [abs_le]
    constructor <;> linarith
  · have e2 : A 0 0 * w + P0 * 0 - B 0 0 = (A 0 0 - B 0 0) + A 0 0 * (w - 1) := by ring
    rw [e2]
    have b1 := abs_le.1 d00
    have b2 := abs_le.1 s00
    rw [abs_le]
    constructor <;> linarith
  · have e3 : A 0 1 * w + P0 * (c / 2 * w ^ 3) - B 0 1 - (mD + c * m * z1) =
        (A 0 1 - B 0 1 - mD) + (A 0 1 - m) * (w - 1) + m * e +
          c / 2 * (P0 - m * z1) * w ^ 3 + c / 2 * m * z1 * (w ^ 3 - 1) := by
      simp only [hedef]; ring
    rw [e3]
    have b1 := abs_le.1 d01
    have b2 := abs_le.1 s01
    rw [abs_le]
    constructor <;> linarith

/-- The constant of the expansion: `K ≤ 2 C₀ E` with `C₀ = 8000 + 200 C_H + 200 C_Φ`. -/
private theorem expansion_constant_le {c m MD M₂ M₃ CH CΦ : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hMD : 0 ≤ MD) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hCH : 0 ≤ CH) (hCΦ : 0 ≤ CΦ)
    (hmb : |m| ≤ M₂ + 66 * MD) :
    CH * MD + c ^ 2 * |m| + c * (2 * M₃ + CH * MD + c ^ 2 * |m|) + 8 * c ^ 2 * |m| +
        c * (4 * M₃ + CΦ * MD + c ^ 2 * |m|) +
        24 * c ^ 2 * (2 * (|m| + (4 * M₃ + CΦ * MD + c ^ 2 * |m|))) ≤
      2 * (8000 + 200 * CH + 200 * CΦ) * (MD + c * (M₂ + M₃ + MD)) := by
  have hmm := abs_nonneg m
  have hc2 : c ^ 2 ≤ c := by nlinarith
  have hcm : c * |m| ≤ c * (M₂ + 66 * MD) := mul_le_mul_of_nonneg_left hmb hc
  have hcm2 : c ^ 2 * |m| ≤ c * |m| := mul_le_mul_of_nonneg_right hc2 hmm
  have hcm3 : c * (c ^ 2 * |m|) ≤ c * |m| := by
    have : c ^ 2 * |m| ≤ |m| := by nlinarith
    exact mul_le_mul_of_nonneg_left this hc
  have hcm4 : c ^ 2 * (c ^ 2 * |m|) ≤ c * |m| := by
    have : c ^ 2 * |m| ≤ |m| := by nlinarith
    exact (mul_le_mul_of_nonneg_left this (sq_nonneg c)).trans hcm2
  have q3 : c ^ 2 * M₃ ≤ c * M₃ := mul_le_mul_of_nonneg_right hc2 hM₃
  have q4 : c ^ 2 * (CΦ * MD) ≤ c * (CΦ * MD) :=
    mul_le_mul_of_nonneg_right hc2 (mul_nonneg hCΦ hMD)
  have r1 : 0 ≤ CH * MD := mul_nonneg hCH hMD
  have r2 : 0 ≤ CH * (c * MD) := mul_nonneg hCH (mul_nonneg hc hMD)
  have r3 : 0 ≤ CΦ * MD := mul_nonneg hCΦ hMD
  have r4 : 0 ≤ CΦ * (c * MD) := mul_nonneg hCΦ (mul_nonneg hc hMD)
  have r5 : 0 ≤ c * M₂ := mul_nonneg hc hM₂
  have r6 : 0 ≤ c * M₃ := mul_nonneg hc hM₃
  have r7 : 0 ≤ c * MD := mul_nonneg hc hMD
  have r8 : 0 ≤ CH * (c * M₂) := mul_nonneg hCH r5
  have r9 : 0 ≤ CH * (c * M₃) := mul_nonneg hCH r6
  have r10 : 0 ≤ CΦ * (c * M₂) := mul_nonneg hCΦ r5
  have r11 : 0 ≤ CΦ * (c * M₃) := mul_nonneg hCΦ r6
  have r12 : 0 ≤ CH * (c * MD) := r2
  have r13 : 0 ≤ CΦ * (c * MD) := r4
  linarith

/-- A continuous function vanishing at the origin tends to `0` within the upper half-plane. -/
private theorem tendsto_upperHalfPlane_zero {g : ℝ^2 → ℝ} (hg : Continuous g) (h0 : g 0 = 0) :
    Tendsto g (𝓝[upperHalfPlane] 0) (𝓝 0) := by
  simpa [h0] using (hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := upperHalfPlane))

/-- Near the origin, the open upper half-plane lies in the open unit disc. -/
private theorem eventually_upperHalfPlane_unit :
    ∀ᶠ z in 𝓝[upperHalfPlane] (0 : ℝ^2), 0 < z 1 ∧ ‖z‖ < 1 := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (one_pos : (0 : ℝ) < 1)))]
    with z hz1 hzb
  exact ⟨hz1, mem_ball_zero_iff.1 hzb⟩

/-- The near stream of a rescaled stream vanishes at the origin. -/
private theorem nearStream_apply_zero {c S : ℝ} {f φ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S f φ) : nearStream c φ 0 = 0 := by
  have hc := hS.scale_pos
  have h := eq_mul_inverseFactor hc φ (x := 0) (by simpa using (cutoffRadius_pos hc 4).le)
  have hw0 : inverseFactor c 0 = 1 := by
    simp [inverseFactor, integratingFactor, radius]
  have hφ0 : φ 0 = 0 := hS.stream.boundary 0 (Or.inl (by simp))
  rw [hw0, mul_one, hφ0] at h
  exact h.symm

/-- The derivatives of the correction `Ψ₂ = -(3/4) c² m κ`, `m = φ_xy(0)`, on the unit disc. -/
private theorem abs_partialDeriv_streamCorrection_le (c : ℝ) (φ : ℝ^2 → ℝ) {z : ℝ^2}
    (hz : ‖z‖ < 1) :
    (∀ k : Fin 2, |(∂[k] (streamCorrection c φ)) z| ≤
      c ^ 2 * |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| * ‖z‖ ^ 3) ∧
    ∀ k l : Fin 2, |(∂[l] (∂[k] (streamCorrection c φ))) z| ≤
      c ^ 2 * |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| * ‖z‖ ^ 2 := by
  set Ψ₂ := streamCorrection c φ
  set m := (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0
  set a : ℝ := -(3 / 4 * c ^ 2 * m) with ha
  have hΨ₂1 : ∀ k : Fin 2, ∂[k] Ψ₂ = fun z ↦ a * (∂[k] correctionProfile) z := fun k ↦ by
    funext z
    exact partialDeriv_const_mul_apply a correctionProfile k z
  obtain ⟨hκ1, hκ2⟩ := abs_partialDeriv_correctionProfile_le hz
  have hab : |a| ≤ c ^ 2 * |m| := by
    rw [ha, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4),
      abs_of_nonneg (sq_nonneg c)]
    have : 0 ≤ c ^ 2 * |m| := mul_nonneg (sq_nonneg c) (abs_nonneg m)
    linarith
  refine ⟨fun k ↦ ?_, fun k l ↦ ?_⟩
  · rw [hΨ₂1 k, abs_mul]
    exact mul_le_mul hab (hκ1 k) (abs_nonneg _) (by positivity)
  · rw [hΨ₂1 k, partialDeriv_const_mul_apply, abs_mul]
    exact mul_le_mul hab (hκ2 k l) (abs_nonneg _) (by positivity)

/-- `m = φ_xy(0)` is `m_ψ + m_D` when `∂ₓ∂ᵧψ → m_ψ` and `|∂ₓ∂ᵧΦ - m_D| ≤ K |x|²` at the origin
and `P - ψ = Φ + Ψ₂` for `P = nearStream c φ`: the limits of `∂ₓ∂ᵧP` at the origin. -/
private theorem mixedDeriv_eq_add_of_nearStream {c S mψ mD K : ℝ} {f φ ψ Φ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S f φ)
    (htψ : Tendsto (∂[0] (∂[1] ψ)) (𝓝[upperHalfPlane] 0) (𝓝 mψ))
    (hΦ2 : ∀ z : ℝ^2, 0 < z 1 → ‖z‖ < 1 →
      |(∂[0] (∂[1] Φ)) z - mD * (if (1 : Fin 2) = 0 then 0 else 1)| ≤ K * ‖z‖ ^ 2)
    (hcmp : ∀ z : ℝ^2, 0 < z 1 → (∂[0] (∂[1] (nearStream c φ))) z - (∂[0] (∂[1] ψ)) z =
      (∂[0] (∂[1] Φ)) z + (∂[0] (∂[1] (streamCorrection c φ))) z) :
    (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 = mψ + mD := by
  have hc := hS.scale_pos
  have hφ2 := hS.stream.contDiff
  have hΨ₂b := fun z (hz : ‖z‖ < 1) ↦ abs_partialDeriv_streamCorrection_le c φ hz
  have hball := eventually_upperHalfPlane_unit
  set P := nearStream c φ
  set Ψ₂ := streamCorrection c φ
  set m := (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0
  have hM2 := contDiff_mainStream hc hφ2
  have hK2 := contDiff_streamCorrection c φ 2
  have hP2 : ContDiff ℝ 2 P := contDiff_nearStream hc hφ2
  have hd1 : ∀ g : ℝ^2 → ℝ, ContDiff ℝ 2 g → ∀ i : Fin 2, Differentiable ℝ (∂[i] g) :=
    fun g hg i ↦ (hg.partialDeriv i (k := 1)).differentiable (by norm_num)
  have hval : (∂[0] (∂[1] P)) 0 = m := by
    have e1 : ∂[(1 : Fin 2)] P =
        fun z ↦ (∂[(1 : Fin 2)] (mainStream c φ)) z + (∂[(1 : Fin 2)] Ψ₂) z := by
      funext z
      exact partialDeriv_add (hM2.differentiable (by norm_num) z)
        (hK2.differentiable (by norm_num) z)
    rw [e1, partialDeriv_add (hd1 _ hM2 1 0) (hd1 _ hK2 1 0), mixedDeriv_mainStream_zero hS]
    have h0 := (hΨ₂b 0 (by simp)).2 1 0
    rw [norm_zero] at h0
    have : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] Ψ₂)) 0 = 0 := by
      have h00 : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [h00, mul_zero] at h0
      exact abs_nonpos_iff.1 h0
    rw [this, add_zero]
  have hL1 : Tendsto (∂[0] (∂[1] P)) (𝓝[upperHalfPlane] 0) (𝓝 m) := by
    have hcont : Continuous (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] P)) :=
      ((hP2.partialDeriv 1 (k := 1)).partialDeriv 0 (k := 0)).continuous
    rw [← hval]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hΦl : Tendsto (∂[0] (∂[1] Φ)) (𝓝[upperHalfPlane] 0) (𝓝 mD) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_
      (tendsto_upperHalfPlane_zero (g := fun z : ℝ^2 ↦ K * ‖z‖ ^ 2) (by fun_prop) (by simp)))
    filter_upwards [hball] with z hz
    have := hΦ2 z hz.1 hz.2
    simp only [one_ne_zero, ite_false, mul_one] at this
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  have hKl : Tendsto (∂[0] (∂[1] Ψ₂)) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_upperHalfPlane_zero
      (g := fun z : ℝ^2 ↦ c ^ 2 * |m| * ‖z‖ ^ 2) (by fun_prop) (by simp))
    filter_upwards [hball] with z hz
    rw [Real.norm_eq_abs]
    exact (hΨ₂b z hz.2).2 1 0
  have hL2 : Tendsto (∂[0] (∂[1] P)) (𝓝[upperHalfPlane] 0) (𝓝 (mψ + mD)) := by
    have h := (htψ.add hΦl).add hKl
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hball] with z hz
    have := hcmp z hz.1
    change (∂[0] (∂[1] ψ)) z + (∂[0] (∂[1] Φ)) z + (∂[0] (∂[1] Ψ₂)) z = (∂[0] (∂[1] P)) z
    linarith
  have : (𝓝[upperHalfPlane] (0 : ℝ^2)).NeBot :=
    Boussinesq.neBot_upperHalfPlane_axis.mono (nhdsWithin_mono _ inter_subset_left)
  exact tendsto_nhds_unique hL1 hL2

/-- The cubic Taylor bound `|P - m x₀x₁| ≤ 2 N' |x|³` on the half disc of a `C²` function `P`
vanishing at the origin with `|∂ₖP - m x₁₋ₖ| ≤ N' |x|²` there. -/
private theorem abs_sub_mul_coord_le {P : ℝ^2 → ℝ} {m N' : ℝ} (hP2 : ContDiff ℝ 2 P)
    (hP0 : P 0 = 0) (hN' : 0 ≤ N')
    (hPk : ∀ z : ℝ^2, 0 < z 1 → ‖z‖ < 1 → ∀ k : Fin 2,
      |(∂[k] P) z - m * (if k = 0 then z 1 else z 0)| ≤ N' * ‖z‖ ^ 2)
    {z : ℝ^2} (hz1 : 0 < z 1) (hz : ‖z‖ < 1) : |P z - m * (z 0 * z 1)| ≤ 2 * N' * ‖z‖ ^ 3 := by
  have hdq : ∀ w : ℝ^2, DifferentiableAt ℝ (fun w : ℝ^2 ↦ m * (w 0 * w 1)) w := fun w ↦
    ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 w 0).differentiableAt.mul
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 w 1).differentiableAt).const_mul m
  have hpq : ∀ (k : Fin 2) (w : ℝ^2), (∂[k] fun w : ℝ^2 ↦ m * (w 0 * w 1)) w =
      m * (if k = 0 then w 1 else w 0) := fun k w ↦ by
    rw [partialDeriv_const_mul_apply,
      partialDeriv_mul (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 w 0).differentiableAt
        (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 w 1).differentiableAt,
      partialDeriv_coord, partialDeriv_coord]
    fin_cases k <;> simp
  have h := PDE.Analysis.abs_le_mul_pow_succ_of_partialDeriv_le
    (g := fun w ↦ P w - m * (w 0 * w 1)) (r := 1) (m := 2)
    (fun w _ _ ↦ (hP2.differentiable (by norm_num) w).sub (hdq w))
    (by
      have hc' : Continuous fun w : ℝ^2 ↦ P w - m * (w 0 * w 1) :=
        hP2.continuous.sub (continuous_const.mul
          ((EuclideanSpace.proj (0 : Fin 2)).continuous.mul
            (EuclideanSpace.proj (1 : Fin 2)).continuous))
      have := (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {w : ℝ^2 | 0 < w 1}))
      simpa [hP0] using this)
    hN'
    (fun w hw1 hw k ↦ by
      rw [partialDeriv_sub (f := P) (g := fun w : ℝ^2 ↦ m * (w 0 * w 1))
        (hP2.differentiable (by norm_num) w) (hdq w), hpq]
      exact hPk w hw1 hw k) hz1 hz
  calc _ ≤ 2 * N' * ‖z‖ ^ (2 + 1) := h
    _ = _ := by norm_num

/-- **The Taylor bounds of the near stream** `P = Ψ + Ψ₂` of a rescaled stream `φ` of `f` at
the origin, under the hypotheses of `exists_rescaledVelocity_sub_planarStreamVelocity_expansion`
with its constants: `m = φ_xy(0)` is `ψ_xy(0) + c_D` (the mixed jet of the planar stream plus the
mixed coefficient of the error source `D = Ω - f`), `|m| ≤ M₂ + 66 M_D`, and on
`{x₁ > 0, |x| < 1}` the derivatives of `P - ψ` are those of `(-Δ)⁻¹D + Ψ₂`, the Hessian of
`P - ψ` is `c_D (1 - δₖₗ) + O((C_H M_D + c² |m|) |x|²)`, the Hessian of `P` is
`m (1 - δₖₗ) + O(N |x|)`, its gradient `m (x₁, x₀) + O(N' |x|²)` and
`P = m x₀ x₁ + O(N' |x|³)`, with `N = 2 M₃ + C_H M_D + c² |m|` and
`N' = 4 M₃ + C_Φ M_D + c² |m|`. -/
theorem nearStream_taylor {νW CW CΦ CH : ℝ} (hCW : 0 ≤ CW) (hCΦ : 0 ≤ CΦ)
    (hCH : 0 ≤ CH)
    (hW : ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < νW →
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x) ≤ ENNReal.ofReal M →
      (∀ y : ℝ^2, 0 < y 1 → |ω y| ≤ M * ‖y‖) →
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (mainSource c ω φ x - ω x)) ≤
          ENNReal.ofReal (CW * c * S * M) ∧
        sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * mainSource c ω φ x) ≤
          ENNReal.ofReal (CW * M))
    (hΦT : ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M → ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 →
      ∀ k : Fin 2, |(∂[k] (quadrantPotential Ω)) y -
        mixedCoefficient Ω * (if k = 0 then y 1 else y 0)| ≤ CΦ * M * ‖y‖ ^ 3)
    (hH : ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M →
      (∀ x : ℝ^2, 0 < x 1 → ‖x‖ ≤ 1 → ∀ k l : Fin 2,
        |(∂[l] (∂[k] (quadrantPotential Ω))) x - (mixedCoefficient Ω * (if k = l then 0 else 1) +
          quarticCoefficient Ω * quarticHessian k l x)| ≤ CH * M * ‖x‖ ^ (5 / 2 : ℝ)) ∧
      ∀ x : ℝ^2, 0 < x 1 → ∀ k l : Fin 2,
        |(∂[l] (∂[k] (quadrantPotential Ω))) x - mixedCoefficient Ω * (if k = l then 0 else 1)| ≤
          CH * M * min (‖x‖ ^ 2) 1)
    {c S M MD M₂ M₃ : ℝ} {f φ ψ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S f φ) (hcS : c * (1 + S) < min νW (1 / 512))
    (hM0 : 0 ≤ M) (hw2 : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤ ENNReal.ofReal M)
    (hlin : ∀ y : ℝ^2, 0 < y 1 → |f y| ≤ M * ‖y‖)
    (hD : IsSource (fun z ↦ mainSource c f φ z - f z) MD)
    (hψ : IsHalfPlaneStream f ψ) (hM₃ : 0 ≤ M₃)
    (h2 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ k l : Fin 2, |(∂[l] (∂[k] ψ)) y| ≤ M₂)
    (hT2 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ k l : Fin 2,
      |(∂[l] (∂[k] ψ)) y - (if k = l then 0 else mixedDerivAtOrigin ψ)| ≤ 2 * M₃ * ‖y‖)
    (hT1 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ k : Fin 2,
      |(∂[k] ψ) y - mixedDerivAtOrigin ψ * (if k = 0 then y 1 else y 0)| ≤ 4 * M₃ * ‖y‖ ^ 2) :
    (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 = mixedDerivAtOrigin ψ +
        mixedCoefficient (fun z ↦ mainSource c f φ z - f z) ∧
      |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| ≤ M₂ + 66 * MD ∧
      ∀ z : ℝ^2, 0 < z 1 → ‖z‖ < 1 →
        (∀ i j : Fin 2, (∂[j] (∂[i] (nearStream c φ))) z - (∂[j] (∂[i] ψ)) z =
          (∂[j] (∂[i] (quadrantPotential (fun z ↦ mainSource c f φ z - f z)))) z +
            (∂[j] (∂[i] (streamCorrection c φ))) z) ∧
        (∀ i j : Fin 2, |(∂[j] (∂[i] (nearStream c φ))) z - (∂[j] (∂[i] ψ)) z -
          mixedCoefficient (fun z ↦ mainSource c f φ z - f z) * (if i = j then 0 else 1)| ≤
            (CH * MD + c ^ 2 * |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0|) * ‖z‖ ^ 2) ∧
        (∀ i j : Fin 2, |(∂[j] (∂[i] (nearStream c φ))) z -
          (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 * (if i = j then 0 else 1)| ≤
            (2 * M₃ + CH * MD + c ^ 2 * |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0|) * ‖z‖) ∧
        (∀ k : Fin 2, |(∂[k] (nearStream c φ)) z -
          (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 * (if k = 0 then z 1 else z 0)| ≤
            (4 * M₃ + CΦ * MD + c ^ 2 * |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0|) * ‖z‖ ^ 2) ∧
        |nearStream c φ z - (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 * (z 0 * z 1)| ≤
          2 * (4 * M₃ + CΦ * MD + c ^ 2 * |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0|) *
            ‖z‖ ^ 3 := by
  have hc := hS.scale_pos
  have hcS' : c * (1 + S) < νW := hcS.trans_le (min_le_left _ _)
  have hφ2 := hS.stream.contDiff
  have hP0 := nearStream_apply_zero hS
  have hΨ₂b := fun z (hz : ‖z‖ < 1) ↦ abs_partialDeriv_streamCorrection_le c φ hz
  set P := nearStream c φ with hPdef
  set Ω := mainSource c f φ with hΩdef
  set D : ℝ^2 → ℝ := fun z ↦ Ω z - f z with hDdef
  set Φ := quadrantPotential D with hΦdef
  set Ψ₂ := streamCorrection c φ with hΨ₂def
  set m := (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 with hmdef
  set mψ := mixedDerivAtOrigin ψ with hmψ
  set mD := mixedCoefficient D with hmD
  have hMD := hD.nonneg
  -- the streams of the three sources
  have hω' : IsHalfPlaneStream f (quadrantPotential f) :=
    isHalfPlaneStream_quadrantPotential_of_mul hM0 hS.continuous.continuousOn hS.odd hw2
  have hΩ' : IsHalfPlaneStream Ω (quadrantPotential Ω) :=
    isHalfPlaneStream_quadrantPotential_of_mul (mul_nonneg hCW hM0)
      (continuous_mainSource hS).continuousOn (fun y hy ↦ mainSource_coordinateReflection hS hy)
      (hW hS hcS' hw2 hlin).2
  have hD' : IsHalfPlaneStream D Φ := hD.isHalfPlaneStream
  have hcmp : ∀ z : ℝ^2, 0 < z 1 → ∀ i : Fin 2,
      (∂[i] P) z - (∂[i] ψ) z = (∂[i] Φ) z + (∂[i] Ψ₂) z ∧
        ∀ j : Fin 2, (∂[j] (∂[i] P)) z - (∂[j] (∂[i] ψ)) z =
          (∂[j] (∂[i] Φ)) z + (∂[j] (∂[i] Ψ₂)) z :=
    fun z hz ↦ (nearStream_sub_eq hS hψ hω' hΩ' hD' hz).1
  have : (𝓝[upperHalfPlane] (0 : ℝ^2)).NeBot :=
    Boussinesq.neBot_upperHalfPlane_axis.mono (nhdsWithin_mono _ inter_subset_left)
  have hball := eventually_upperHalfPlane_unit
  -- the Hessian of `Φ`
  have hΦ2 : ∀ z : ℝ^2, 0 < z 1 → ‖z‖ < 1 → ∀ k l : Fin 2,
      |(∂[l] (∂[k] Φ)) z - mD * (if k = l then 0 else 1)| ≤ CH * MD * ‖z‖ ^ 2 := by
    intro z hz1 hz k l
    have h := (hH hD).2 z hz1 k l
    rwa [min_eq_left (pow_le_one₀ (norm_nonneg z) hz.le : ‖z‖ ^ 2 ≤ 1)] at h
  -- `|m_D| ≤ 66 M_D` and `|m_ψ| ≤ M₂`
  have hmDb : |mD| ≤ 66 * MD :=
    (abs_coefficients_le hMD hD.continuousOn hD.odd
      ((weightedNorm_growWeight_le_sourceNorm D).trans hD.norm_le)).1
  have htψ : Tendsto (∂[0] (∂[1] ψ)) (𝓝[upperHalfPlane] 0) (𝓝 mψ) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_
      (tendsto_upperHalfPlane_zero (g := fun z : ℝ^2 ↦ 2 * M₃ * ‖z‖) (by fun_prop) (by simp)))
    filter_upwards [hball] with z hz
    have := hT2 z hz.1 hz.2 1 0
    simp only [one_ne_zero, ite_false] at this
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  have hmψb : |mψ| ≤ M₂ := by
    have hev : ∀ᶠ z in 𝓝[upperHalfPlane] (0 : ℝ^2), |(∂[0] (∂[1] ψ)) z| ≤ M₂ := by
      filter_upwards [hball] with z hz
      exact h2 z hz.1 hz.2 1 0
    exact le_of_tendsto htψ.abs hev
  -- `m = m_ψ + m_D`: the limits of `P_xy` at the origin
  have hrel : m = mψ + mD := mixedDeriv_eq_add_of_nearStream hS htψ
    (fun z h1 h2 ↦ hΦ2 z h1 h2 1 0) fun z hz ↦ (hcmp z hz 1).2 0
  have hmb : |m| ≤ M₂ + 66 * MD := by
    rw [hrel]; exact (abs_add_le _ _).trans (add_le_add hmψb hmDb)
  -- the constants of the pieces
  set X : ℝ := CH * MD + c ^ 2 * |m| with hX
  set N : ℝ := 2 * M₃ + CH * MD + c ^ 2 * |m| with hN
  set N' : ℝ := 4 * M₃ + CΦ * MD + c ^ 2 * |m| with hN'
  have hite : ∀ (k l : Fin 2) (a : ℝ), (if k = l then (0 : ℝ) else a) =
      a * (if k = l then 0 else 1) := fun k l a ↦ by split_ifs <;> simp
  -- the first derivatives of `P`
  have hPk : ∀ z : ℝ^2, 0 < z 1 → ‖z‖ < 1 → ∀ k : Fin 2,
      |(∂[k] P) z - m * (if k = 0 then z 1 else z 0)| ≤ N' * ‖z‖ ^ 2 := by
    intro z hz1 hz k
    have hn := norm_nonneg z
    have h1 := hT1 z hz1 hz k
    have h2' := hΦT hD z hz1 hz k
    have h3' := (hΨ₂b z hz).1 k
    have e := (hcmp z hz1 k).1
    have hn3 : ‖z‖ ^ 3 ≤ ‖z‖ ^ 2 :=
      pow_le_pow_of_le_one (norm_nonneg z) hz.le (by norm_num)
    have : (∂[k] P) z - m * (if k = 0 then z 1 else z 0) =
        ((∂[k] ψ) z - mψ * (if k = 0 then z 1 else z 0)) +
          ((∂[k] Φ) z - mD * (if k = 0 then z 1 else z 0)) + (∂[k] Ψ₂) z := by
      rw [hrel]; linarith
    rw [this]
    calc _ ≤ |(∂[k] ψ) z - mψ * (if k = 0 then z 1 else z 0)| +
          |(∂[k] Φ) z - mD * (if k = 0 then z 1 else z 0)| + |(∂[k] Ψ₂) z| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 4 * M₃ * ‖z‖ ^ 2 + CΦ * MD * ‖z‖ ^ 3 + c ^ 2 * |m| * ‖z‖ ^ 3 :=
          add_le_add (add_le_add h1 h2') h3'
      _ ≤ N' * ‖z‖ ^ 2 := by
          have : CΦ * MD * ‖z‖ ^ 3 ≤ CΦ * MD * ‖z‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hn3 (mul_nonneg hCΦ hMD)
          have : c ^ 2 * |m| * ‖z‖ ^ 3 ≤ c ^ 2 * |m| * ‖z‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hn3 (mul_nonneg (sq_nonneg c) (abs_nonneg m))
          rw [hN']; linarith
  refine ⟨hrel, hmb, fun z hz1 hz' ↦ ⟨fun i j ↦ (hcmp z hz1 i).2 j, ?_, ?_,
    fun k ↦ hPk z hz1 hz' k, ?_⟩⟩
  · have hDb : ∀ i j : Fin 2, |(∂[j] (∂[i] P)) z - (∂[j] (∂[i] ψ)) z -
        mD * (if i = j then 0 else 1)| ≤ X * ‖z‖ ^ 2 := by
      intro i j
      have e := (hcmp z hz1 i).2 j
      have h1 := hΦ2 z hz1 hz' i j
      have h2' := (hΨ₂b z hz').2 i j
      have : (∂[j] (∂[i] P)) z - (∂[j] (∂[i] ψ)) z - mD * (if i = j then 0 else 1) =
          ((∂[j] (∂[i] Φ)) z - mD * (if i = j then 0 else 1)) + (∂[j] (∂[i] Ψ₂)) z := by
        linarith
      rw [this, hX]
      calc _ ≤ |(∂[j] (∂[i] Φ)) z - mD * (if i = j then 0 else 1)| + |(∂[j] (∂[i] Ψ₂)) z| :=
            abs_add_le _ _
        _ ≤ CH * MD * ‖z‖ ^ 2 + c ^ 2 * |m| * ‖z‖ ^ 2 := add_le_add h1 h2'
        _ = (CH * MD + c ^ 2 * |m|) * ‖z‖ ^ 2 := by ring
    exact hDb
  · have hAb : ∀ i j : Fin 2, |(∂[j] (∂[i] P)) z - m * (if i = j then 0 else 1)| ≤
        N * ‖z‖ := by
      intro i j
      have e := (hcmp z hz1 i).2 j
      have h1 := hT2 z hz1 hz' i j
      rw [hite i j mψ] at h1
      have h2' := hΦ2 z hz1 hz' i j
      have h3' := (hΨ₂b z hz').2 i j
      have hn2 : ‖z‖ ^ 2 ≤ ‖z‖ := by
        simpa using pow_le_pow_of_le_one (norm_nonneg z) hz'.le (by norm_num : 1 ≤ 2)
      have : (∂[j] (∂[i] P)) z - m * (if i = j then 0 else 1) =
          ((∂[j] (∂[i] ψ)) z - mψ * (if i = j then 0 else 1)) +
            ((∂[j] (∂[i] Φ)) z - mD * (if i = j then 0 else 1)) + (∂[j] (∂[i] Ψ₂)) z := by
        rw [hrel]; linarith
      rw [this, hN]
      calc _ ≤ |(∂[j] (∂[i] ψ)) z - mψ * (if i = j then 0 else 1)| +
            |(∂[j] (∂[i] Φ)) z - mD * (if i = j then 0 else 1)| + |(∂[j] (∂[i] Ψ₂)) z| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ 2 * M₃ * ‖z‖ + CH * MD * ‖z‖ ^ 2 + c ^ 2 * |m| * ‖z‖ ^ 2 :=
            add_le_add (add_le_add h1 h2') h3'
        _ ≤ (2 * M₃ + CH * MD + c ^ 2 * |m|) * ‖z‖ := by
            have := mul_le_mul_of_nonneg_left hn2 (mul_nonneg hCH hMD)
            have := mul_le_mul_of_nonneg_left hn2 (mul_nonneg (sq_nonneg c) (abs_nonneg m))
            linarith
    exact hAb
  · exact abs_sub_mul_coord_le (contDiff_nearStream hc hφ2) hP0 (by positivity) hPk hz1 hz'

/-- **The gradient part of the expansion**, with the constants of the weighted main-source
comparison, the Taylor bound of `X₁` potentials and the Hessian expansion. -/
private theorem expansion_gradient {νW CW CΦ CH : ℝ} (hCW : 0 ≤ CW) (hCΦ : 0 ≤ CΦ)
    (hCH : 0 ≤ CH)
    (hW : ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < νW →
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x) ≤ ENNReal.ofReal M →
      (∀ y : ℝ^2, 0 < y 1 → |ω y| ≤ M * ‖y‖) →
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (mainSource c ω φ x - ω x)) ≤
          ENNReal.ofReal (CW * c * S * M) ∧
        sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * mainSource c ω φ x) ≤
          ENNReal.ofReal (CW * M))
    (hΦT : ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M → ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 →
      ∀ k : Fin 2, |(∂[k] (quadrantPotential Ω)) y -
        mixedCoefficient Ω * (if k = 0 then y 1 else y 0)| ≤ CΦ * M * ‖y‖ ^ 3)
    (hH : ∀ ⦃Ω : ℝ^2 → ℝ⦄ ⦃M : ℝ⦄, IsSource Ω M →
      (∀ x : ℝ^2, 0 < x 1 → ‖x‖ ≤ 1 → ∀ k l : Fin 2,
        |(∂[l] (∂[k] (quadrantPotential Ω))) x - (mixedCoefficient Ω * (if k = l then 0 else 1) +
          quarticCoefficient Ω * quarticHessian k l x)| ≤ CH * M * ‖x‖ ^ (5 / 2 : ℝ)) ∧
      ∀ x : ℝ^2, 0 < x 1 → ∀ k l : Fin 2,
        |(∂[l] (∂[k] (quadrantPotential Ω))) x - mixedCoefficient Ω * (if k = l then 0 else 1)| ≤
          CH * M * min (‖x‖ ^ 2) 1)
    {c S M MD M₂ M₃ : ℝ} {f φ ψ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S f φ) (hcS : c * (1 + S) < min νW (1 / 512))
    (hM0 : 0 ≤ M) (hw2 : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤ ENNReal.ofReal M)
    (hlin : ∀ y : ℝ^2, 0 < y 1 → |f y| ≤ M * ‖y‖)
    (hD : IsSource (fun z ↦ mainSource c f φ z - f z) MD)
    (hψ : IsHalfPlaneStream f ψ) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (h2 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ k l : Fin 2, |(∂[l] (∂[k] ψ)) y| ≤ M₂)
    (hT2 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ k l : Fin 2,
      |(∂[l] (∂[k] ψ)) y - (if k = l then 0 else mixedDerivAtOrigin ψ)| ≤ 2 * M₃ * ‖y‖)
    (hT1 : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ k : Fin 2,
      |(∂[k] ψ) y - mixedDerivAtOrigin ψ * (if k = 0 then y 1 else y 0)| ≤ 4 * M₃ * ‖y‖ ^ 2) :
    |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| ≤ M₂ + 66 * MD ∧ ∀ z : ℝ^2, 0 < z 1 → ‖z‖ < 1 / 2 →
      (∀ k : Fin 2, |(∂[k] fun y ↦ rescaledVelocity c φ y 0) z -
          (∂[k] fun y ↦ planarStreamVelocity ψ y 0) z -
          (if k = 0 then -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 - streamStrain ψ else 0)| ≤
        2 * (8000 + 200 * CH + 200 * CΦ) * (MD + c * (M₂ + M₃ + MD)) * ‖z‖ ^ 2) ∧
      (∀ k : Fin 2, |(∂[k] fun y ↦ rescaledVelocity c φ y 1) z -
          (∂[k] fun y ↦ planarStreamVelocity ψ y 1) z -
          (if k = 0 then 0 else -(-(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 - streamStrain ψ) +
            c * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 * z 1)| ≤
        2 * (8000 + 200 * CH + 200 * CΦ) * (MD + c * (M₂ + M₃ + MD)) * ‖z‖ ^ 2) := by
  have hc := hS.scale_pos
  have hS1 := hS.one_le
  have hcS' : c * (1 + S) < νW := hcS.trans_le (min_le_left _ _)
  have hc512 : c < 1 / 512 := by
    have h1 : c * 1 ≤ c * (1 + S) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    have h2 := hcS.trans_le (min_le_right _ _)
    linarith
  have hc1 : c ≤ 1 := by linarith
  have hφ2 := hS.stream.contDiff
  obtain ⟨hrel, hmb, hT⟩ := nearStream_taylor hCW hCΦ hCH hW hΦT hH hS hcS hM0 hw2 hlin hD
    hψ hM₃ h2 hT2 hT1
  set P := nearStream c φ with hPdef
  set Ω := mainSource c f φ with hΩdef
  set D : ℝ^2 → ℝ := fun z ↦ Ω z - f z with hDdef
  set Φ := quadrantPotential D with hΦdef
  set Ψ₂ := streamCorrection c φ with hΨ₂def
  set m := (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 with hmdef
  set mψ := mixedDerivAtOrigin ψ with hmψ
  set mD := mixedCoefficient D with hmD
  have hMD := hD.nonneg
  -- the constants of the pieces
  set X : ℝ := CH * MD + c ^ 2 * |m| with hX
  set N : ℝ := 2 * M₃ + CH * MD + c ^ 2 * |m| with hN
  set N' : ℝ := 4 * M₃ + CΦ * MD + c ^ 2 * |m| with hN'
  set N'' : ℝ := 2 * (|m| + N') with hN''
  have hPk : ∀ z : ℝ^2, 0 < z 1 → ‖z‖ < 1 → ∀ k : Fin 2,
      |(∂[k] P) z - m * (if k = 0 then z 1 else z 0)| ≤ N' * ‖z‖ ^ 2 := fun z hz1 hz k ↦
    (hT z hz1 hz).2.2.2.1 k
  have hP0 : P 0 = 0 := nearStream_apply_zero hS
  have hPv : ∀ z : ℝ^2, 0 < z 1 → ‖z‖ < 1 → |P z| ≤ N'' * ‖z‖ ^ 2 := by
    intro z hz1 hz
    have hP2 : ContDiff ℝ 2 P := contDiff_nearStream hc hφ2
    have h := PDE.Analysis.abs_le_mul_pow_succ_of_partialDeriv_le (g := P) (r := 1)
      (m := 1)
      (fun w _ _ ↦ hP2.differentiable (by norm_num) w)
      (by
        have := (hP2.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := upperHalfPlane))
        rwa [hP0] at this)
      (by positivity : (0 : ℝ) ≤ |m| + N')
      (fun w hw1 hw k ↦ by
        have h1 := hPk w hw1 hw k
        have hco : |(if k = 0 then w 1 else w 0)| ≤ ‖w‖ := by
          split_ifs
          · simpa using PiLp.norm_apply_le w 1
          · simpa using PiLp.norm_apply_le w 0
        have hn2 : ‖w‖ ^ 2 ≤ ‖w‖ := by
          simpa using pow_le_pow_of_le_one (norm_nonneg w) hw.le (by norm_num : 1 ≤ 2)
        calc |(∂[k] P) w| ≤ |m * (if k = 0 then w 1 else w 0)| +
              |(∂[k] P) w - m * (if k = 0 then w 1 else w 0)| := by
              have := abs_add_le (m * (if k = 0 then w 1 else w 0))
                ((∂[k] P) w - m * (if k = 0 then w 1 else w 0))
              rwa [add_sub_cancel] at this
          _ ≤ |m| * ‖w‖ + N' * ‖w‖ := by
              rw [abs_mul]
              refine add_le_add (mul_le_mul_of_nonneg_left hco (abs_nonneg _)) ?_
              exact h1.trans (mul_le_mul_of_nonneg_left hn2 (by positivity))
          _ = (|m| + N') * ‖w‖ ^ 1 := by ring) hz1 hz
    calc _ ≤ 2 * (|m| + N') * ‖z‖ ^ (1 + 1) := h
      _ = N'' * ‖z‖ ^ 2 := by rw [hN'']
  -- the gradient bounds on the half disc
  set K : ℝ := X + c * N + 8 * c ^ 2 * |m| + c * N' + 24 * c ^ 2 * N'' with hK
  have hgrad : ∀ z : ℝ^2, 0 < z 1 → ‖z‖ < 1 / 2 →
      (∀ k : Fin 2, |(∂[k] fun y ↦ rescaledVelocity c φ y 0) z -
          (∂[k] fun y ↦ planarStreamVelocity ψ y 0) z -
          (if k = 0 then -m - streamStrain ψ else 0)| ≤ K * ‖z‖ ^ 2) ∧
      (∀ k : Fin 2, |(∂[k] fun y ↦ rescaledVelocity c φ y 1) z -
          (∂[k] fun y ↦ planarStreamVelocity ψ y 1) z -
          (if k = 0 then 0 else -(-m - streamStrain ψ) + c * m * z 1)| ≤ K * ‖z‖ ^ 2) := by
    intro z hz1 hz
    have hz' : ‖z‖ < 1 := by linarith
    have hn := norm_nonneg z
    have hzR := norm_lt_cutoffRadius_four hc hc512 hz
    have hr := radius_pos_of_norm_lt_cutoffRadius hc hzR
    have hz1a : |z 1| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z 1
    have hcn : c * ‖z‖ ≤ 1 / 8 := by
      have : c * ‖z‖ ≤ 1 / 512 * (1 / 2) :=
        mul_le_mul hc512.le hz.le hn (by norm_num)
      linarith
    have hcz : |c * z 1| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hc]
      have : c * |z 1| ≤ c * ‖z‖ := mul_le_mul_of_nonneg_left hz1a hc.le
      linarith
    obtain ⟨he, hw3⟩ := abs_inverseFactor_sub_le hcz
    set w := inverseFactor c z with hwdef
    have he' : |w - 1 - c / 2 * z 1| ≤ 4 * c ^ 2 * ‖z‖ ^ 2 := by
      have : (c * z 1) ^ 2 ≤ c ^ 2 * ‖z‖ ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
        rw [← sq_abs (z 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hz1a 2
      linarith
    have hw3' : |w ^ 3 - 1| ≤ 8 * c * ‖z‖ := by
      rw [abs_mul, abs_of_pos hc] at hw3
      have : c * |z 1| ≤ c * ‖z‖ := mul_le_mul_of_nonneg_left hz1a hc.le
      linarith
    have hw1 : |w - 1| ≤ c * ‖z‖ := by
      have h1 : |c / 2 * z 1| ≤ c / 2 * ‖z‖ := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < c / 2)]
        exact mul_le_mul_of_nonneg_left hz1a (by positivity)
      have h2 : |w - 1| ≤ |w - 1 - c / 2 * z 1| + |c / 2 * z 1| := by
        have := abs_add_le (w - 1 - c / 2 * z 1) (c / 2 * z 1)
        rwa [sub_add_cancel] at this
      have hq : (c * ‖z‖) * (c * ‖z‖) ≤ 1 / 8 * (c * ‖z‖) :=
        mul_le_mul_of_nonneg_right hcn (mul_nonneg hc.le hn)
      have : 4 * c ^ 2 * ‖z‖ ^ 2 = 4 * ((c * ‖z‖) * (c * ‖z‖)) := by ring
      linarith
    have hw0 : 0 ≤ w := (inverseFactor_pos hr).le
    have hw2 : w ≤ 2 := inverseFactor_le_two (by linarith [le_radius_of_norm_lt hc hzR])
    have hdw : ∀ k : Fin 2, (∂[k] (inverseFactor c)) z = if k = 1 then c / 2 * w ^ 3 else 0 :=
      fun k ↦ partialDeriv_inverseFactor hr k
    have hp0 : ∀ k : Fin 2, (∂[k] fun y ↦ planarStreamVelocity ψ y 0) z =
        -(∂[k] (∂[(1 : Fin 2)] ψ)) z := fun k ↦ by
      have e : (fun y ↦ planarStreamVelocity ψ y 0) = fun y ↦ -(∂[(1 : Fin 2)] ψ) y := by
        funext y; simp
      rw [e]
      exact partialDeriv_neg (f := ∂[(1 : Fin 2)] ψ)
    have hp1 : ∀ k : Fin 2, (∂[k] fun y ↦ planarStreamVelocity ψ y 1) z =
        (∂[k] (∂[(0 : Fin 2)] ψ)) z := fun k ↦ by
      have e : (fun y ↦ planarStreamVelocity ψ y 1) = ∂[(0 : Fin 2)] ψ := by
        funext y; simp
      rw [e]
    have hDb : ∀ i j : Fin 2, |(∂[j] (∂[i] P)) z - (∂[j] (∂[i] ψ)) z -
        mD * (if i = j then 0 else 1)| ≤ X * ‖z‖ ^ 2 := fun i j ↦ (hT z hz1 hz').2.1 i j
    have hAb : ∀ i j : Fin 2, |(∂[j] (∂[i] P)) z - m * (if i = j then 0 else 1)| ≤
        N * ‖z‖ := fun i j ↦ (hT z hz1 hz').2.2.1 i j
    have hP0b : |(∂[(0 : Fin 2)] P) z - m * z 1| ≤ N' * ‖z‖ ^ 2 := by
      simpa using hPk z hz1 hz' 0
    obtain ⟨g1, g2, g3, g4⟩ := abs_expansion_le (A := fun i j ↦ (∂[j] (∂[i] P)) z)
      (B := fun i j ↦ (∂[j] (∂[i] ψ)) z) (P1 := (∂[(1 : Fin 2)] P) z) hc.le hn hz1a hcn
      hDb hAb hP0b (hPv z hz1 hz') hw1 he' hw3' hw0 hw2
    have hs : -m - streamStrain ψ = -mD := by
      simp only [streamStrain]; rw [hrel]; ring
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [partialDeriv_rescaledVelocity_zero hc hφ2 hzR k, hp0 k, hdw k, hs]
      fin_cases k
      · simp only [Fin.zero_eta, ite_true, Fin.isValue, zero_ne_one, ite_false]
        convert g1 using 2
        ring
      · simp only [Fin.mk_one, ite_true, Fin.isValue, one_ne_zero, ite_false]
        convert g2 using 2
        ring
    · rw [partialDeriv_rescaledVelocity_one hc hφ2 hzR k, hp1 k, hdw k, hs]
      fin_cases k
      · simp only [Fin.zero_eta, ite_true, Fin.isValue, zero_ne_one, ite_false]
        convert g3 using 2
        ring
      · simp only [Fin.mk_one, ite_true, Fin.isValue, one_ne_zero, ite_false]
        convert g4 using 2
        ring
  have hKE := expansion_constant_le (c := c) (m := m) hc.le hc1 hMD hM₂ hM₃ hCH hCΦ
    hmb
  refine ⟨hmb, fun z hz1 hz ↦ ?_⟩
  obtain ⟨hg0, hg1⟩ := hgrad z hz1 hz
  have hE : K * ‖z‖ ^ 2 ≤ 2 * (8000 + 200 * CH + 200 * CΦ) * (MD + c * (M₂ + M₃ + MD)) *
      ‖z‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by rw [hK, hX, hN, hN'', hN']; exact hKE) (by positivity)
  exact ⟨fun k ↦ (hg0 k).trans hE, fun k ↦ (hg1 k).trans hE⟩

/-- The 3D velocity of a rescaled stream tends to `0` at the origin within the upper half-plane. -/
private theorem tendsto_rescaledVelocity_zero {c S : ℝ} {f φ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S f φ) (j : Fin 2) :
    Tendsto (fun z ↦ rescaledVelocity c φ z j) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
  have hφ2 := hS.stream.contDiff
  have hu0 : rescaledVelocity c φ 0 0 = 0 := by
    have hφ0 : φ 0 = 0 := hS.stream.boundary 0 (Or.inl (by simp))
    have h1 : (∂[(1 : Fin 2)] φ) 0 = 0 := by
      have hray : ∀ τ : ℝ, 0 ≤ τ →
          (0 : ℝ^2) + τ • EuclideanSpace.single 1 (1 : ℝ) ∈ (univ : Set (ℝ^2)) ∧
            φ ((0 : ℝ^2) + τ • EuclideanSpace.single 1 (1 : ℝ)) = 0 := fun τ hτ ↦
        ⟨mem_univ _, hS.stream.odd.apply_eq_zero (by simp) (by simpa using hτ)⟩
      have := PDE.fderivWithin_apply_eq_zero_of_ray hray
        ((hφ2.differentiable (by norm_num)) 0).differentiableWithinAt
      rw [fderivWithin_univ] at this
      exact this
    simp [rescaledVelocity, h1, hφ0]
  have hu1 : rescaledVelocity c φ 0 1 = 0 := by
    have h0 : (∂[(0 : Fin 2)] φ) 0 = 0 := by
      have hray : ∀ τ : ℝ, 0 ≤ τ →
          (0 : ℝ^2) + τ • EuclideanSpace.single 0 (1 : ℝ) ∈ (univ : Set (ℝ^2)) ∧
            φ ((0 : ℝ^2) + τ • EuclideanSpace.single 0 (1 : ℝ)) = 0 := fun τ _ ↦ by
        refine ⟨mem_univ _, hS.stream.boundary _ (Or.inl ?_)⟩
        simp
      have := PDE.fderivWithin_apply_eq_zero_of_ray hray
        ((hφ2.differentiable (by norm_num)) 0).differentiableWithinAt
      rw [fderivWithin_univ] at this
      exact this
    simp [rescaledVelocity, h0]
  have hd := differentiableAt_rescaledVelocity_apply hφ2 (by simp [radius] : radius c 0 ≠ 0) j
  have := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := upperHalfPlane))
  fin_cases j
  · simpa [hu0] using this
  · simpa [hu1] using this

/-- **The second-order expansion of the 3D velocity against the planar velocity near the
origin**, Part I, Section 6.4.9: there are `ν > 0` and `C` such that for a rescaled stream `φ` of
`f` with support size `S`, `C_l (1 + S) < ν`, `f` in the weighted class
(`‖|x|²/⟨x⟩² f‖_{X₁} ≤ M`, `|f(y)| ≤ M |y|`), the difference `D = Ω - f` of the main source and
`f` an `X₁` source with `‖D‖_{X₁} ≤ M_D`, and a half-plane stream `ψ` of `f` whose second
derivatives are at most `M₂` on `{x₁ > 0, |x| < 1}` and which has the second-order Taylor bounds
`|D²ψ - m_ψ (1 - δₖₗ)| ≤ 2 M₃ |x|`, `|∂ₖψ - m_ψ x₁₋ₖ| ≤ 4 M₃ |x|²` there, `m_ψ = ψ_xy(0)` (for a
jet stream with third derivatives at most `M₃` these are `IsJetStream.abs_partialDeriv_sub_le`;
for the stream of an `X₁` source they follow from the Hessian expansion): with
`s = -φ_xy(0) - c_ω(ψ)` (which is `u_x(φ)(0) - c_ω(ψ)`, `partialDeriv_rescaledVelocity_zero_zero`),
`m = φ_xy(0)` and `E = M_D + C_l (M₂ + M₃ + M_D)`, `|m| ≤ M₂ + 66 M_D` and at every point `x` of
the open upper half-plane with `|x| < 1/2` the gradient of
`u - ∇^⊥ψ - s (x₀, -x₁) - (0, (C_l m/2) x₁²)` is at most `C E |x|²` and the difference itself at
most `C E |x|³`.

It matters because the comparison of the finite-rank parts subtracts exactly this second-order
jet. Proof: the Taylor bounds of the near stream (`nearStream_taylor`) and the expansion of
`r^{-1/2}` (`abs_inverseFactor_sub_le`) bound the four entries of the gradient; the bound of the
difference follows by integration from the origin, where it tends to zero. -/
theorem exists_rescaledVelocity_sub_planarStreamVelocity_expansion :
    ∃ ν C : ℝ, 0 < ν ∧ 0 ≤ C ∧ ∀ ⦃c S M MD M₂ M₃ : ℝ⦄ ⦃f φ ψ : ℝ^2 → ℝ⦄,
      IsSupportedRescaledStream c S f φ → c * (1 + S) < ν → 0 ≤ M →
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤ ENNReal.ofReal M →
      (∀ y : ℝ^2, 0 < y 1 → |f y| ≤ M * ‖y‖) →
      IsSource (fun z ↦ mainSource c f φ z - f z) MD →
      IsHalfPlaneStream f ψ → 0 ≤ M₂ → 0 ≤ M₃ →
      (∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ k l : Fin 2, |(∂[l] (∂[k] ψ)) y| ≤ M₂) →
      (∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ k l : Fin 2,
        |(∂[l] (∂[k] ψ)) y - (if k = l then 0 else mixedDerivAtOrigin ψ)| ≤ 2 * M₃ * ‖y‖) →
      (∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ k : Fin 2,
        |(∂[k] ψ) y - mixedDerivAtOrigin ψ * (if k = 0 then y 1 else y 0)| ≤
          4 * M₃ * ‖y‖ ^ 2) →
      |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| ≤ M₂ + 66 * MD ∧ ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 / 2 →
        (∀ k : Fin 2, |(∂[k] fun z ↦ rescaledVelocity c φ z 0) y -
            (∂[k] fun z ↦ planarStreamVelocity ψ z 0) y -
            (if k = 0 then -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 - streamStrain ψ else 0)| ≤
          C * (MD + c * (M₂ + M₃ + MD)) * ‖y‖ ^ 2) ∧
        (∀ k : Fin 2, |(∂[k] fun z ↦ rescaledVelocity c φ z 1) y -
            (∂[k] fun z ↦ planarStreamVelocity ψ z 1) y -
            (if k = 0 then 0 else -(-(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 - streamStrain ψ) +
              c * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 * y 1)| ≤
          C * (MD + c * (M₂ + M₃ + MD)) * ‖y‖ ^ 2) ∧
        |rescaledVelocity c φ y 0 - planarStreamVelocity ψ y 0 -
            (-(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 - streamStrain ψ) * y 0| ≤
          C * (MD + c * (M₂ + M₃ + MD)) * ‖y‖ ^ 3 ∧
        |rescaledVelocity c φ y 1 - planarStreamVelocity ψ y 1 +
            (-(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 - streamStrain ψ) * y 1 -
            c * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 / 2 * y 1 ^ 2| ≤
          C * (MD + c * (M₂ + M₃ + MD)) * ‖y‖ ^ 3 := by
  obtain ⟨νW, CW, hνW, -, hCW, hW⟩ := exists_sourceNorm_weight_mainSource_sub_le
  obtain ⟨CΦ, hCΦ, hΦT⟩ := exists_abs_partialDeriv_quadrantPotential_sub_le
  obtain ⟨CH, hCH, hH⟩ := exists_hessian_expansion
  refine ⟨min νW (1 / 512), 4 * (8000 + 200 * CH + 200 * CΦ), lt_min hνW (by norm_num),
    by positivity, fun c S M MD M₂ M₃ f φ ψ hS hcS hM0 hw2 hlin hD hψ hM₂ hM₃ h2 hT2 hT1 ↦ ?_⟩
  obtain ⟨hmb, hgrad⟩ := expansion_gradient hCW hCΦ hCH hW hΦT hH hS hcS hM0 hw2 hlin hD hψ hM₂
    hM₃ h2 hT2 hT1
  have hc := hS.scale_pos
  have hφ2 := hS.stream.contDiff
  have hMD := hD.nonneg
  have hc512 : c < 1 / 512 := by
    have h1 : c * 1 ≤ c * (1 + S) := mul_le_mul_of_nonneg_left (by linarith [hS.one_le]) hc.le
    linarith [hcS.trans_le (min_le_right _ _)]
  set K : ℝ := 2 * (8000 + 200 * CH + 200 * CΦ) * (MD + c * (M₂ + M₃ + MD)) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set sv := -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 - streamStrain ψ with hsv
  set m := (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 with hm
  -- the components of the velocities near the origin
  have e0 : (fun z ↦ planarStreamVelocity ψ z 0) = fun z ↦ -(∂[(1 : Fin 2)] ψ) z := by
    funext z; simp
  have e1 : (fun z ↦ planarStreamVelocity ψ z 1) = ∂[(0 : Fin 2)] ψ := by
    funext z; simp
  have hwall : ∀ z : ℝ^2, ‖z‖ < 1 / 2 → radius c z ≠ 0 := by
    intro z hz
    have : c * z 1 < 1 := by
      have h1 : z 1 ≤ ‖z‖ := (le_abs_self _).trans (by simpa using PiLp.norm_apply_le z 1)
      have : c * z 1 ≤ c * ‖z‖ := mul_le_mul_of_nonneg_left h1 hc.le
      have : c * ‖z‖ ≤ 1 / 512 * (1 / 2) := mul_le_mul hc512.le hz.le (norm_nonneg _) (by norm_num)
      linarith
    simp only [radius]; linarith
  have hcont := tendsto_rescaledVelocity_zero hS
  have hlin' : ∀ (a : ℝ) (g : ℝ^2 → ℝ), Continuous g → g 0 = 0 →
      Tendsto (fun z : ℝ^2 ↦ a * g z) (𝓝[upperHalfPlane] 0) (𝓝 0) := fun a g hg hg0 ↦
    tendsto_upperHalfPlane_zero (continuous_const.mul hg) (by simp [hg0])
  have hcoord : ∀ i : Fin 2, Continuous fun z : ℝ^2 ↦ z i :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  have hdl : ∀ (a : ℝ) (i : Fin 2) (z : ℝ^2), DifferentiableAt ℝ (fun z : ℝ^2 ↦ a * z i) z :=
    fun a i z ↦ (differentiableAt_const a).mul
      (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have hdq : ∀ (a : ℝ) (z : ℝ^2), DifferentiableAt ℝ (fun z : ℝ^2 ↦ a * z 1 ^ 2) z :=
    fun a z ↦ (differentiableAt_const a).mul
      ((EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt.pow 2)
  have hpl : ∀ (a : ℝ) (i k : Fin 2) (z : ℝ^2),
      (∂[k] fun z : ℝ^2 ↦ a * z i) z = if k = i then a else 0 := fun a i k z ↦ by
    rw [partialDeriv_const_mul_apply, partialDeriv_coord]; split_ifs <;> simp
  have hpq : ∀ (a : ℝ) (k : Fin 2) (z : ℝ^2),
      (∂[k] fun z : ℝ^2 ↦ a * z 1 ^ 2) z = if k = 1 then a * (2 * z 1) else 0 :=
    fun a k z ↦ by
      rw [partialDeriv_const_mul_apply, partialDeriv_coord_pow]
      split_ifs <;> simp
  -- the planar stream near the origin
  have hball := eventually_upperHalfPlane_unit
  have hψd : ∀ k : Fin 2, ∀ z : ℝ^2, 0 < z 1 → DifferentiableAt ℝ (∂[k] ψ) z := fun k z hz1 ↦
    ((hψ.contDiffOn.contDiffAt
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hz1)).partialDeriv k
      (by norm_num : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hψt : ∀ k : Fin 2, Tendsto (∂[k] ψ) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    intro k
    set mψ := mixedDerivAtOrigin ψ
    refine squeeze_zero_norm' ?_ (tendsto_upperHalfPlane_zero
      (g := fun z : ℝ^2 ↦ |mψ| * ‖z‖ + 4 * M₃ * ‖z‖ ^ 2) (by fun_prop) (by simp))
    filter_upwards [hball] with z hz
    have h := hT1 z hz.1 hz.2 k
    have hzk : |(if k = 0 then z 1 else z 0)| ≤ ‖z‖ := by
      split_ifs
      · simpa using PiLp.norm_apply_le z 1
      · simpa using PiLp.norm_apply_le z 0
    have := abs_sub_abs_le_abs_sub ((∂[k] ψ) z) (mψ * (if k = 0 then z 1 else z 0))
    rw [abs_mul] at this
    rw [Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_left hzk (abs_nonneg mψ)
    linarith
  refine ⟨hmb, fun y hy1 hy ↦ ?_⟩
  have hn := norm_nonneg y
  obtain ⟨hg0, hg1⟩ := hgrad y hy1 hy
  have hK2 : K * ‖y‖ ^ 2 ≤ 4 * (8000 + 200 * CH + 200 * CΦ) * (MD + c * (M₂ + M₃ + MD)) *
      ‖y‖ ^ 2 := by
    rw [hK]
    have : 0 ≤ (8000 + 200 * CH + 200 * CΦ) * (MD + c * (M₂ + M₃ + MD)) * ‖y‖ ^ 2 := by
      positivity
    linarith
  have hK3 : 2 * K * ‖y‖ ^ (2 + 1) =
      4 * (8000 + 200 * CH + 200 * CΦ) * (MD + c * (M₂ + M₃ + MD)) * ‖y‖ ^ 3 := by
    rw [hK]; ring
  refine ⟨fun k ↦ (hg0 k).trans hK2, fun k ↦ (hg1 k).trans hK2, ?_, ?_⟩
  · -- the horizontal component
    have hd0 : ∀ z : ℝ^2, ‖z‖ < 1 / 2 →
        DifferentiableAt ℝ (fun z ↦ rescaledVelocity c φ z 0) z :=
      fun z hz ↦ differentiableAt_rescaledVelocity_apply hφ2 (hwall z hz) 0
    have hd1 : ∀ z : ℝ^2, 0 < z 1 →
        DifferentiableAt ℝ (fun z ↦ planarStreamVelocity ψ z 0) z := fun z hz1 ↦ by
      rw [e0]; exact (hψd 1 z hz1).neg
    have hl : Tendsto (fun z ↦ rescaledVelocity c φ z 0 - planarStreamVelocity ψ z 0 - sv * z 0)
        (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      have hp : Tendsto (fun z ↦ planarStreamVelocity ψ z 0) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
        have ht1 : Tendsto (∂[(1 : Fin 2)] ψ) (𝓝[upperHalfPlane] 0) (𝓝 0) := hψt 1
        rw [e0]; simpa using ht1.neg
      simpa using ((hcont 0).sub hp).sub (hlin' sv _ (hcoord 0) (by simp))
    have h := PDE.Analysis.abs_le_mul_pow_succ_of_partialDeriv_le
      (g := fun z ↦ rescaledVelocity c φ z 0 - planarStreamVelocity ψ z 0 - sv * z 0)
      (r := 1 / 2) (m := 2)
      (fun z hz1 hz ↦ ((hd0 z hz).sub (hd1 z hz1)).sub (hdl sv 0 z)) hl hK0
      (fun z hz1 hz k ↦ by
        rw [partialDeriv_sub (f := fun z ↦ rescaledVelocity c φ z 0 - planarStreamVelocity ψ z 0)
            (g := fun z ↦ sv * z 0) ((hd0 z hz).sub (hd1 z hz1)) (hdl sv 0 z),
          partialDeriv_sub (hd0 z hz) (hd1 z hz1), hpl]
        have := (hgrad z hz1 hz).1 k
        fin_cases k
        · simpa using this
        · simpa using this) hy1 hy
    rw [← hK3]
    exact h
  · -- the vertical component
    have hd0 : ∀ z : ℝ^2, ‖z‖ < 1 / 2 →
        DifferentiableAt ℝ (fun z ↦ rescaledVelocity c φ z 1) z :=
      fun z hz ↦ differentiableAt_rescaledVelocity_apply hφ2 (hwall z hz) 1
    have hd1 : ∀ z : ℝ^2, 0 < z 1 →
        DifferentiableAt ℝ (fun z ↦ planarStreamVelocity ψ z 1) z := fun z hz1 ↦ by
      rw [e1]; exact hψd 0 z hz1
    have hl : Tendsto (fun z ↦ rescaledVelocity c φ z 1 - planarStreamVelocity ψ z 1 +
        sv * z 1 - c * m / 2 * z 1 ^ 2) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      have hp : Tendsto (fun z ↦ planarStreamVelocity ψ z 1) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
        rw [e1]; exact hψt 0
      simpa using (((hcont 1).sub hp).add (hlin' sv _ (hcoord 1) (by simp))).sub
        (hlin' (c * m / 2) _ ((hcoord 1).pow 2) (by simp))
    have h := PDE.Analysis.abs_le_mul_pow_succ_of_partialDeriv_le
      (g := fun z ↦ rescaledVelocity c φ z 1 - planarStreamVelocity ψ z 1 + sv * z 1 -
        c * m / 2 * z 1 ^ 2)
      (r := 1 / 2) (m := 2)
      (fun z hz1 hz ↦ (((hd0 z hz).sub (hd1 z hz1)).add (hdl sv 1 z)).sub (hdq _ z)) hl hK0
      (fun z hz1 hz k ↦ by
        rw [partialDeriv_sub (f := fun z ↦ rescaledVelocity c φ z 1 - planarStreamVelocity ψ z 1 +
              sv * z 1) (g := fun z ↦ c * m / 2 * z 1 ^ 2)
            (((hd0 z hz).sub (hd1 z hz1)).add (hdl sv 1 z)) (hdq _ z),
          partialDeriv_add (f := fun z ↦ rescaledVelocity c φ z 1 - planarStreamVelocity ψ z 1)
            (g := fun z ↦ sv * z 1) ((hd0 z hz).sub (hd1 z hz1)) (hdl sv 1 z),
          partialDeriv_sub (hd0 z hz) (hd1 z hz1), hpl, hpq]
        have := (hgrad z hz1 hz).2 k
        fin_cases k
        · simpa using this
        · simp only [Fin.mk_one, ite_true, Fin.isValue, one_ne_zero, ite_false] at this ⊢
          convert this using 2
          ring) hy1 hy
    rw [← hK3]
    exact h

end Euler.BoundaryBlowup
