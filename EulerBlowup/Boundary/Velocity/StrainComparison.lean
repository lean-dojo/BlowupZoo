/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.MainTermsWeighted
public import EulerBlowup.Boundary.Velocity.Origin
public import EulerBlowup.Boundary.Velocity.RescaledVelocity
public import EulerBlowup.Boundary.Stability.Linearization
public import PDE.Fluid.Incompressible.HalfPlane.MixedCoefficientDifference

/-!
# The 3D strain of a rescaled stream against the 2D strain of its vorticity

## Motivation

The strain of the velocity at the origin enters the normalization of the rescaling and the
functionals of the energy. For the cylinder it is the strain `u_x(0)` of the 3D velocity, for the
half-plane the strain functional `c_ω(ω)` of the vorticity. How far apart are the two? (step 2
of the Euler outline, the elliptic estimates; question `bb-euler`)

## The idea

Chen and Hou, Part I, Section 6.4.7 (the estimate of `I₁` in the proof of (6.99)) and
Section 6.4.9, compare the strain `u_x(0)` of the rescaled 3D velocity of the stream `φ` of `ω`
at the scale `C_l` with the 2D strain `c_ω(ω) = -(4/π) ∫_{ℝ²₊₊} K₁ ω`: the difference is
`≲ C_l S ‖w₂ ω‖_{X₁}` for the weight `w₂(x) = |x|²/(1 + |x|²)`. The weighted class contains
sources with nonzero quadratic jets at the origin (the finite-rank part `ω̂₂`) and sources
vanishing only linearly there (the truncated profile `ω̄₀`), for which the unweighted `X₁` norm
is infinite.

The argument: `u_x(0) = -φ_xy(0)` (`partialDeriv_rescaledVelocity_zero_zero`),
`φ_xy(0) = Ψ_xy(0)` for the main stream `Ψ` of (6.40) (`mixedDeriv_mainStream_zero`),
`Ψ = G[Ω]` on the closed upper half-plane for the main source `Ω` and the half-plane Green
potential `G`, so `Ψ_xy(0) = ∂₀∂₁G[Ω](0)` (`mixedDeriv_eq_of_eqOn_closedUpperHalfPlane`), and
`∂₀∂₁G[Ω](0) = c_Ω = (4/π) ∫ K₁ Ω` (`mixedDeriv_greenPotential_zero`). Hence
`u_x(0) - c_ω(ω) = -c_{Ω - ω}`, because the coefficient is linear in the source, and (6.42) with
`i = 2` bounds `‖w₂ (Ω - ω)‖_{X₁}` by `C C_l S M`. A bound `‖w₂ f‖_{X₁} ≤ K` gives
`|f(y)| ≤ 2 K min(|y|^{9/10}, |y|^{-1/16})`, enough for the mixed coefficient.

## Main results

* `abs_mul_add_le_of_sourceNorm_weight_le`: the weighted pointwise bound from `‖w₂ f‖_{X₁} ≤ K`,
  `|f(y)| (|y|^{-9/10} + |y|^{1/16}) ≤ 4 K` on the open upper half-plane (**all** `f` continuous
  on the closed upper half-plane and odd in `x₀`).
* `abs_strainAtOrigin_le_of_sourceNorm_weight_le`: `|c_ω(f)| ≤ C₀ K` with the number
  `C₀ = 16 (10/9 + 16)` (all continuous `f` odd in `x₀`).
* `rescaledStrain_eq_neg_mixedCoefficient`: `u_x(0) = -c_Ω` for the main source `Ω` (**all**
  supported rescaled streams whose main source is in the weighted class).
* `exists_abs_rescaledStrain_sub_strainAtOrigin_le`: `|u_x(0) - c_ω(ω)| ≤ C C_l S M`, for all
  supported rescaled streams with `C_l (1 + S) < ν`, `‖w₂ ω‖_{X₁} ≤ M` and `|ω(y)| ≤ M |y|`.
* `exists_abs_rescaledStrain_le`: `|u_x(0)| ≤ C M` and `|c_ω(ω)| ≤ C M`, the same scope.

## Relations

The weighted form of (6.42) is `exists_sourceNorm_weight_mainSource_sub_le`
(`MainTermsWeighted.lean`). The identity `c_ω(f) = -c_f` is
`strainAtOrigin_eq_neg_mixedCoefficient` (`Origin.lean`), the strain `rescaledStrain` is defined
in `Stability/Linearization.lean`, and the Green representation of the main stream is
`mainStream_eqOn_quadrantPotential` (`MainTerms.lean`). The formula `u_x(0) = -φ_xy(0)` is in
`RescaledVelocity.lean`. The mixed coefficient with its bound
`abs_mixedCoefficient_le`, its linearity `mixedCoefficient_sub` and the two lemmas on the mixed
derivative named above are in PDEAtlas (namespace `IncompressibleFlow`).

In `Stability/`, `Stability/Rate.lean`, `Stability/FiniteRankBounds.lean` and
`Stability/ResidualJets.lean` use the comparison of the two strains, and
`Stability/FunctionalBounds.lean`, `Stability/FarFieldBounds.lean`,
`Stability/FiniteRankVorticity.lean` and `Stability/ProfileVelocityExpansion.lean` use the
sizes. `exists_abs_rescaledStrain_le` follows from `rescaledStrain_eq_neg_mixedCoefficient` and
from `abs_strainAtOrigin_le_of_sourceNorm_weight_le`, applied to the main source and to the
vorticity.

## What stays open

Nothing in this module. The threshold `ν` and the constant `C` are not computed. The bound
`|ω(y)| ≤ M |y|` is a hypothesis, as the term `‖|x|⁻¹ ω‖_∞` of (6.42).

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.40)-(6.43), Section 6.4.7 and
  (6.106).
-/

@[expose] public noncomputable section

open Set Filter GreenFunction IncompressibleFlow Boussinesq.BoundaryBlowup
open scoped Topology ENNReal

open PDE (contDiffAt_partialDeriv)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

local notation "𝐑" => PDE.Common.coordinateReflection

/-! ### The weighted class -/

/-- **The pointwise bound of the weighted class**: for `f` continuous on the closed upper
half-plane and odd in `x₀` there, `‖w₂ f‖_{X₁} ≤ K` with `w₂(x) = |x|²/(1 + |x|²)` gives
`|f(y)| (|y|^{-9/10} + |y|^{1/16}) ≤ 4 K` on the open upper half-plane. -/
theorem abs_mul_add_le_of_sourceNorm_weight_le {f : ℝ^2 → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hc : ContinuousOn f {y | 0 ≤ y 1}) (hodd : ∀ y, 0 ≤ y 1 → f (𝐑 0 y) = -f y)
    (h : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤ ENNReal.ofReal K) {y : ℝ^2}
    (hy : 0 < y 1) :
    |f y| * (‖y‖ ^ (-(9 / 10 : ℝ)) + ‖y‖ ^ (1 / 16 : ℝ)) ≤ 2 * (2 * K) := by
  have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hy
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  set r := ‖y‖ with hr_def
  have hw2 : Continuous fun x : ℝ^2 ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) :=
    (continuous_norm.pow 2).div (continuous_const.add (continuous_norm.pow 2)) fun x ↦ by positivity
  have hwc : ContinuousOn (fun x : ℝ^2 ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) {y | 0 ≤ y 1} :=
    hw2.continuousOn.mul hc
  have hwodd : ∀ x : ℝ^2, 0 ≤ x 1 → ‖𝐑 0 x‖ ^ 2 / (1 + ‖𝐑 0 x‖ ^ 2) * f (𝐑 0 x) =
      -(‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) := fun x hx ↦ by
    rw [PDE.Common.norm_coordinateReflection, hodd x hx]; ring
  have hb := abs_le_min_of_weightedNorm_le hK hwc hwodd
    ((le_max_right _ _).trans ((le_max_left _ _).trans h)) hy.le
  have hw : 0 < r ^ 2 / (1 + r ^ 2) := by positivity
  rw [abs_mul, abs_of_pos hw] at hb
  -- `r² |f y| ≤ (1 + r²) K min(r^{29/10}, r^{-1/16})`
  have hb' : r ^ 2 * |f y| ≤ (1 + r ^ 2) * (K * min (r ^ (29 / 10 : ℝ)) (r ^ (-(1 / 16) : ℝ))) := by
    have h1 : 0 < 1 + r ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hb h1.le
    rw [← mul_assoc, mul_div_cancel₀ _ h1.ne'] at this
    linarith
  have hmin : |f y| ≤ 2 * K * min (r ^ (9 / 10 : ℝ)) (r ^ (-(1 / 16) : ℝ)) := by
    have hr2 : 0 < r ^ 2 := by positivity
    rcases le_total r 1 with h1 | h1
    · -- near the origin
      have hm : min (r ^ (29 / 10 : ℝ)) (r ^ (-(1 / 16) : ℝ)) ≤ r ^ (9 / 10 : ℝ) * r ^ 2 := by
        refine (min_le_left _ _).trans (le_of_eq ?_)
        rw [show (29 / 10 : ℝ) = 9 / 10 + 2 by norm_num, Real.rpow_add hr, Real.rpow_two]
      have hpow : r ^ (9 / 10 : ℝ) ≤ r ^ (-(1 / 16) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hr h1 (by norm_num)
      rw [min_eq_left hpow]
      have h2 : 1 + r ^ 2 ≤ 2 := by nlinarith
      have h3 : r ^ 2 * |f y| ≤ r ^ 2 * (2 * K * r ^ (9 / 10 : ℝ)) := by
        calc r ^ 2 * |f y| ≤ (1 + r ^ 2) * (K * (r ^ (9 / 10 : ℝ) * r ^ 2)) :=
              hb'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hK)
                (by positivity))
          _ ≤ 2 * (K * (r ^ (9 / 10 : ℝ) * r ^ 2)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = r ^ 2 * (2 * K * r ^ (9 / 10 : ℝ)) := by ring
      exact le_of_mul_le_mul_left h3 hr2
    · -- far from the origin
      have hm : min (r ^ (29 / 10 : ℝ)) (r ^ (-(1 / 16) : ℝ)) ≤ r ^ (-(1 / 16) : ℝ) :=
        min_le_right _ _
      have hpow : r ^ (-(1 / 16) : ℝ) ≤ r ^ (9 / 10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      rw [min_eq_right hpow]
      have h2 : 1 + r ^ 2 ≤ 2 * r ^ 2 := by nlinarith
      have h3 : r ^ 2 * |f y| ≤ r ^ 2 * (2 * K * r ^ (-(1 / 16) : ℝ)) := by
        calc r ^ 2 * |f y| ≤ (1 + r ^ 2) * (K * r ^ (-(1 / 16) : ℝ)) :=
              hb'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hK)
                (by positivity))
          _ ≤ 2 * r ^ 2 * (K * r ^ (-(1 / 16) : ℝ)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = r ^ 2 * (2 * K * r ^ (-(1 / 16) : ℝ)) := by ring
      exact le_of_mul_le_mul_left h3 hr2
  exact abs_mul_add_le_of_le_min hy0 hmin

/-- **The 2D strain of a weighted source**: for `f` continuous, odd in `x₀` on the closed upper
half-plane, with `‖w₂ f‖_{X₁} ≤ K`, `|c_ω(f)| ≤ 4 (10/9 + 16) (4 K)`. -/
theorem abs_strainAtOrigin_le_of_sourceNorm_weight_le {f : ℝ^2 → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : Continuous f) (hodd : ∀ y, 0 ≤ y 1 → f (𝐑 0 y) = -f y)
    (h : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤ ENNReal.ofReal K) :
    |strainAtOrigin f| ≤ 4 * (10 / 9 + 16) * (4 * K) := by
  rw [strainAtOrigin_eq_neg_mixedCoefficient, abs_neg]
  have := abs_mixedCoefficient_le hf (by norm_num : (0 : ℝ) < 9 / 10)
    (by norm_num : (0 : ℝ) < 1 / 16) fun y hy ↦
      abs_mul_add_le_of_sourceNorm_weight_le hK hf.continuousOn hodd h hy
  convert this using 2
  · norm_num
  · ring

/-! ### The strain comparison -/

/-- **The 3D strain is minus the mixed coefficient of the main source**: for the rescaled stream
`φ` of `ω` with support size `S` and a main source `Ω` of (6.40) with `‖w₂ Ω‖_{X₁} ≤ K`,
`u_x(0) = -φ_xy(0) = -Ψ_xy(0) = -c_Ω`. -/
theorem rescaledStrain_eq_neg_mixedCoefficient {c S K : ℝ} {ω φ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S ω φ) (hK : 0 ≤ K)
    (hΩ : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * mainSource c ω φ x) ≤
      ENNReal.ofReal K) :
    rescaledStrain c φ = -mixedCoefficient (mainSource c ω φ) := by
  have hc := hS.scale_pos
  set Ω := mainSource c ω φ with hΩdef
  have hΩc : Continuous Ω := continuous_mainSource hS
  have hΩs : HasCompactSupport Ω := hasCompactSupport_mainSource hc ω φ
  have hΩodd : ∀ y, 0 ≤ y 1 → Ω (𝐑 0 y) = -Ω y := fun y hy ↦ mainSource_coordinateReflection hS hy
  have hM : ∀ y : ℝ^2, 0 < y 1 →
      |Ω y| * (‖y‖ ^ (-(9 / 10 : ℝ)) + ‖y‖ ^ (1 / 16 : ℝ)) ≤ 2 * (2 * K) := fun y hy ↦
    abs_mul_add_le_of_sourceNorm_weight_le hK hΩc.continuousOn hΩodd hΩ hy
  have hα : (0 : ℝ) < 9 / 10 := by norm_num
  have hβ : (0 : ℝ) < 1 / 16 := by norm_num
  set G := halfSpaceGreenPotential Ω with hG
  -- the main stream is the half-plane Green potential of `Ω` on the closed half-plane
  have heq : EqOn (mainStream c φ) G {y : ℝ^2 | 0 ≤ y 1} := fun y hy ↦
    (mainStream_eqOn_quadrantPotential hS hy).trans
      (halfSpaceGreenPotential_eq_quadrantPotential hΩc hΩs hΩodd y).symm
  have hΨ : ContDiff ℝ 2 (mainStream c φ) := contDiff_mainStream hc hS.stream.contDiff
  have hG1 : ContDiff ℝ 1 G := contDiff_one_halfSpaceGreenPotential hΩc hΩs
  have hL := hasFDerivAt_fderiv_greenPotential_zero hΩc hΩs (fun y hy ↦ hΩodd y hy.le) hα hβ hM
  have hd1 : DifferentiableAt ℝ (∂[(1 : Fin 2)] G) 0 :=
    (hL.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0)).differentiableAt
  have hΨ1 : DifferentiableAt ℝ (∂[(1 : Fin 2)] (mainStream c φ)) 0 :=
    (contDiffAt_partialDeriv 1 hΨ.contDiffAt 1).differentiableAt (by norm_num)
  have hmix := mixedDeriv_eq_of_eqOn_closedUpperHalfPlane heq
    (fun y _ ↦ (hΨ.differentiable (by norm_num)) y) (fun y _ ↦ (hG1.differentiable one_ne_zero) y)
    hΨ1 hd1
  have hcoef := (mixedDeriv_greenPotential_zero hΩc hΩs (fun y hy ↦ hΩodd y hy.le) hα hβ hM).1
  change (∂[(0 : Fin 2)] (fun y ↦ rescaledVelocity c φ y 0)) 0 = _
  rw [partialDeriv_rescaledVelocity_zero_zero hS.stream, ← mixedDeriv_mainStream_zero hS, hmix,
    hcoef]

/-- **The 3D strain against the 2D strain** (Part I, Sections 6.4.7 and 6.4.9). There are
`ν < 1/32` and `C` such that, whenever `φ` is the rescaled stream function of `ω` with support size
`S`, `C_l (1 + S) < ν`, `‖w₂ ω‖_{X₁} ≤ M` for `w₂(x) = |x|²/(1 + |x|²)` and `|ω(y)| ≤ M |y|` on the
open upper half-plane, the strain `u_x(0)` of the rescaled velocity and the strain functional
`c_ω(ω)` of the Boussinesq energy satisfy `|u_x(0) - c_ω(ω)| ≤ C C_l S M`.

So the Euler strain may be replaced by the Boussinesq functional at the cost of a term of the
size `C_l S`. Proof: `u_x(0)` is minus the mixed coefficient of the main source `Ω`, and
`c_ω(ω)` is minus the mixed coefficient of `ω`. The coefficient is linear in the source, and the
coefficient of `Ω - ω` is bounded by the weighted norm of `Ω - ω`, which is at most `C C_l S M`
by the weighted form of (6.42). -/
theorem exists_abs_rescaledStrain_sub_strainAtOrigin_le :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x) ≤ ENNReal.ofReal M →
        (∀ y : ℝ^2, 0 < y 1 → |ω y| ≤ M * ‖y‖) →
        |rescaledStrain c φ - strainAtOrigin ω| ≤ C * c * S * M := by
  obtain ⟨ν, C₀, hν, hν32, hC₀, h⟩ := exists_sourceNorm_weight_mainSource_sub_le
  refine ⟨ν, 4 * (10 / 9 + 16) * (4 * C₀), hν, hν32, by positivity,
    fun c S M ω φ hS hcS hω hlin ↦ ?_⟩
  obtain ⟨hsub, hΩ⟩ := h hS hcS hω hlin
  have hc := hS.scale_pos
  have hS0 : 0 ≤ S := zero_le_one.trans hS.one_le
  have hM0 : 0 ≤ M := by
    have h1 := hlin (EuclideanSpace.single 1 1) (by simp)
    rw [PiLp.norm_single, norm_one, mul_one] at h1
    exact (abs_nonneg _).trans h1
  have hK : 0 ≤ C₀ * c * S * M := by positivity
  set Ω := mainSource c ω φ with hΩdef
  have hΩc : Continuous Ω := continuous_mainSource hS
  have hΩodd : ∀ y, 0 ≤ y 1 → Ω (𝐑 0 y) = -Ω y := fun y hy ↦ mainSource_coordinateReflection hS hy
  have hωodd : ∀ y, 0 ≤ y 1 → ω (𝐑 0 y) = -ω y := hS.odd
  have hstrain := rescaledStrain_eq_neg_mixedCoefficient hS (by positivity) hΩ
  have hMΩ : ∀ y : ℝ^2, 0 < y 1 →
      |Ω y| * (‖y‖ ^ (-(9 / 10 : ℝ)) + ‖y‖ ^ (1 / 16 : ℝ)) ≤ 2 * (2 * (C₀ * M)) := fun y hy ↦
    abs_mul_add_le_of_sourceNorm_weight_le (by positivity) hΩc.continuousOn hΩodd hΩ hy
  have hMω : ∀ y : ℝ^2, 0 < y 1 →
      |ω y| * (‖y‖ ^ (-(9 / 10 : ℝ)) + ‖y‖ ^ (1 / 16 : ℝ)) ≤ 2 * (2 * M) := fun y hy ↦
    abs_mul_add_le_of_sourceNorm_weight_le hM0 hS.continuous.continuousOn hωodd hω hy
  have hMD : ∀ y : ℝ^2, 0 < y 1 →
      |Ω y - ω y| * (‖y‖ ^ (-(9 / 10 : ℝ)) + ‖y‖ ^ (1 / 16 : ℝ)) ≤
        2 * (2 * (C₀ * c * S * M)) := fun y hy ↦
    abs_mul_add_le_of_sourceNorm_weight_le (f := fun y ↦ Ω y - ω y) hK
      (hΩc.sub hS.continuous).continuousOn
      (fun y hy ↦ by simp only [hΩodd y hy, hωodd y hy]; ring) hsub hy
  have hlinear := mixedCoefficient_sub hΩc hS.continuous (by norm_num : (0 : ℝ) < 9 / 10)
    (by norm_num : (0 : ℝ) < 1 / 16) hMΩ hMω
  have hbound := abs_mixedCoefficient_le (hΩc.sub hS.continuous) (f := fun y ↦ Ω y - ω y)
    (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num : (0 : ℝ) < 1 / 16) hMD
  rw [hstrain, strainAtOrigin_eq_neg_mixedCoefficient,
    show -mixedCoefficient Ω - -mixedCoefficient ω = -(mixedCoefficient Ω - mixedCoefficient ω)
      by ring, ← hlinear, abs_neg]
  convert hbound using 1
  norm_num
  ring

/-- **The sizes of the two strains**: under the hypotheses of
`exists_abs_rescaledStrain_sub_strainAtOrigin_le`, `|u_x(0)| ≤ C M` and `|c_ω(ω)| ≤ C M`. -/
theorem exists_abs_rescaledStrain_le :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x) ≤ ENNReal.ofReal M →
        (∀ y : ℝ^2, 0 < y 1 → |ω y| ≤ M * ‖y‖) →
        |rescaledStrain c φ| ≤ C * M ∧ |strainAtOrigin ω| ≤ C * M := by
  obtain ⟨ν, C₀, hν, hν32, hC₀, h⟩ := exists_sourceNorm_weight_mainSource_sub_le
  refine ⟨ν, 4 * (10 / 9 + 16) * (4 * (C₀ + 1)), hν, hν32, by positivity,
    fun c S M ω φ hS hcS hω hlin ↦ ?_⟩
  obtain ⟨-, hΩ⟩ := h hS hcS hω hlin
  have hM0 : 0 ≤ M := by
    have h1 := hlin (EuclideanSpace.single 1 1) (by simp)
    rw [PiLp.norm_single, norm_one, mul_one] at h1
    exact (abs_nonneg _).trans h1
  have hΩc : Continuous (mainSource c ω φ) := continuous_mainSource hS
  have hΩodd : ∀ y, 0 ≤ y 1 → mainSource c ω φ (𝐑 0 y) = -mainSource c ω φ y :=
    fun y hy ↦ mainSource_coordinateReflection hS hy
  have hstrain := rescaledStrain_eq_neg_mixedCoefficient hS (by positivity) hΩ
  have h1 := abs_strainAtOrigin_le_of_sourceNorm_weight_le (by positivity) hΩc hΩodd hΩ
  have h2 := abs_strainAtOrigin_le_of_sourceNorm_weight_le hM0 hS.continuous hS.odd hω
  rw [strainAtOrigin_eq_neg_mixedCoefficient, abs_neg] at h1
  rw [hstrain, abs_neg]
  constructor
  · refine h1.trans ?_
    have : C₀ * M ≤ (C₀ + 1) * M := by nlinarith
    nlinarith
  · refine h2.trans ?_
    have : M ≤ (C₀ + 1) * M := by nlinarith
    nlinarith

end Euler.BoundaryBlowup
