/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Leray.UnstableData
public import NavierStokes.Nonuniqueness.Exact.Localization.CutoffEstimate

/-!
# The fixed point for every localization

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, pp. 16-19:

> Construction of cutoff. […] `u_in = u_loc + w` […] We fix `p = 4` from now on. […] Hence, by
> the Banach fixed-point theorem, `T` has a fixed point for each sufficiently small admissible
> choice of `U_j⁰`.

## Motivation

The fixed point of `Exact.Leray.FixedPoint` and `Exact.Leray.UnstableData` is for the explicit
cutoff of PDEAtlas. The paper builds its cutoff with a Bogovskii operator. Does the fixed point
exist for the paper's cutoff, and for every decomposition `u_in = u_loc + w` with the printed
properties?

## The idea

The contraction uses the cutoff through (2.28) only. For a localization, with `p = 4`, `‖L_far(τ)‖`
and `‖F(τ)‖` are at most `C e^{τ/8} R^{-1/4}` for `τ ≤ 0` (`Exact.Localization.CutoffEstimate`).
Since the weight `η` of a dichotomy is at most `1/16`, this is at most `e^{ητ}`, respectively
`e^{2ητ}`, times `C R^{-1/4}`. So `τ ↦ e^{-ητ} L_far(τ)` and `τ ↦ e^{-2ητ} F(τ)` are bounded
continuous paths of norm at most `C R^{-1/4} = C ρ⁻²`, with the weight `ρ = R^{1/8}` of `X`. This is
(2.28) in the weights of `X`, and the contraction of `existsUnique_fixedPoint_of_bounds` applies.

## Main results

All for **all** localizations `h` of any datum (the cutoff with a Bogovskii operator is one:
`isLocalization_bogovskii`), **all** unstable profiles `D` of PDEAtlas, **all** dichotomies
`d : D.Dichotomy`, and `p = 4`.

* `IsLocalization.coefficientPath`, `IsLocalization.forcingPath`: the paths of `L_far` and `F`
  in the weights of `X`.
* `IsLocalization.bounds` (`R ≥ 1`): (2.28) in the weights of `X`.
* `IsLocalization.exists_radius`: `C R^{-1/8} ≤ 1/6` for all large `R`.
* `IsLocalization.existsUnique_fixedPoint_of_datum` (`R ≥ 1` with `C R^{-1/8} ≤ 1/6`, all
  `x ∈ H³` with `R^{1/8} M_u ‖x‖_{H²} ≤ 1/4`; the data of the paper are those with `P x = x`):
  exactly one fixed point of `T` in the unit ball of `X`.
* `IsLocalization.exists_fixedPoint`: for every large `R` there is a nonzero datum in the
  unstable subspace that satisfies the smallness condition, so the premises can hold.
* `exists_fixedPoint_bogovskii` (**all** unstable profiles): the same for a localization of the
  far field `|x|⁻¹ A(x/|x|)` of the profile built with a Bogovskii operator of the shells.
* `terminal_fixedPoint_of_datum` and `datum_injective` of `Exact.Leray.UnstableData` hold for any
  coefficient and forcing paths, so they apply to these fixed points: `P U(0) = x`, and
  different data give different fixed points.
* `coefficientPath_explicit`, `forcingPath_explicit`: for the explicit localization the paths
  are PDEAtlas's `cutoffCoefficientPath` and `cutoffForcingPath`, so the fixed point equation
  is the one of `Exact.Leray.UnstableData`.

## Readings

* `p = 4`, as the paper fixes, and the weight of `X` is `R^{1/8}`. The time weight is
  `e^{-ητ}` with the weight `η ≤ 1/16` of the dichotomy; for `Exact.rieszDichotomy` it is the
  paper's `δ`.
* The unstable subspace is the range of the real projection `P` of the dichotomy, as in
  `Exact.Leray.UnstableData`; for `Exact.rieszDichotomy` it is `⊕_j X_j`
  (`Exact.Leray.FixedPointAllModes`).
* The constants of (2.28) are the ones that `IsLocalization.norm_cutoffCoefficient_le` and
  `IsLocalization.norm_cutoffForcing_le` provide; they are not computed.

## Relations

Uses `existsUnique_fixedPoint_of_bounds`, `exists_radius_of_nonneg`, `unstablePath`,
`exists_datum` (small multiples of the unstable eigenvector, one family of admissible data),
`isLocalization_bogovskii`, `IsLocalization.norm_cutoffCoefficient_le`,
`IsLocalization.norm_cutoffForcing_le` and PDEAtlas's `ofAncientBound`.

## What stays open

Nothing in this file. The fixed points are solutions of the Navier–Stokes equations
(`Exact.Leray.Family`: the bootstrap, the conclusion of the proof and Theorem 1, for every dichotomy
and every localization).
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace HeatEquation.WholeSpace
open PDE.Analysis.Evolution PDE.Common NavierStokes.SobolevConvection NavierStokes.Selfsimilar
open scoped Sobolev BoundedContinuousFunction ENNReal

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

namespace IsLocalization

variable {uin : ℝ^3 → ℝ^3} {uloc w : ℝ → ℝ^3 → ℝ^3} (h : IsLocalization uin uloc w)
  (D : Nonuniqueness.UnstableProfile)

/-- With `p = 4` the factor of (2.26) is `e^{τ/8} R^{-1/4}`. -/
theorem rpow_four {R : ℝ} (hR : 0 < R) (τ : ℝ) :
    (Real.exp (τ / 2) / R) ^ (1 - 3 / (4 : ℝ≥0∞).toReal) =
      Real.exp (τ / 8) * R ^ (-(1 / 4 : ℝ)) := by
  have e : 1 - 3 / (4 : ℝ≥0∞).toReal = 1 / 4 := by
    rw [ENNReal.toReal_ofNat]
    norm_num
  rw [e, Real.div_rpow (Real.exp_pos _).le hR.le, ← Real.exp_mul, Real.rpow_neg hR.le,
    show τ / 2 * (1 / 4) = τ / 8 by ring]
  exact div_eq_mul_inv _ _

/-- A constant of the first bound of (2.28), for `p = 4` and `L_far : H³ → H²`. -/
def coefficientConstant : ℝ :=
  (h.norm_cutoffCoefficient_le (p := 4) (by norm_num) (by simp) 2).choose

/-- The constant of `L_far` is nonnegative. -/
theorem coefficientConstant_nonneg : 0 ≤ h.coefficientConstant :=
  (h.norm_cutoffCoefficient_le (p := 4) (by norm_num) (by simp) 2).choose_spec.1

/-- `‖L_far(τ)‖_{H³ → H²} ≤ e^{τ/8} C R^{-1/4}` for `p = 4`. -/
theorem norm_cutoffCoefficient_four_le {R : ℝ} (hR : 0 < R) (τ : ℝ) :
    ‖h.cutoffCoefficient (p := 4) (by norm_num) (by simp) hR 2 τ‖ ≤
      Real.exp (τ / 8) * (h.coefficientConstant * R ^ (-(1 / 4 : ℝ))) := by
  have h1 := (h.norm_cutoffCoefficient_le (p := 4) (by norm_num)
    (by simp) 2).choose_spec.2 R hR τ
  rw [rpow_four hR] at h1
  exact h1.trans_eq (by rw [coefficientConstant]; ring)

/-- A constant of the third bound of (2.28), for `p = 4` and `F ∈ H²`. -/
def forcingConstant : ℝ :=
  (h.norm_cutoffForcing_le D (p := 4) (by norm_num) le_rfl 2).choose

/-- The constant of `F` is nonnegative. -/
theorem forcingConstant_nonneg : 0 ≤ h.forcingConstant D :=
  (h.norm_cutoffForcing_le D (p := 4) (by norm_num) le_rfl 2).choose_spec.1

/-- `‖F(τ)‖_{H²} ≤ e^{τ/8} C R^{-1/4}` for `p = 4`, `R ≥ 1` and `τ ≤ 0`. -/
theorem norm_cutoffForcing_four_le {R : ℝ} (hR : 1 ≤ R) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖h.cutoffForcing D (p := 4) (by norm_num) le_rfl (zero_lt_one.trans_le hR) 2 τ‖ ≤
      Real.exp (τ / 8) * (h.forcingConstant D * R ^ (-(1 / 4 : ℝ))) := by
  have h1 := (h.norm_cutoffForcing_le D (p := 4) (by norm_num)
    le_rfl 2).choose_spec.2 R hR τ hτ
  rw [rpow_four (zero_lt_one.trans_le hR)] at h1
  exact h1.trans_eq (by rw [forcingConstant]; ring)

variable {D} (d : D.Dichotomy)

/-- **The path of `L_far : H³ → H²` in the weight of `X`**: `τ ↦ e^{-ητ} L_far(τ)` for `τ ≤ 0`,
a bounded continuous path. -/
def coefficientPath {R : ℝ} (hR : 0 < R) : Iic (0 : ℝ) →ᵇ (VectorH 3 3 →L[ℝ] VectorH 3 2) :=
  ofAncientBound d.η
    ⟨h.cutoffCoefficient (p := 4) (by norm_num) (by simp) hR 2,
      h.continuous_cutoffCoefficient (by norm_num) (by simp) hR 2⟩
    (h.coefficientConstant * R ^ (-(1 / 4 : ℝ))) fun τ hτ ↦
      (h.norm_cutoffCoefficient_four_le hR τ).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by
          nlinarith [mul_nonneg (sub_nonneg.mpr d.η_le) (neg_nonneg.mpr hτ)]))
        (mul_nonneg h.coefficientConstant_nonneg (Real.rpow_nonneg hR.le _)))

/-- **The path of `F` in `H²` in the weight of `X`**: `τ ↦ e^{-2ητ} F(τ)` for `τ ≤ 0`, a
bounded continuous path. -/
def forcingPath {R : ℝ} (hR : 1 ≤ R) : Iic (0 : ℝ) →ᵇ VectorH 3 2 :=
  ofAncientBound (2 * d.η)
    ⟨h.cutoffForcing D (p := 4) (by norm_num) le_rfl (zero_lt_one.trans_le hR) 2,
      h.continuous_cutoffForcing D (by norm_num) le_rfl (zero_lt_one.trans_le hR) 2⟩
    (h.forcingConstant D * R ^ (-(1 / 4 : ℝ))) fun τ hτ ↦
      (h.norm_cutoffForcing_four_le D hR hτ).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by
          nlinarith [mul_nonneg (sub_nonneg.mpr d.η_le) (neg_nonneg.mpr hτ)]))
        (mul_nonneg (h.forcingConstant_nonneg D)
          (Real.rpow_nonneg (zero_le_one.trans hR) _)))

variable (D) in
/-- The constant `K` of (2.28) in the weights, for a localization: the larger of the constants
of `L_far`, of `F`, and of the norm of the convection. -/
def coefficientBound : ℝ :=
  max (max h.coefficientConstant (h.forcingConstant D))
    ‖(convection : VectorH 3 3 →L[ℝ] VectorH 3 3 →L[ℝ] VectorH 3 2)‖

/-- **(2.28) in the weights of `X`, for every localization** at radius `R ≥ 1`: the path of
`L_far` and the path of `F` have norms at most `K R^{-1/4} = K ρ⁻²`, and the convection has
norm at most `K`. -/
theorem bounds {R : ℝ} (hR : 1 ≤ R) :
    Contraction.Bounds (cutoffWeight R) (h.coefficientBound D)
      (h.coefficientPath d (zero_lt_one.trans_le hR)) (-convection) (h.forcingPath d hR) where
  one_le := one_le_cutoffWeight hR
  norm_L_le := by
    have hR0 := zero_lt_one.trans_le hR
    have hr := Real.rpow_nonneg hR0.le (-(1 / 4 : ℝ))
    rw [inv_cutoffWeight_sq hR0]
    exact (norm_ofAncientBound_le _ _ (mul_nonneg h.coefficientConstant_nonneg hr) _).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hr)
  norm_B_le := (norm_neg convection).trans_le (le_max_right _ _)
  norm_f_le := by
    have hR0 := zero_lt_one.trans_le hR
    have hr := Real.rpow_nonneg hR0.le (-(1 / 4 : ℝ))
    rw [inv_cutoffWeight_sq hR0]
    exact (norm_ofAncientBound_le _ _ (mul_nonneg (h.forcingConstant_nonneg D) hr) _).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hr)

/-- **"Choose `R` so large"** (p. 19), for a localization: there is `R₀ ≥ 1` such that
`C R^{-1/8} ≤ 1/6` for every `R ≥ R₀`, with `C` the bound of the Green operator times `K`. -/
theorem exists_radius :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R, R₀ ≤ R →
      d.greenConstant * h.coefficientBound D * (cutoffWeight R)⁻¹ ≤ 1 / 6 :=
  exists_radius_of_nonneg (mul_nonneg d.greenConstant_nonneg
    ((norm_nonneg (convection : VectorH 3 3 →L[ℝ] VectorH 3 3 →L[ℝ] VectorH 3 2)).trans
      (le_max_right _ _)))

/-- **The fixed point of `T` for every localization and every unstable datum** (pp. 18-19, with
the cutoff of p. 16). Let `R ≥ 1` be so large that `C R^{-1/8} ≤ 1/6`, and let `x ∈ H³` satisfy
`R^{1/8} M_u ‖x‖_{H²} ≤ 1/4`. Then exactly one path `u` with `‖U‖_X ≤ 1` solves
`u = b_x + G(f + L u - B(u, u))`, where `b_x` is the free path of `x`, and `L` and `f` are the
paths of `L_far` and `F` of the localization. The statement does not need `x` in the unstable
subspace; if `P x = x`, then `P U(0) = x` (`terminal_fixedPoint_of_datum`). -/
theorem existsUnique_fixedPoint_of_datum {R : ℝ} (hR : 1 ≤ R)
    (hRlarge : d.greenConstant * h.coefficientBound D * (cutoffWeight R)⁻¹ ≤ 1 / 6)
    {x : VectorH 3 3}
    (hsmall : cutoffWeight R * (d.Mu * ‖vectorLower 3 2 x‖) ≤ 1 / 4) :
    ∃! u : Iic (0 : ℝ) →ᵇ VectorH 3 3, Contraction.xNorm (cutoffWeight R) u ≤ 1 ∧
      u = unstablePath d x + d.green (fullPathForcing
        (h.coefficientPath d (zero_lt_one.trans_le hR)) (-convection) (h.forcingPath d hR) u) :=
  existsUnique_fixedPoint_of_bounds d (h.bounds d hR) hRlarge
    ((mul_le_mul_of_nonneg_left (norm_unstablePath_le d x)
      (zero_le_one.trans (one_le_cutoffWeight hR))).trans hsmall)

/-- **The premises can hold**: for every localization there is `R₀ ≥ 1` such that for every
`R ≥ R₀` some nonzero `x` in the unstable subspace has exactly one fixed point of `T` in the
unit ball of `X`. The datum is a small multiple of the unstable eigenvector. -/
theorem exists_fixedPoint :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (R : ℝ) (hR : 1 ≤ R), R₀ ≤ R →
      ∃ x : VectorH 3 3, x ≠ 0 ∧ d.P x = x ∧
        ∃! u : Iic (0 : ℝ) →ᵇ VectorH 3 3, Contraction.xNorm (cutoffWeight R) u ≤ 1 ∧
          u = unstablePath d x + d.green (fullPathForcing
            (h.coefficientPath d (zero_lt_one.trans_le hR)) (-convection)
            (h.forcingPath d hR) u) := by
  obtain ⟨R₀, h1, hR₀⟩ := h.exists_radius d
  refine ⟨R₀, h1, fun R hR hRR ↦ ?_⟩
  obtain ⟨x, hx0, hPx, hsmall⟩ := exists_datum d hR
  exact ⟨x, hx0, hPx, h.existsUnique_fixedPoint_of_datum d hR (hR₀ R hRR) hsmall⟩

end IsLocalization

/-- **The fixed point for the cutoff of the paper** (pp. 16-19). For the far field
`u_in(x) = |x|⁻¹ A(x/|x|)` of an unstable profile there is a Bogovskii operator `B` of the shells
such that `u_loc = χ u_in - B(∇χ·u_in)`, `w = (1 - χ) u_in + B(∇χ·u_in)` is a localization, and for
every large `R` some nonzero datum in the unstable subspace has exactly one fixed point of `T`
in the unit ball of `X`. -/
theorem exists_fixedPoint_bogovskii {D : Nonuniqueness.UnstableProfile} (d : D.Dichotomy) :
    ∃ (B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3)
      (h : IsLocalization (fun x ↦ ‖x‖⁻¹ • D.A x) (bogovskiiDatum B fun x ↦ ‖x‖⁻¹ • D.A x)
        (bogovskiiRemainder B fun x ↦ ‖x‖⁻¹ • D.A x)),
      IsBogovskiiShell B ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (R : ℝ) (hR : 1 ≤ R), R₀ ≤ R →
        ∃ x : VectorH 3 3, x ≠ 0 ∧ d.P x = x ∧
          ∃! u : Iic (0 : ℝ) →ᵇ VectorH 3 3, Contraction.xNorm (cutoffWeight R) u ≤ 1 ∧
            u = unstablePath d x + d.green (fullPathForcing
              (h.coefficientPath d (zero_lt_one.trans_le hR)) (-convection)
              (h.forcingPath d hR) u) := by
  obtain ⟨B, hB, h⟩ := isLocalization_bogovskii (fun x _ hc ↦ D.farField_smul x hc)
    (fun _ hx ↦ D.contDiffAt_farField hx) D.datum_divergenceFree
  exact ⟨B, h, hB, h.exists_fixedPoint d⟩

variable {D : Nonuniqueness.UnstableProfile} (d : D.Dichotomy)

/-- For the explicit localization the path of `L_far` is PDEAtlas's `cutoffCoefficientPath`. -/
theorem coefficientPath_explicit {R : ℝ} (hR : 0 < R) :
    (isLocalization_explicit (fun x _ hc ↦ D.farField_smul x hc)
      (fun _ hx ↦ D.contDiffAt_farField hx) D.datum_divergenceFree).coefficientPath d hR =
        cutoffCoefficientPath D R d.η := by
  rw [cutoffCoefficientPath, cutoffCoefficientPathOfOrder, dite_eq_left d.η_le]
  rfl

/-- For the explicit localization the path of `F` is PDEAtlas's `cutoffForcingPath`. So the
fixed point equation of `IsLocalization.existsUnique_fixedPoint_of_datum` is the one of
`Exact.existsUnique_fixedPoint_of_datum`, with PDEAtlas's `ancientForcing`. -/
theorem forcingPath_explicit {R : ℝ} (hR : 1 ≤ R) :
    (isLocalization_explicit (fun x _ hc ↦ D.farField_smul x hc)
      (fun _ hx ↦ D.contDiffAt_farField hx) D.datum_divergenceFree).forcingPath d hR =
        cutoffForcingPath D R d.η := by
  rw [cutoffForcingPath, cutoffForcingPathOfOrder, dite_eq_left d.η_le]
  rfl

end NavierStokes.Nonuniqueness.Exact
