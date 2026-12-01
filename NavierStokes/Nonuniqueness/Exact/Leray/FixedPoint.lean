/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Leray.Contraction
public import Upstream.PDEAtlas.Fluid.NavierStokes.Selfsimilar.ProfileDichotomy

/-!
# The fixed point of Section 2.2 in the space `X`, for any dichotomy

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, pp. 18-19: the map
`T` of (2.30) on the unit ball of `X`, with
`‖U‖_X = sup_{τ ≤ 0} R^{(p-3)/(2p)} e^{-δτ} ‖U(·, τ)‖_{H³}` and `p = 4`, so the weight is
`R^{1/8}`.

## Motivation

The contraction argument of `Exact.Leray.Contraction` is abstract. For which splittings of the
linearized evolution and which cutoffs do its hypotheses hold, and how does its fixed point
compare with the one that the existing proof of this level uses? The existing proof closes its
fixed point in a ball whose radius does not depend on `R`; the paper's ball has radius
`R^{-1/8}`.

## The idea

An exponential dichotomy `d` of the linearized flow between `H²` and `H³`, in the form of
PDEAtlas (`ProfileDichotomy`), has a weight `η ≤ 1/16`, the mixed Green operator `G` of its
stable and unstable kernels with `‖G‖ ≤ Γ` (`d.green`, the two integrals of (2.30), and
`d.norm_green_le`, which is (2.32)), and the free unstable paths `b c`, which decode to
`τ ↦ e^{μτ} c e` for an unstable eigenvector `e`. PDEAtlas also has the paths of `L_far` and `F`
for its cutoff at radius `R` with any weight `η ≤ 1/16`, with norms at most a constant times
`R^{-1/4}`, which is (2.28) in the weights. Since `R^{-1/4} = ρ⁻²` for `ρ = R^{1/8}`, these are
the hypotheses of the abstract contraction with one component, and it gives the fixed point of
`U = T(U)` in the unit ball of `X` for `R` large and small data
(`existsUnique_fixedPoint`).

Two dichotomies matter. `Exact.rieszDichotomy` has all unstable modes and the weight `δ` of the
paper. `UnstableProfile.dichotomy` is the one that the existing proof uses: a path in the unit
ball of `X` has supremum norm at most `R^{-1/8}`, and once that is below the radius of
PDEAtlas's ball, the fixed point in the unit ball of `X` lies in that ball and solves the same
equation, so it is PDEAtlas's `ancientCorrection` (`eq_ancientCorrection`). So the solutions
that the existing proof builds are, for small amplitudes, fixed points in the unit ball of `X`,
and they inherit the bound `‖U_cor(τ)‖_{H³} ≤ R^{-1/8} e^{ητ}` (`xNorm_ancientCorrection_le`).

## Main results

"All dichotomies" means all `d : D.Dichotomy`, for all unstable profiles `D` of PDEAtlas.

* `existsUnique_fixedPoint_of_bounds` (**all** dichotomies, all coefficient paths `L` and
  forcing paths `f` with (2.28) in the weights of `X`, free paths `b` with `ρ ‖b‖ ≤ 1/4`):
  exactly one fixed point of `T` in the unit ball of `X`. The cutoff enters through `L` and
  `f` only. Its unstable part at `τ = 0` is that of `b`
  (`ProfileDichotomy.projection_terminal_of_fixedPoint`, staged).
* `bounds_cutoff` (**all** `D`, all weights `η ≤ 1/16`, `R ≥ 1`): (2.28) in the weights of `X`
  for the cutoff of PDEAtlas.
* `existsUnique_fixedPoint_of_path` (**all** dichotomies, `R ≥ 1` with `C R^{-1/8} ≤ 1/6`, free
  paths `b` with `R^{1/8} ‖b‖ ≤ 1/4`): the case of the cutoff of PDEAtlas.
* `existsUnique_fixedPoint` (amplitudes `c` with `R^{1/8} |c| ‖e‖ ≤ 1/4`): the case of the free
  path of the datum `c e`.
* `exists_radius_of_nonneg` (**all** constants `C ≥ 0`), `exists_radius` (**all**
  dichotomies): "Choose `R` so large": the condition on `R` holds from some `R₀ ≥ 1` on.
* `amplitude_injective` (**all** dichotomies, all `L`, `f`): `P U(0) = c e`, so different
  amplitudes give different fixed points.
* `eq_ancientCorrection`, `xNorm_ancientCorrection_le` (**all** `D`, the dichotomy that
  PDEAtlas chooses, `R` above the thresholds, small amplitudes): the fixed point is PDEAtlas's
  `ancientCorrection`, which therefore lies in the unit ball of `X`.

## Readings

* The unstable part is one real projection `P`, the projection of the dichotomy. For
  `Exact.rieszDichotomy` it is the sum of the Riesz projections `P_{λ_j}` of all eigenvalues
  with positive real part, and the weight is the `δ` of the paper. The paper writes one
  component of `T` for each `P_{λ_j}`; their sum is the unstable integral of `d.green`. For
  PDEAtlas's chosen dichotomy the range of `P` holds the modes whose rate is above its weight,
  and is not known to hold all modes with `Re λ > 0`.
* The data of this file are on the line of one unstable eigenvector, `U⁰ = c e`.
  `Exact.Leray.UnstableData` has every datum in the range of `P`.
* The cutoff is PDEAtlas's explicit localization of the datum, which has the properties that
  the paper obtains from the Bogovskii operator. `Exact.Leray.FixedPointLocalization` has the fixed
  point for every localization.

## Relations

Uses `Contraction.existsUnique_fixedPoint` with one component, PDEAtlas's
`norm_cutoffCoefficientPath_le`, `norm_cutoffForcingPath_le` and `eq_ancientCorrection`, and the
staged `ProfileDichotomy.green`, `norm_green_le`, `projection_terminal_of_fixedPoint` and
`cutoffPathForcing`. The profile is PDEAtlas's `UnstableProfile`; a profile of Section 2.2 with
an axisymmetric datum is one (`Exact.UnstableProfile.toAxisymmetric`).

## What stays open

Nothing in this file. The component form of (2.30), with each `P_{λ_j}` applied to the fixed
point, is `unstableProjection_eq_duhamel` (`Exact/Leray/FixedPointAllModes.lean`).
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace HeatEquation.WholeSpace
open PDE.Analysis.Evolution PDE.Common NavierStokes.SobolevConvection NavierStokes.Selfsimilar
open scoped Sobolev BoundedContinuousFunction

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

/-- The weight `R^{(p-3)/(2p)}` of the norm of `X`, with `p = 4`: `R^{1/8}`. -/
def cutoffWeight (R : ℝ) : ℝ :=
  R ^ (1 / 8 : ℝ)

/-- The weight is at least one for `R ≥ 1`. -/
theorem one_le_cutoffWeight {R : ℝ} (hR : 1 ≤ R) : 1 ≤ cutoffWeight R :=
  Real.one_le_rpow hR (by norm_num)

/-- `R^{-1+3/p} = R^{-1/4}` is the inverse square of the weight. -/
theorem inv_cutoffWeight_sq {R : ℝ} (hR : 0 < R) :
    (cutoffWeight R)⁻¹ ^ 2 = R ^ (-(1 / 4 : ℝ)) := by
  rw [cutoffWeight, ← Real.rpow_neg hR.le, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
  norm_num

variable (D : Nonuniqueness.UnstableProfile)

/-- The constant `K` of (2.28) in the weights: the larger of the constants of the coefficient
path, of the forcing path, and of the norm of the convection. -/
def coefficientBound : ℝ :=
  max (max (cutoffCoefficientConstant D 2) (cutoffForcingConstant D 2))
    ‖(convection : VectorH 3 3 →L[ℝ] VectorH 3 3 →L[ℝ] VectorH 3 2)‖

/-- The constant of the coefficient path is at most `K`. -/
theorem cutoffCoefficientConstant_le : cutoffCoefficientConstant D 2 ≤ coefficientBound D :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- The constant of the forcing path is at most `K`. -/
theorem cutoffForcingConstant_le : cutoffForcingConstant D 2 ≤ coefficientBound D :=
  (le_max_right _ _).trans (le_max_left _ _)

/-- The norm of the convection is at most `K`. -/
theorem norm_convection_le_coefficientBound :
    ‖(convection : VectorH 3 3 →L[ℝ] VectorH 3 3 →L[ℝ] VectorH 3 2)‖ ≤ coefficientBound D :=
  le_max_right _ _

/-- **(2.28) in the weights of `X`**, for the cutoff of PDEAtlas at radius `R ≥ 1` and every
weight `η ≤ 1/16` of the paths: the path of `L_far` and the path of `F` have norms at most
`K R^{-1/4} = K ρ⁻²`, and the convection has norm at most `K`. -/
theorem bounds_cutoff {η : ℝ} (hη : η ≤ 1 / 16) {R : ℝ} (hR : 1 ≤ R) :
    Contraction.Bounds (cutoffWeight R) (coefficientBound D)
      (cutoffCoefficientPath D R η) (-convection) (cutoffForcingPath D R η) where
  one_le := one_le_cutoffWeight hR
  norm_L_le := by
    rw [inv_cutoffWeight_sq (one_pos.trans_le hR)]
    exact (norm_cutoffCoefficientPath_le D hη (one_pos.trans_le hR)).trans
      (mul_le_mul_of_nonneg_right (cutoffCoefficientConstant_le D)
        (Real.rpow_nonneg (one_pos.trans_le hR).le _))
  norm_B_le := (norm_neg convection).trans_le (norm_convection_le_coefficientBound D)
  norm_f_le := by
    rw [inv_cutoffWeight_sq (one_pos.trans_le hR)]
    exact (norm_cutoffForcingPath_le D hη hR).trans
      (mul_le_mul_of_nonneg_right (cutoffForcingConstant_le D)
        (Real.rpow_nonneg (one_pos.trans_le hR).le _))

variable {D} (d : D.Dichotomy)

/-- The constant `C` of (2.33) to (2.35): the bound of the Green operator of the dichotomy times
the constant of (2.28). -/
def contractionConstant : ℝ :=
  d.greenConstant * coefficientBound D

/-- The constant `C` is nonnegative. -/
theorem contractionConstant_nonneg : 0 ≤ contractionConstant d :=
  mul_nonneg d.greenConstant_nonneg
    ((ContinuousLinearMap.opNorm_nonneg _).trans (norm_convection_le_coefficientBound D))

/-- The map `T` of (2.30) for a dichotomy has one component: a free path `b` plus the mixed
Green operator applied to the forcing. Here for any coefficient path `L` and any forcing path
`f`. -/
theorem fixedPointMap_eq (L : Iic (0 : ℝ) →ᵇ (VectorH 3 3 →L[ℝ] VectorH 3 2))
    (f : Iic (0 : ℝ) →ᵇ VectorH 3 2) (b u : Iic (0 : ℝ) →ᵇ VectorH 3 3) :
    Contraction.fixedPointMap (fun _ : Unit ↦ d.green) L (-convection) f (fun _ ↦ b) u =
      b + d.green (fullPathForcing L (-convection) f u) := by
  simp [Contraction.fixedPointMap, Contraction.component]

/-- **The fixed point of `T` in the unit ball of `X`, for any dichotomy, any cutoff with (2.28)
and any free path.** Let the coefficient path `L` and the forcing path `f` satisfy (2.28) in the
weights of `X` with the weight `ρ` and the constant `K`, let `Γ K ρ⁻¹ ≤ 1/6` with the bound `Γ`
of the Green operator, and let `ρ ‖b‖ ≤ 1/4`. Then exactly one path `u` with `ρ ‖u‖ ≤ 1` solves
`u = b + G(f + L u - B(u, u))`. -/
theorem existsUnique_fixedPoint_of_bounds {ρ K : ℝ}
    {L : Iic (0 : ℝ) →ᵇ (VectorH 3 3 →L[ℝ] VectorH 3 2)} {f : Iic (0 : ℝ) →ᵇ VectorH 3 2}
    (hB : Contraction.Bounds ρ K L (-convection) f)
    (hlarge : d.greenConstant * K * ρ⁻¹ ≤ 1 / 6)
    {b : Iic (0 : ℝ) →ᵇ VectorH 3 3} (hb : ρ * ‖b‖ ≤ 1 / 4) :
    ∃! u : Iic (0 : ℝ) →ᵇ VectorH 3 3, Contraction.xNorm ρ u ≤ 1 ∧
      u = b + d.green (fullPathForcing L (-convection) f u) := by
  have h := Contraction.existsUnique_fixedPoint (ι := Unit) hB
    (G := fun _ ↦ d.green) (b := fun _ ↦ b)
    (fun _ ↦ d.norm_green_le)
    (by
      rw [Fintype.sum_unique]
      exact hb)
    (by
      rw [Fintype.card_unit, Nat.cast_one, one_mul]
      exact hlarge)
  simpa only [fixedPointMap_eq] using h

/-- **The fixed point of `T` in the unit ball of `X`, for any free path** `b` with
`‖b‖_X = R^{1/8} ‖b‖ ≤ 1/4`, for any dichotomy and the cutoff of PDEAtlas. Let `R ≥ 1` be so
large that `C R^{-1/8} ≤ 1/6`. Then exactly one path `u` with `‖U‖_X ≤ 1` solves
`u = b + G(f_R + L_R u - B(u, u))`. -/
theorem existsUnique_fixedPoint_of_path {R : ℝ} (hR : 1 ≤ R)
    (hRlarge : contractionConstant d * (cutoffWeight R)⁻¹ ≤ 1 / 6)
    {b : Iic (0 : ℝ) →ᵇ VectorH 3 3} (hb : cutoffWeight R * ‖b‖ ≤ 1 / 4) :
    ∃! u : Iic (0 : ℝ) →ᵇ VectorH 3 3, Contraction.xNorm (cutoffWeight R) u ≤ 1 ∧
      u = b + d.green (cutoffPathForcing D R d.η u) :=
  existsUnique_fixedPoint_of_bounds d (bounds_cutoff D d.η_le hR) hRlarge hb

/-- **The fixed point of `T` in the unit ball of `X`** (p. 19), for a datum on the line of the
eigenvector of the dichotomy and the cutoff of PDEAtlas. Let `R ≥ 1` be so large that
`C R^{-1/8} ≤ 1/6`, and let the amplitude `c` of the unstable datum `c e` satisfy
`R^{1/8} |c| ‖e‖ ≤ 1/4`. Then exactly one path `u` with `‖U‖_X = R^{1/8} ‖u‖ ≤ 1` solves
`u = b c + G(f_R + L_R u - B(u, u))`, the weighted form of `U = T(U)`. -/
theorem existsUnique_fixedPoint {R c : ℝ} (hR : 1 ≤ R)
    (hRlarge : contractionConstant d * (cutoffWeight R)⁻¹ ≤ 1 / 6)
    (hc : cutoffWeight R * (|c| * ‖d.e‖) ≤ 1 / 4) :
    ∃! u : Iic (0 : ℝ) →ᵇ VectorH 3 3, Contraction.xNorm (cutoffWeight R) u ≤ 1 ∧
      u = d.b c + d.green (cutoffPathForcing D R d.η u) := by
  have hρ : 0 ≤ cutoffWeight R := zero_le_one.trans (one_le_cutoffWeight hR)
  exact existsUnique_fixedPoint_of_path d hR hRlarge
    ((mul_le_mul_of_nonneg_left (d.norm_b_le c) hρ).trans hc)

/-- **"Choose `R` so large"** (p. 19), for any constant `C ≥ 0`: there is `R₀ ≥ 1` such that
`C R^{-1/8} ≤ 1/6` for every `R ≥ R₀`. -/
theorem exists_radius_of_nonneg {C : ℝ} (hC : 0 ≤ C) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R, R₀ ≤ R → C * (cutoffWeight R)⁻¹ ≤ 1 / 6 := by
  refine ⟨max 1 ((6 * C) ^ 8), le_max_left _ _, fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have h6 : 6 * C ≤ cutoffWeight R := by
    have h8 : (6 * C) ^ 8 ≤ R := (le_max_right _ _).trans hR
    calc 6 * C
        = ((6 * C) ^ 8) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ R ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h8 (by norm_num)
  rw [← div_eq_mul_inv, div_le_iff₀ (zero_lt_one.trans_le (one_le_cutoffWeight hR1))]
  linarith

/-- **"Choose `R` so large"** (p. 19), for a dichotomy and the cutoff of PDEAtlas: there is
`R₀ ≥ 1` such that `C R^{-1/8} ≤ 1/6` for every `R ≥ R₀`. -/
theorem exists_radius :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R, R₀ ≤ R → contractionConstant d * (cutoffWeight R)⁻¹ ≤ 1 / 6 :=
  exists_radius_of_nonneg (contractionConstant_nonneg d)

/-- **"Varying `U_j⁰` yields infinitely many distinct solutions, distinguished by their
projections at `τ = 0`"** (p. 19), on the line of the eigenvector: fixed points of `T` with the
same terminal value have the same amplitude. For any coefficient path `L` and forcing path
`f`. -/
theorem amplitude_injective {L : Iic (0 : ℝ) →ᵇ (VectorH 3 3 →L[ℝ] VectorH 3 2)}
    {f : Iic (0 : ℝ) →ᵇ VectorH 3 2} {c c' : ℝ} {u u' : Iic (0 : ℝ) →ᵇ VectorH 3 3}
    (hu : u = d.b c + d.green (fullPathForcing L (-convection) f u))
    (hu' : u' = d.b c' + d.green (fullPathForcing L (-convection) f u'))
    (h : u ⟨0, self_mem_Iic⟩ = u' ⟨0, self_mem_Iic⟩) : c = c' := by
  have h' := congrArg d.P h
  rw [d.projection_terminal_of_fixedPoint hu, d.projection_terminal_of_fixedPoint hu',
    d.b_zero, d.b_zero, map_smul, map_smul, d.P_e] at h'
  exact smul_left_injective ℝ d.e_ne_zero h'

variable (D)

/-- **The fixed point of the paper is the ancient correction of PDEAtlas**, for the dichotomy
that PDEAtlas chooses. Let `R` be above the threshold of PDEAtlas and so large that `R^{-1/8}`
is at most the radius of PDEAtlas's ball. A path in the unit ball of `X` that solves `U = T(U)`
with the datum `s c₀ e`, `s ∈ [0, 1]`, is `ancientCorrection D R s`: it lies in PDEAtlas's ball
and solves the same equation, which has one solution there. -/
theorem eq_ancientCorrection {R s : ℝ} (hR : D.ancientThreshold ≤ R) (hs : s ∈ Icc (0 : ℝ) 1)
    (hrad : (cutoffWeight R)⁻¹ ≤ D.ancientRadius) {u : Iic (0 : ℝ) →ᵇ VectorH 3 3}
    (hu : Contraction.xNorm (cutoffWeight R) u ≤ 1)
    (hfix : u = D.dichotomy.b (s * D.ancientAmplitude) +
      D.dichotomy.green (cutoffPathForcing D R D.dichotomy.η u)) :
    u = ancientCorrection D R s := by
  have hρ : 0 < cutoffWeight R :=
    zero_lt_one.trans_le (one_le_cutoffWeight (D.one_le_ancientThreshold.trans hR))
  refine Nonuniqueness.eq_ancientCorrection hR hs (le_trans ?_ hrad) hfix
  rwa [Contraction.xNorm, ← le_div_iff₀' hρ, one_div] at hu

/-- **The ancient correction of PDEAtlas lies in the unit ball of `X`**, for small amplitudes:
`‖U_cor‖_X ≤ 1`, that is `‖U_cor(τ)‖_{H³} ≤ R^{-1/8} e^{ητ}`. Here `R` is above the threshold of
PDEAtlas, `C R^{-1/8} ≤ 1/6`, `R^{-1/8}` is at most the radius of PDEAtlas's ball, and the
amplitude `s c₀` with `s ∈ [0, 1]` satisfies `R^{1/8} s c₀ ‖e‖ ≤ 1/4`. The fixed point of the
paper exists and is this correction. -/
theorem xNorm_ancientCorrection_le {R s : ℝ} (hR : D.ancientThreshold ≤ R)
    (hs : s ∈ Icc (0 : ℝ) 1) (hrad : (cutoffWeight R)⁻¹ ≤ D.ancientRadius)
    (hRlarge : contractionConstant D.dichotomy * (cutoffWeight R)⁻¹ ≤ 1 / 6)
    (hc : cutoffWeight R * (s * D.ancientAmplitude * ‖D.dichotomy.e‖) ≤ 1 / 4) :
    Contraction.xNorm (cutoffWeight R) (ancientCorrection D R s) ≤ 1 := by
  have hc' : cutoffWeight R * (|s * D.ancientAmplitude| * ‖D.dichotomy.e‖) ≤ 1 / 4 := by
    rwa [abs_of_nonneg (mul_nonneg hs.1 D.ancientAmplitude_pos.le)]
  obtain ⟨u, ⟨hu, hfix⟩, -⟩ :=
    existsUnique_fixedPoint D.dichotomy (D.one_le_ancientThreshold.trans hR) hRlarge hc'
  rwa [← eq_ancientCorrection D hR hs hrad hu hfix]

end NavierStokes.Nonuniqueness.Exact
