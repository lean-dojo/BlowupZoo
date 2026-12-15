/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Energy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
public import BoussinesqBlowup.Boundary.Analysis.WeightPowerBounds

/-!
# The `X₁` norm of a source from pointwise bounds (Part I, Proposition 6.9)

## Motivation

The norm `X₁` of the energy has two weighted sup norms and a weighted Hölder seminorm, with
weights that are singular at the origin. Which pointwise bounds of a function and of its
gradient are enough to bound the three parts? (step 2 of the Euler outline, the elliptic
estimates; question `bb-euler`)

## The idea

Chen and Hou, Part I, (6.33), measure the elliptic sources of the 3D Euler problem in the norm

`‖Ω‖_{X₁} = max(‖Ω φ₁‖_∞, ‖Ω φ_{g,1}‖_∞, [Ω ψ₁]_{C^{1/2}_{g₁}})`

on the quadrant, with the weights `φ₁ = |x₁|^{-1/2} (|x|^{-2.4} + 0.6 |x|^{-1/2}) + 0.3 |x|^{-1/6}`,
`φ_{g,1} = φ₁ + |x|^{1/16}`, `ψ₁ = |x|⁻² + 0.5 |x|^{-1/2} + 0.2 |x|^{-1/6}` and the gap weight
`g₁` (`decayWeight 0`, `growWeight 0`, `holderWeight 0`, `holderGap 0`; Part I (C.1a)).
Proposition 6.9, (6.34), bounds the corrected source `Z` in this norm from pointwise estimates of
`Z` and its gradient. `weightedNorms_le_of_pointwise` is that step for an abstract `Z`: with
`P = K D`,

* near the origin, `|Z(x)| ≤ P x₁ |x|²` and `|∇Z(x)| ≤ P |x|²` for `|x| ≤ 1`;
* away from it, `|Z(x)| |x|^{1/16} ≤ P` for `|x| ≥ 1`;
* everywhere on the quadrant, `|Z(x)| ≤ K E x₁` and `|∇Z(x)| ≤ K E` with `E ≤ D`;

give `‖Z φ₁‖_∞, ‖Z φ_{g,1}‖_∞, [Z ψ₁]_{C^{1/2}_{g₁}} ≤ 27 K D`. The local bounds near the origin
are needed: the printed proof's `|Z(x)| ≤ |x₁| sup |∂ₓ Z|` alone leaves the factor
`|x₁|^{1/2} |x|^{-2.4}` of `φ₁` unbounded at the origin, while `|Z| ≤ P x₁ |x|²` turns it into
`P x₁^{1/2} |x|^{-0.4} ≤ P |x|^{1/10}`. The Hölder seminorm follows from the embedding
`weightedSeminorm_holderGap_zero_le`: on the convex quadrant, `|H| ≤ a` and `|∇H| ≤ b` give
`[H]_{C^{1/2}_{g₁}} ≤ 3 (2a + b)`, since `g₁(h) |h|^{1/2} ≤ 3`. It is applied to `H = Z ψ₁`,
whose value and gradient are bounded with `r² ψ₁ ≤ 2` and `x₁ r² |∇ψ₁| ≤ 3` for `r = |x| ≤ 1`,
and `ψ₁ ≤ 2`, `|∇ψ₁| ≤ 3` for `r ≥ 1`. In the displays above `x₁` is the horizontal coordinate
of the paper, `x 0` in the Lean statements.

## Main results

* `weightedNorms_le_of_pointwise`: the three parts of `‖Z‖_{X₁}` are at most `27 K D` under the
  pointwise bounds above, for **all** functions `Z` differentiable on the open quadrant and all
  constants `K ≥ 0`, `0 ≤ E ≤ D`.
* `weightedSeminorm_holderGap_zero_le`: the embedding `[H]_{C^{1/2}_{g₁}} ≤ 3 (2a + b)` on the
  quadrant (all `H` differentiable there with `|H| ≤ a`, `|∇H| ≤ b`).
* `holderGap_zero_mul_sqrt_le`: `g₁(h) |h|^{1/2} ≤ 3`; `holderGapCoeff_zero_pos`: the parameters
  of `g₁` are positive.
* `decayWeight_zero_eq`: the closed form of `φ₁`. `holderWeight_zero_fderiv`: `ψ₁` is
  differentiable away from the origin with
  `‖∇ψ₁(x)‖ ≤ 2 |x|⁻³ + 0.25 |x|^{-3/2} + (1/30) |x|^{-7/6}`.
* `decayWeight_zero_nonneg`, `growWeight_zero_nonneg`, `holderWeight_zero_nonneg`: the three
  weights are nonnegative.
* `weightedNorm_le_ofReal`: a pointwise bound `|f| ρ ≤ B` on the quadrant bounds the weighted
  sup norm (all `f` and all weights `ρ ≥ 0`).

## Relations

The weights and the norms are those of the Boussinesq energy: `decayWeight`, `growWeight`,
`holderWeight`, `holderGap` in `BoussinesqBlowup/Boundary/Interfaces/Weights.lean` and
`weightedNorm`, `weightedHolder` in `BoussinesqBlowup/Boundary/Interfaces/Energy.lean`. The
closed forms `growWeight_zero_eq` and
`holderWeight_zero_eq` are in `BoussinesqBlowup/Boundary/Analysis/WeightPowerBounds.lean`, and
the bound of the anisotropic gap weight is in
`BoussinesqBlowup/Boundary/Analysis/AnisotropicWeight.lean`.

`Localized/Correction.lean` applies `weightedNorms_le_of_pointwise` to the corrected source,
which gives Proposition 6.9. `Velocity/SourceBounds.lean` and `Velocity/MainTermsNorm.lean` use
the closed forms, the nonnegativity of the weights and `holderWeight_zero_fderiv`.

## What stays open

Nothing in this module. The pointwise bounds are hypotheses here; for the corrected source they
are `exists_correctedSource_pointwise` in `Localized/CorrectionBounds.lean`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.33)-(6.34) and (C.1)-(C.4).
-/

@[expose] public section

noncomputable section

open Boussinesq.BoundaryBlowup Set Filter
open scoped ENNReal Topology

open Real (rpow_le_one_of_one_le_of_nonpos)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-! ### The weights in closed form -/

/-- `φ₁ = |x₁|^{-1/2} (|x|^{-12/5} + 0.6 |x|^{-1/2}) + 0.3 |x|^{-1/6}`. -/
theorem decayWeight_zero_eq (x : ℝ^2) :
    decayWeight 0 x = |x 0| ^ (-(1 / 2) : ℝ) *
        (‖x‖ ^ (-(12 / 5) : ℝ) + 6 / 10 * ‖x‖ ^ (-(1 / 2) : ℝ)) +
      3 / 10 * ‖x‖ ^ (-(1 / 6) : ℝ) := by
  simp [decayWeight, Fin.sum_univ_three, Fin.sum_univ_two, decayCoeff, decayExponent]
  norm_num

/-- The parameters of `g₁` are positive. -/
theorem holderGapCoeff_zero_pos (j : Fin 3) : 0 < (holderGapCoeff 0 j : ℝ) := by
  fin_cases j <;> norm_num [holderGapCoeff]

/-- The gap weight satisfies `g₁(h) |h|^{1/2} ≤ 3`. -/
theorem holderGap_zero_mul_sqrt_le (h : ℝ^2) : holderGap 0 h * √‖h‖ ≤ 3 := by
  have hq := holderGapCoeff_zero_pos
  have h1 := anisotropicWeight_mul_sqrt_le_one hq h
  have h2 := anisotropicWeight_mul_sqrt_le hq h
  rw [anisotropicWeight_single_one] at h2
  have hg01 : (1 + (holderGapCoeff 0 2 : ℝ) * √(holderGapCoeff 0 1 : ℝ)) /
      (√(holderGapCoeff 0 0 : ℝ) + holderGapCoeff 0 2) ≤ 2 := by
    have e1 : √((holderGapCoeff 0 1 : ℚ) : ℝ) = 1 / 10 := by
      rw [show ((holderGapCoeff 0 1 : ℚ) : ℝ) = (1 / 10) ^ 2 by norm_num [holderGapCoeff]]
      exact Real.sqrt_sq (by norm_num)
    have e0 : (3 / 10 : ℝ) ≤ √((holderGapCoeff 0 0 : ℚ) : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num [holderGapCoeff])]
      norm_num [holderGapCoeff]
    have e2 : ((holderGapCoeff 0 2 : ℚ) : ℝ) = 1 / 4 := by norm_num [holderGapCoeff]
    rw [e1, e2, div_le_iff₀ (by linarith)]
    linarith
  have hsq : √‖h‖ ≤ √|h 0| + √|h 1| := by
    have hn : ‖h‖ ≤ |h 0| + |h 1| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      rw [Real.sqrt_le_left (by positivity)]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [abs_nonneg (h 0), abs_nonneg (h 1), sq_abs (h 0), sq_abs (h 1)]
    calc √‖h‖ ≤ √(|h 0| + |h 1|) := Real.sqrt_le_sqrt hn
      _ ≤ √|h 0| + √|h 1| := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [Real.sq_sqrt (abs_nonneg (h 0)), Real.sq_sqrt (abs_nonneg (h 1)),
          Real.sqrt_nonneg |h 0|, Real.sqrt_nonneg |h 1|]
  have hg0 : 0 ≤ holderGap 0 h := anisotropicWeight_nonneg hq h
  change anisotropicWeight _ h * √‖h‖ ≤ 3
  calc anisotropicWeight _ h * √‖h‖ ≤ anisotropicWeight _ h * (√|h 0| + √|h 1|) :=
        mul_le_mul_of_nonneg_left hsq hg0
    _ = anisotropicWeight _ h * √|h 0| + anisotropicWeight _ h * √|h 1| := by ring
    _ ≤ 1 + 2 := add_le_add h1 (h2.trans hg01)
    _ = 3 := by norm_num

/-! ### The Hölder embedding on the quadrant -/

/-- The point `(1, 1)` of the quadrant. -/
private theorem one_one_mem_quadrant : (!₂[1, 1] : ℝ^2) ∈ quadrant := by
  simp [quadrant]

/-- **The `C^{1/2}_{g₁}` embedding.** If `H` is differentiable on the open quadrant with `|H| ≤ a`
and `‖∇H‖ ≤ b` there, then `[H]_{C^{1/2}_{g₁}} ≤ 3 (2a + b)` on the quadrant. -/
theorem weightedSeminorm_holderGap_zero_le {H : ℝ^2 → ℝ} {a b : ℝ}
    (hH : ∀ x ∈ quadrant, DifferentiableAt ℝ H x) (ha : ∀ x ∈ quadrant, |H x| ≤ a)
    (hb : ∀ x ∈ quadrant, ‖fderiv ℝ H x‖ ≤ b) :
    HolderSpace.weightedSeminorm (holderGap 0) quadrant H ≤ ENNReal.ofReal (3 * (2 * a + b)) := by
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha _ one_one_mem_quadrant)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb _ one_one_mem_quadrant)
  refine HolderSpace.weightedSeminorm_le_iff.2 fun x hx z hz ↦ ?_
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq := holderGapCoeff_zero_pos
  have hg0 : 0 ≤ holderGap 0 (x - z) := anisotropicWeight_nonneg hq _
  by_cases hxz : x = z
  · subst hxz; simp only [sub_self, abs_zero, zero_mul]; positivity
  have hd : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have hsq : 0 < √‖x - z‖ := Real.sqrt_pos.mpr hd
  have hg : holderGap 0 (x - z) ≤ 3 / √‖x - z‖ := by
    rw [le_div_iff₀ hsq]; exact holderGap_zero_mul_sqrt_le _
  have hmv : |H x - H z| ≤ b * ‖x - z‖ := by
    have := convex_quadrant.norm_image_sub_le_of_norm_fderiv_le hH hb hz hx
    rwa [Real.norm_eq_abs] at this
  have h2a : |H x - H z| ≤ 2 * a := by
    calc |H x - H z| ≤ |H x| + |H z| := abs_sub _ _
      _ ≤ a + a := add_le_add (ha x hx) (ha z hz)
      _ = 2 * a := by ring
  calc |H x - H z| * holderGap 0 (x - z) ≤ |H x - H z| * (3 / √‖x - z‖) :=
        mul_le_mul_of_nonneg_left hg (abs_nonneg _)
    _ ≤ 3 * (2 * a + b) := by
      rcases le_total ‖x - z‖ 1 with h1 | h1
      · have hs1 : √‖x - z‖ ≤ 1 := Real.sqrt_le_one.mpr h1
        have hsd : ‖x - z‖ / √‖x - z‖ = √‖x - z‖ := by
          rw [div_eq_iff hsq.ne']; exact (Real.mul_self_sqrt hd.le).symm
        calc |H x - H z| * (3 / √‖x - z‖) ≤ b * ‖x - z‖ * (3 / √‖x - z‖) :=
              mul_le_mul_of_nonneg_right hmv (by positivity)
          _ = 3 * b * (‖x - z‖ / √‖x - z‖) := by ring
          _ = 3 * b * √‖x - z‖ := by rw [hsd]
          _ ≤ 3 * b * 1 := mul_le_mul_of_nonneg_left hs1 (by positivity)
          _ ≤ 3 * (2 * a + b) := by nlinarith
      · have hs1 : 1 ≤ √‖x - z‖ := Real.one_le_sqrt.mpr h1
        have h3 : 3 / √‖x - z‖ ≤ 3 := div_le_self (by norm_num) hs1
        calc |H x - H z| * (3 / √‖x - z‖) ≤ 2 * a * 3 :=
              mul_le_mul h2a h3 (by positivity) (by positivity)
          _ ≤ 3 * (2 * a + b) := by nlinarith

/-! ### The derivative of `ψ₁` -/

/-- The derivative of `|y|^p` away from the origin. -/
private theorem hasFDerivAt_norm_rpow (p : ℝ) {x : ℝ^2} (hx : x ≠ 0) :
    HasFDerivAt (fun y : ℝ^2 ↦ ‖y‖ ^ p)
      ((p / 2 * (‖x‖ ^ 2) ^ (p / 2 - 1)) • (2 • innerSL ℝ x)) x := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (p := p / 2) (Or.inl hx2)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  change ‖y‖ ^ p = (‖y‖ ^ 2) ^ (p / 2)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y)]
  congr 1; push_cast; ring

/-- `‖∇(|y|^p)(x)‖ ≤ |p| |x|^{p-1}` away from the origin. -/
private theorem norm_fderiv_norm_rpow_le (p : ℝ) {x : ℝ^2} (hx : x ≠ 0) :
    ‖fderiv ℝ (fun y : ℝ^2 ↦ ‖y‖ ^ p) x‖ ≤ |p| * ‖x‖ ^ (p - 1) := by
  rw [(hasFDerivAt_norm_rpow p hx).fderiv]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have he : (‖x‖ ^ 2) ^ (p / 2 - 1) = ‖x‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1; push_cast; ring
  have h2 : ‖(2 • innerSL ℝ x : ℝ^2 →L[ℝ] ℝ)‖ ≤ 2 * ‖x‖ := by
    rw [two_nsmul]
    calc ‖innerSL ℝ x + innerSL ℝ x‖ ≤ ‖innerSL ℝ x‖ + ‖innerSL ℝ x‖ := norm_add_le _ _
      _ = 2 * ‖x‖ := by rw [innerSL_apply_norm]; ring
  rw [norm_smul, he, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _), abs_div,
    abs_two]
  have : ‖x‖ ^ (p - 2) * ‖x‖ = ‖x‖ ^ (p - 1) := by
    rw [← Real.rpow_add_one hr.ne']; congr 1; ring
  calc |p| / 2 * ‖x‖ ^ (p - 2) * ‖(2 • innerSL ℝ x : ℝ^2 →L[ℝ] ℝ)‖ ≤
        |p| / 2 * ‖x‖ ^ (p - 2) * (2 * ‖x‖) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = |p| * (‖x‖ ^ (p - 2) * ‖x‖) := by ring
    _ = |p| * ‖x‖ ^ (p - 1) := by rw [this]

/-- `ψ₁` is differentiable away from the origin, with
`‖∇ψ₁(x)‖ ≤ 2 |x|⁻³ + 0.25 |x|^{-3/2} + (1/30) |x|^{-7/6}`. -/
theorem holderWeight_zero_fderiv {x : ℝ^2} (hx : x ≠ 0) :
    DifferentiableAt ℝ (holderWeight 0) x ∧
      ‖fderiv ℝ (holderWeight 0) x‖ ≤ 2 * ‖x‖ ^ (-3 : ℝ) + 1 / 4 * ‖x‖ ^ (-(3 / 2) : ℝ) +
        1 / 30 * ‖x‖ ^ (-(7 / 6) : ℝ) := by
  have hfun : holderWeight 0 = fun y : ℝ^2 ↦ ‖y‖ ^ (-2 : ℝ) + 1 / 2 * ‖y‖ ^ (-(1 / 2) : ℝ) +
      1 / 5 * ‖y‖ ^ (-(1 / 6) : ℝ) := funext holderWeight_zero_eq
  have d1 := (hasFDerivAt_norm_rpow (-2) hx).differentiableAt.hasFDerivAt
  have d2 := (hasFDerivAt_norm_rpow (-(1 / 2)) hx).differentiableAt.hasFDerivAt
  have d3 := (hasFDerivAt_norm_rpow (-(1 / 6)) hx).differentiableAt.hasFDerivAt
  have hsum : HasFDerivAt (fun y : ℝ^2 ↦ ‖y‖ ^ (-2 : ℝ) + 1 / 2 * ‖y‖ ^ (-(1 / 2) : ℝ) +
      1 / 5 * ‖y‖ ^ (-(1 / 6) : ℝ))
      (fderiv ℝ (fun y : ℝ^2 ↦ ‖y‖ ^ (-2 : ℝ)) x +
        (1 / 2 : ℝ) • fderiv ℝ (fun y : ℝ^2 ↦ ‖y‖ ^ (-(1 / 2) : ℝ)) x +
        (1 / 5 : ℝ) • fderiv ℝ (fun y : ℝ^2 ↦ ‖y‖ ^ (-(1 / 6) : ℝ)) x) x :=
    (d1.add (d2.const_mul (1 / 2))).add (d3.const_mul (1 / 5))
  rw [hfun]
  refine ⟨hsum.differentiableAt, ?_⟩
  rw [hsum.fderiv]
  have n1 := norm_fderiv_norm_rpow_le (-2) hx
  have n2 := norm_fderiv_norm_rpow_le (-(1 / 2)) hx
  have n3 := norm_fderiv_norm_rpow_le (-(1 / 6)) hx
  calc _ ≤ ‖fderiv ℝ (fun y : ℝ^2 ↦ ‖y‖ ^ (-2 : ℝ)) x‖ +
        ‖(1 / 2 : ℝ) • fderiv ℝ (fun y : ℝ^2 ↦ ‖y‖ ^ (-(1 / 2) : ℝ)) x‖ +
        ‖(1 / 5 : ℝ) • fderiv ℝ (fun y : ℝ^2 ↦ ‖y‖ ^ (-(1 / 6) : ℝ)) x‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _) |>.trans_eq (by ring)
    _ ≤ |(-2 : ℝ)| * ‖x‖ ^ ((-2 : ℝ) - 1) +
        1 / 2 * (|(-(1 / 2) : ℝ)| * ‖x‖ ^ ((-(1 / 2) : ℝ) - 1)) +
        1 / 5 * (|(-(1 / 6) : ℝ)| * ‖x‖ ^ ((-(1 / 6) : ℝ) - 1)) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
      gcongr
    _ = 2 * ‖x‖ ^ (-3 : ℝ) + 1 / 4 * ‖x‖ ^ (-(3 / 2) : ℝ) + 1 / 30 * ‖x‖ ^ (-(7 / 6) : ℝ) := by
      norm_num
      ring

/-! ### Pointwise bounds for the weights -/

section Pointwise

variable {s r z P : ℝ}

/-- `s · s^{-1/2} = s^{1/2}` for `s > 0`. -/
theorem mul_rpow_neg_half (hs : 0 < s) : s * s ^ (-(1 / 2) : ℝ) = s ^ (1 / 2 : ℝ) := by
  rw [mul_comm, ← Real.rpow_add_one hs.ne']; norm_num

private theorem sq_eq_rpow (r : ℝ) : r ^ 2 = r ^ (2 : ℝ) := by
  rw [← Real.rpow_natCast]; norm_num

private theorem rpow_le_one_of_le_one (hr : 0 < r) (hr1 : r ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    r ^ a ≤ 1 :=
  Real.rpow_le_one hr.le hr1 ha

/-- Near the origin, `|z| ≤ P s r²` with `0 < s ≤ r ≤ 1` gives `|z| φ₁ ≤ 2P`. -/
private theorem near_decay (hs : 0 < s) (hsr : s ≤ r) (hr1 : r ≤ 1) (hP : 0 ≤ P)
    (hz : |z| ≤ P * s * r ^ 2) :
    |z| * (s ^ (-(1 / 2) : ℝ) * (r ^ (-(12 / 5) : ℝ) + 6 / 10 * r ^ (-(1 / 2) : ℝ)) +
      3 / 10 * r ^ (-(1 / 6) : ℝ)) ≤ 2 * P := by
  have hr : 0 < r := hs.trans_le hsr
  have hs12 : s * s ^ (-(1 / 2) : ℝ) ≤ r ^ (1 / 2 : ℝ) := by
    rw [mul_rpow_neg_half hs]; exact Real.rpow_le_rpow hs.le hsr (by norm_num)
  have t1 : s * s ^ (-(1 / 2) : ℝ) * r ^ (2 : ℝ) * r ^ (-(12 / 5) : ℝ) ≤ 1 := by
    calc s * s ^ (-(1 / 2) : ℝ) * r ^ (2 : ℝ) * r ^ (-(12 / 5) : ℝ) ≤
          r ^ (1 / 2 : ℝ) * r ^ (2 : ℝ) * r ^ (-(12 / 5) : ℝ) := by gcongr
      _ ≤ 1 := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr]
        exact rpow_le_one_of_le_one hr hr1 (by norm_num)
  have t2 : s * s ^ (-(1 / 2) : ℝ) * r ^ (2 : ℝ) * r ^ (-(1 / 2) : ℝ) ≤ 1 := by
    calc s * s ^ (-(1 / 2) : ℝ) * r ^ (2 : ℝ) * r ^ (-(1 / 2) : ℝ) ≤
          r ^ (1 / 2 : ℝ) * r ^ (2 : ℝ) * r ^ (-(1 / 2) : ℝ) := by gcongr
      _ ≤ 1 := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr]
        exact rpow_le_one_of_le_one hr hr1 (by norm_num)
  have t3 : s * r ^ (2 : ℝ) * r ^ (-(1 / 6) : ℝ) ≤ 1 := by
    calc s * r ^ (2 : ℝ) * r ^ (-(1 / 6) : ℝ) ≤ r * r ^ (2 : ℝ) * r ^ (-(1 / 6) : ℝ) := by
          gcongr
      _ = r ^ ((1 : ℝ) + 2 + -(1 / 6)) := by
          rw [Real.rpow_add hr, Real.rpow_add hr, Real.rpow_one]
      _ ≤ 1 := rpow_le_one_of_le_one hr hr1 (by norm_num)
  have hw : 0 ≤ s ^ (-(1 / 2) : ℝ) * (r ^ (-(12 / 5) : ℝ) + 6 / 10 * r ^ (-(1 / 2) : ℝ)) +
      3 / 10 * r ^ (-(1 / 6) : ℝ) := by positivity
  calc _ ≤ P * s * r ^ 2 * (s ^ (-(1 / 2) : ℝ) * (r ^ (-(12 / 5) : ℝ) +
        6 / 10 * r ^ (-(1 / 2) : ℝ)) + 3 / 10 * r ^ (-(1 / 6) : ℝ)) :=
        mul_le_mul_of_nonneg_right hz hw
    _ = P * (s * s ^ (-(1 / 2) : ℝ) * r ^ (2 : ℝ) * r ^ (-(12 / 5) : ℝ) +
        6 / 10 * (s * s ^ (-(1 / 2) : ℝ) * r ^ (2 : ℝ) * r ^ (-(1 / 2) : ℝ)) +
        3 / 10 * (s * r ^ (2 : ℝ) * r ^ (-(1 / 6) : ℝ))) := by rw [sq_eq_rpow]; ring
    _ ≤ P * (1 + 6 / 10 * 1 + 3 / 10 * 1) := by gcongr
    _ ≤ 2 * P := by nlinarith

/-- From `|z| ≤ P` and `|z| ≤ Q s` with `Q ≤ P`: `|z| s^{-1/2} ≤ P`. -/
private theorem abs_mul_rpow_neg_half_le {Q : ℝ} (hs : 0 < s) (hQ : 0 ≤ Q) (hQP : Q ≤ P)
    (hz : |z| ≤ P) (hzs : |z| ≤ Q * s) : |z| * s ^ (-(1 / 2) : ℝ) ≤ P := by
  rcases le_total s 1 with h1 | h1
  · calc |z| * s ^ (-(1 / 2) : ℝ) ≤ Q * s * s ^ (-(1 / 2) : ℝ) :=
          mul_le_mul_of_nonneg_right hzs (by positivity)
      _ = Q * s ^ (1 / 2 : ℝ) := by rw [mul_assoc, mul_rpow_neg_half hs]
      _ ≤ Q * 1 := mul_le_mul_of_nonneg_left (rpow_le_one_of_le_one hs h1 (by norm_num)) hQ
      _ ≤ P := by linarith
  · calc |z| * s ^ (-(1 / 2) : ℝ) ≤ |z| * 1 :=
          mul_le_mul_of_nonneg_left (rpow_le_one_of_one_le_of_nonpos h1 (by norm_num))
            (abs_nonneg z)
      _ ≤ P := by linarith

/-- Away from the origin, `|z| ≤ P` and `|z| s^{-1/2} ≤ P` give `|z| φ₁ ≤ 2P`. -/
private theorem far_decay (hs : 0 < s) (hr1 : 1 ≤ r) (hP : 0 ≤ P) (hz : |z| ≤ P)
    (hzs : |z| * s ^ (-(1 / 2) : ℝ) ≤ P) :
    |z| * (s ^ (-(1 / 2) : ℝ) * (r ^ (-(12 / 5) : ℝ) + 6 / 10 * r ^ (-(1 / 2) : ℝ)) +
      3 / 10 * r ^ (-(1 / 6) : ℝ)) ≤ 2 * P := by
  have a1 := rpow_le_one_of_one_le_of_nonpos hr1 (show -(12 / 5 : ℝ) ≤ 0 by norm_num)
  have a2 := rpow_le_one_of_one_le_of_nonpos hr1 (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
  have a3 := rpow_le_one_of_one_le_of_nonpos hr1 (show -(1 / 6 : ℝ) ≤ 0 by norm_num)
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have b1 : 0 ≤ r ^ (-(12 / 5) : ℝ) := by positivity
  have b2 : 0 ≤ r ^ (-(1 / 2) : ℝ) := by positivity
  have b3 : 0 ≤ r ^ (-(1 / 6) : ℝ) := by positivity
  have hzs0 : 0 ≤ |z| * s ^ (-(1 / 2) : ℝ) := by positivity
  calc _ = (|z| * s ^ (-(1 / 2) : ℝ)) * (r ^ (-(12 / 5) : ℝ) + 6 / 10 * r ^ (-(1 / 2) : ℝ)) +
        3 / 10 * (|z| * r ^ (-(1 / 6) : ℝ)) := by ring
    _ ≤ P * (1 + 6 / 10 * 1) + 3 / 10 * (P * 1) := by gcongr
    _ ≤ 2 * P := by nlinarith

/-- `|z| r^{1/16} ≤ P` near the origin from `|z| ≤ P s r²`. -/
private theorem near_grow (hs : 0 < s) (hsr : s ≤ r) (hr1 : r ≤ 1) (hP : 0 ≤ P)
    (hz : |z| ≤ P * s * r ^ 2) : |z| * r ^ (1 / 16 : ℝ) ≤ P := by
  have hr : 0 < r := hs.trans_le hsr
  have h1 : r ^ (1 / 16 : ℝ) ≤ 1 := rpow_le_one_of_le_one hr hr1 (by norm_num)
  have h2 : s * r ^ 2 ≤ 1 := by
    have : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
    nlinarith
  calc |z| * r ^ (1 / 16 : ℝ) ≤ |z| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg z)
    _ ≤ P * s * r ^ 2 := by linarith
    _ = P * (s * r ^ 2) := by ring
    _ ≤ P * 1 := mul_le_mul_of_nonneg_left h2 hP
    _ = P := mul_one P

/-- `ψ₁ ≤ 2` for `r ≥ 1`. -/
private theorem psi_le_of_one_le (hr1 : 1 ≤ r) :
    r ^ (-2 : ℝ) + 1 / 2 * r ^ (-(1 / 2) : ℝ) + 1 / 5 * r ^ (-(1 / 6) : ℝ) ≤ 2 := by
  have a1 := rpow_le_one_of_one_le_of_nonpos hr1 (show (-2 : ℝ) ≤ 0 by norm_num)
  have a2 := rpow_le_one_of_one_le_of_nonpos hr1 (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
  have a3 := rpow_le_one_of_one_le_of_nonpos hr1 (show -(1 / 6 : ℝ) ≤ 0 by norm_num)
  linarith

/-- `r² ψ₁ ≤ 2` for `0 < r ≤ 1`. -/
private theorem sq_mul_psi_le (hr : 0 < r) (hr1 : r ≤ 1) :
    r ^ 2 * (r ^ (-2 : ℝ) + 1 / 2 * r ^ (-(1 / 2) : ℝ) + 1 / 5 * r ^ (-(1 / 6) : ℝ)) ≤ 2 := by
  rw [sq_eq_rpow]
  have e1 : r ^ (2 : ℝ) * r ^ (-2 : ℝ) = 1 := by rw [← Real.rpow_add hr]; norm_num
  have e2 : r ^ (2 : ℝ) * r ^ (-(1 / 2) : ℝ) = r ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hr]; norm_num
  have e3 : r ^ (2 : ℝ) * r ^ (-(1 / 6) : ℝ) = r ^ (11 / 6 : ℝ) := by
    rw [← Real.rpow_add hr]; norm_num
  have a2 : r ^ (3 / 2 : ℝ) ≤ 1 := rpow_le_one_of_le_one hr hr1 (by norm_num)
  have a3 : r ^ (11 / 6 : ℝ) ≤ 1 := rpow_le_one_of_le_one hr hr1 (by norm_num)
  calc r ^ (2 : ℝ) * (r ^ (-2 : ℝ) + 1 / 2 * r ^ (-(1 / 2) : ℝ) + 1 / 5 * r ^ (-(1 / 6) : ℝ)) =
      r ^ (2 : ℝ) * r ^ (-2 : ℝ) + 1 / 2 * (r ^ (2 : ℝ) * r ^ (-(1 / 2) : ℝ)) +
        1 / 5 * (r ^ (2 : ℝ) * r ^ (-(1 / 6) : ℝ)) := by ring
    _ = 1 + 1 / 2 * r ^ (3 / 2 : ℝ) + 1 / 5 * r ^ (11 / 6 : ℝ) := by rw [e1, e2, e3]
    _ ≤ 2 := by linarith

/-- `|∇ψ₁| ≤ 3` for `r ≥ 1`. -/
private theorem dpsi_le_of_one_le (hr1 : 1 ≤ r) :
    2 * r ^ (-3 : ℝ) + 1 / 4 * r ^ (-(3 / 2) : ℝ) + 1 / 30 * r ^ (-(7 / 6) : ℝ) ≤ 3 := by
  have a1 := rpow_le_one_of_one_le_of_nonpos hr1 (show (-3 : ℝ) ≤ 0 by norm_num)
  have a2 := rpow_le_one_of_one_le_of_nonpos hr1 (show -(3 / 2 : ℝ) ≤ 0 by norm_num)
  have a3 := rpow_le_one_of_one_le_of_nonpos hr1 (show -(7 / 6 : ℝ) ≤ 0 by norm_num)
  linarith

/-- `s r² |∇ψ₁| ≤ 3` for `0 < s ≤ r ≤ 1`. -/
private theorem mul_sq_mul_dpsi_le (hs : 0 < s) (hsr : s ≤ r) (hr1 : r ≤ 1) :
    s * r ^ 2 * (2 * r ^ (-3 : ℝ) + 1 / 4 * r ^ (-(3 / 2) : ℝ) + 1 / 30 * r ^ (-(7 / 6) : ℝ)) ≤
      3 := by
  have hr : 0 < r := hs.trans_le hsr
  have hd : 0 ≤ 2 * r ^ (-3 : ℝ) + 1 / 4 * r ^ (-(3 / 2) : ℝ) + 1 / 30 * r ^ (-(7 / 6) : ℝ) := by
    positivity
  calc s * r ^ 2 * (2 * r ^ (-3 : ℝ) + 1 / 4 * r ^ (-(3 / 2) : ℝ) +
        1 / 30 * r ^ (-(7 / 6) : ℝ)) ≤
        r * r ^ 2 * (2 * r ^ (-3 : ℝ) + 1 / 4 * r ^ (-(3 / 2) : ℝ) +
          1 / 30 * r ^ (-(7 / 6) : ℝ)) := by
        gcongr
    _ = 2 * r ^ ((1 : ℝ) + 2 + -3) + 1 / 4 * r ^ ((1 : ℝ) + 2 + -(3 / 2)) +
        1 / 30 * r ^ ((1 : ℝ) + 2 + -(7 / 6)) := by
        rw [sq_eq_rpow, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_add hr,
          Real.rpow_add hr, Real.rpow_add hr, Real.rpow_one]
        ring
    _ ≤ 2 * 1 + 1 / 4 * 1 + 1 / 30 * 1 := by
        gcongr
        · exact rpow_le_one_of_le_one hr hr1 (by norm_num)
        · exact rpow_le_one_of_le_one hr hr1 (by norm_num)
        · exact rpow_le_one_of_le_one hr hr1 (by norm_num)
    _ ≤ 3 := by norm_num

end Pointwise

/-! ### The `X₁` norm -/

/-- The weight `ψ₁` is nonnegative. -/
theorem holderWeight_zero_nonneg (x : ℝ^2) : 0 ≤ holderWeight 0 x := by
  rw [holderWeight_zero_eq]; positivity

/-- The weight `φ₁` is nonnegative. -/
theorem decayWeight_zero_nonneg (x : ℝ^2) : 0 ≤ decayWeight 0 x := by
  rw [decayWeight_zero_eq]; positivity

/-- The weight `φ_{g,1}` is nonnegative. -/
theorem growWeight_zero_nonneg (x : ℝ^2) : 0 ≤ growWeight 0 x := by
  rw [growWeight_zero_eq]; have := decayWeight_zero_nonneg x; positivity

/-- A pointwise bound `|f| ρ ≤ B` on the quadrant bounds the weighted sup norm. -/
theorem weightedNorm_le_ofReal {f ρ : ℝ^2 → ℝ} {B : ℝ} (hρ : ∀ x ∈ quadrant, 0 ≤ ρ x)
    (h : ∀ x ∈ quadrant, |f x| * ρ x ≤ B) : weightedNorm f ρ ≤ ENNReal.ofReal B := by
  unfold weightedNorm supNormOn
  refine iSup₂_le fun x hx ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hρ x hx)]
  exact ENNReal.ofReal_le_ofReal (h x hx)

/-- **Chen and Hou, Part I, Proposition 6.9: the `X₁` norm (6.33) from pointwise bounds.** Let
`P = K D` with `0 ≤ K`, `0 ≤ E ≤ D`, and let `Z` be differentiable on the open quadrant with
`|Z(x)| ≤ P x₁ |x|²` and `|∇Z(x)| ≤ P |x|²` for `|x| ≤ 1`, `|Z(x)| |x|^{1/16} ≤ P` for `|x| ≥ 1`,
and `|Z(x)| ≤ K E x₁`, `|∇Z(x)| ≤ K E` on the quadrant. Then `‖Z φ₁‖_∞`, `‖Z φ_{g,1}‖_∞` and
`[Z ψ₁]_{C^{1/2}_{g₁}}` are at most `27 K D`, which is the form of (6.34) used in the proof of
Proposition 6.9.

It turns the weighted norm into five pointwise inequalities, which is how the smallness of the
corrected source is proved. Proof: near the origin the bound `|Z| ≤ P x₁ |x|²` absorbs the
singular factors of the weights, away from it the decay bound and the bound by `x₁` do; the
Hölder seminorm is the embedding `weightedSeminorm_holderGap_zero_le` applied to `Z ψ₁`. -/
theorem weightedNorms_le_of_pointwise {Z : ℝ^2 → ℝ} {D E K : ℝ} (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hED : E ≤ D) (hZd : ∀ x ∈ quadrant, DifferentiableAt ℝ Z x)
    (h1 : ∀ x ∈ quadrant, ‖x‖ ≤ 1 → |Z x| ≤ K * D * x 0 * ‖x‖ ^ 2)
    (h2 : ∀ x ∈ quadrant, ‖x‖ ≤ 1 → ‖fderiv ℝ Z x‖ ≤ K * D * ‖x‖ ^ 2)
    (h3 : ∀ x ∈ quadrant, 1 ≤ ‖x‖ → |Z x| * ‖x‖ ^ (1 / 16 : ℝ) ≤ K * D)
    (h4 : ∀ x ∈ quadrant, |Z x| ≤ K * E * x 0)
    (h5 : ∀ x ∈ quadrant, ‖fderiv ℝ Z x‖ ≤ K * E) :
    weightedNorm Z (decayWeight 0) ≤ ENNReal.ofReal (27 * K * D) ∧
      weightedNorm Z (growWeight 0) ≤ ENNReal.ofReal (27 * K * D) ∧
      weightedHolder 0 Z ≤ ENNReal.ofReal (27 * K * D) := by
  have h27 : 27 * K * D = 27 * (K * D) := by ring
  rw [h27]
  set P := K * D with hPdef
  have hD : 0 ≤ D := hE.trans hED
  have hP : 0 ≤ P := mul_nonneg hK hD
  have hKE : K * E ≤ P := mul_le_mul_of_nonneg_left hED hK
  have hKE0 : 0 ≤ K * E := mul_nonneg hK hE
  have geom : ∀ x ∈ quadrant, 0 < x 0 ∧ 0 < ‖x‖ ∧ x 0 ≤ ‖x‖ := by
    intro x hx
    have hs : 0 < x 0 := hx.1
    have hsr : x 0 ≤ ‖x‖ := by
      have : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 0
      linarith [le_abs_self (x 0)]
    exact ⟨hs, hs.trans_le hsr, hsr⟩
  have hzP : ∀ x ∈ quadrant, |Z x| ≤ P := by
    intro x hx
    obtain ⟨hs, hr, hsr⟩ := geom x hx
    rcases le_total ‖x‖ 1 with hr1 | hr1
    · have hz := h1 x hx hr1
      have hsq : x 0 * ‖x‖ ^ 2 ≤ 1 := by
        have : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
        nlinarith
      calc |Z x| ≤ P * x 0 * ‖x‖ ^ 2 := hz
        _ = P * (x 0 * ‖x‖ ^ 2) := by ring
        _ ≤ P * 1 := mul_le_mul_of_nonneg_left hsq hP
        _ = P := mul_one P
    · have hz := h3 x hx hr1
      have h16 : 1 ≤ ‖x‖ ^ (1 / 16 : ℝ) := Real.one_le_rpow hr1 (by norm_num)
      nlinarith [abs_nonneg (Z x)]
  have hdecay : ∀ x ∈ quadrant, |Z x| * decayWeight 0 x ≤ 2 * P := by
    intro x hx
    obtain ⟨hs, hr, hsr⟩ := geom x hx
    rw [decayWeight_zero_eq, abs_of_pos hs]
    rcases le_total ‖x‖ 1 with hr1 | hr1
    · exact near_decay hs hsr hr1 hP (h1 x hx hr1)
    · exact far_decay hs hr1 hP (hzP x hx)
        (abs_mul_rpow_neg_half_le hs hKE0 hKE (hzP x hx) (h4 x hx))
  have hgrow : ∀ x ∈ quadrant, |Z x| * growWeight 0 x ≤ 3 * P := by
    intro x hx
    obtain ⟨hs, hr, hsr⟩ := geom x hx
    rw [growWeight_zero_eq, mul_add]
    have hg : |Z x| * ‖x‖ ^ (1 / 16 : ℝ) ≤ P := by
      rcases le_total ‖x‖ 1 with hr1 | hr1
      · exact near_grow hs hsr hr1 hP (h1 x hx hr1)
      · exact h3 x hx hr1
    linarith [hdecay x hx]
  refine ⟨weightedNorm_le_ofReal (fun x _ ↦ decayWeight_zero_nonneg x)
      (fun x hx ↦ (hdecay x hx).trans (by linarith)),
    weightedNorm_le_ofReal (fun x _ ↦ growWeight_zero_nonneg x)
      (fun x hx ↦ (hgrow x hx).trans (by linarith)), ?_⟩
  -- the Hölder seminorm of `H = Z ψ₁`
  have hne : ∀ x ∈ quadrant, x ≠ 0 := fun x hx ↦ norm_pos_iff.mp (geom x hx).2.1
  have hHd : ∀ x ∈ quadrant, DifferentiableAt ℝ (fun y ↦ Z y * holderWeight 0 y) x :=
    fun x hx ↦ (hZd x hx).mul (holderWeight_zero_fderiv (hne x hx)).1
  have hHa : ∀ x ∈ quadrant, |Z x * holderWeight 0 x| ≤ 2 * P := by
    intro x hx
    obtain ⟨hs, hr, hsr⟩ := geom x hx
    rw [abs_mul, abs_of_nonneg (holderWeight_zero_nonneg x), holderWeight_zero_eq]
    rcases le_total ‖x‖ 1 with hr1 | hr1
    · have hψ := sq_mul_psi_le hr hr1
      have hψ0 : 0 ≤ ‖x‖ ^ (-2 : ℝ) + 1 / 2 * ‖x‖ ^ (-(1 / 2) : ℝ) + 1 / 5 * ‖x‖ ^ (-(1 / 6) : ℝ) :=
        by positivity
      have hs1 : x 0 ≤ 1 := hsr.trans hr1
      calc |Z x| * (‖x‖ ^ (-2 : ℝ) + 1 / 2 * ‖x‖ ^ (-(1 / 2) : ℝ) + 1 / 5 * ‖x‖ ^ (-(1 / 6) : ℝ)) ≤
            P * x 0 * ‖x‖ ^ 2 *
              (‖x‖ ^ (-2 : ℝ) + 1 / 2 * ‖x‖ ^ (-(1 / 2) : ℝ) + 1 / 5 * ‖x‖ ^ (-(1 / 6) : ℝ)) :=
            mul_le_mul_of_nonneg_right (h1 x hx hr1) hψ0
        _ = P * x 0 * (‖x‖ ^ 2 *
              (‖x‖ ^ (-2 : ℝ) + 1 / 2 * ‖x‖ ^ (-(1 / 2) : ℝ) + 1 / 5 * ‖x‖ ^ (-(1 / 6) : ℝ))) := by
            ring
        _ ≤ P * 1 * 2 := by gcongr
        _ = 2 * P := by ring
    · have hψ := psi_le_of_one_le hr1
      calc |Z x| * (‖x‖ ^ (-2 : ℝ) + 1 / 2 * ‖x‖ ^ (-(1 / 2) : ℝ) + 1 / 5 * ‖x‖ ^ (-(1 / 6) : ℝ)) ≤
            P * 2 := mul_le_mul (hzP x hx) hψ (by positivity) hP
        _ = 2 * P := by ring
  have hHb : ∀ x ∈ quadrant, ‖fderiv ℝ (fun y ↦ Z y * holderWeight 0 y) x‖ ≤ 5 * P := by
    intro x hx
    obtain ⟨hs, hr, hsr⟩ := geom x hx
    obtain ⟨hψd, hψb⟩ := holderWeight_zero_fderiv (hne x hx)
    have hHf : HasFDerivAt (fun y ↦ Z y * holderWeight 0 y)
        (Z x • fderiv ℝ (holderWeight 0) x + holderWeight 0 x • fderiv ℝ Z x) x :=
      (hZd x hx).hasFDerivAt.mul hψd.hasFDerivAt
    rw [hHf.fderiv]
    have hψ0 := holderWeight_zero_nonneg x
    have hsplit : ‖Z x • fderiv ℝ (holderWeight 0) x + holderWeight 0 x • fderiv ℝ Z x‖ ≤
        |Z x| * ‖fderiv ℝ (holderWeight 0) x‖ + holderWeight 0 x * ‖fderiv ℝ Z x‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hψ0]
    refine hsplit.trans ?_
    rw [holderWeight_zero_eq]
    rw [holderWeight_zero_eq] at hψ0
    rcases le_total ‖x‖ 1 with hr1 | hr1
    · have hA : |Z x| * ‖fderiv ℝ (holderWeight 0) x‖ ≤ 3 * P := by
        calc |Z x| * ‖fderiv ℝ (holderWeight 0) x‖ ≤ P * x 0 * ‖x‖ ^ 2 *
              (2 * ‖x‖ ^ (-3 : ℝ) + 1 / 4 * ‖x‖ ^ (-(3 / 2) : ℝ) + 1 / 30 * ‖x‖ ^ (-(7 / 6) : ℝ)) :=
              mul_le_mul (h1 x hx hr1) hψb (norm_nonneg _) (by positivity)
          _ = P * (x 0 * ‖x‖ ^ 2 *
              (2 * ‖x‖ ^ (-3 : ℝ) + 1 / 4 * ‖x‖ ^ (-(3 / 2) : ℝ) +
                1 / 30 * ‖x‖ ^ (-(7 / 6) : ℝ))) := by
              ring
          _ ≤ P * 3 := mul_le_mul_of_nonneg_left (mul_sq_mul_dpsi_le hs hsr hr1) hP
          _ = 3 * P := by ring
      have hB : (‖x‖ ^ (-2 : ℝ) + 1 / 2 * ‖x‖ ^ (-(1 / 2) : ℝ) + 1 / 5 * ‖x‖ ^ (-(1 / 6) : ℝ)) *
          ‖fderiv ℝ Z x‖ ≤ 2 * P := by
        calc (‖x‖ ^ (-2 : ℝ) + 1 / 2 * ‖x‖ ^ (-(1 / 2) : ℝ) + 1 / 5 * ‖x‖ ^ (-(1 / 6) : ℝ)) *
              ‖fderiv ℝ Z x‖ ≤
            (‖x‖ ^ (-2 : ℝ) + 1 / 2 * ‖x‖ ^ (-(1 / 2) : ℝ) + 1 / 5 * ‖x‖ ^ (-(1 / 6) : ℝ)) *
              (P * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (h2 x hx hr1) hψ0
          _ = P * (‖x‖ ^ 2 *
              (‖x‖ ^ (-2 : ℝ) + 1 / 2 * ‖x‖ ^ (-(1 / 2) : ℝ) + 1 / 5 * ‖x‖ ^ (-(1 / 6) : ℝ))) := by
              ring
          _ ≤ P * 2 := mul_le_mul_of_nonneg_left (sq_mul_psi_le hr hr1) hP
          _ = 2 * P := by ring
      linarith
    · have hA : |Z x| * ‖fderiv ℝ (holderWeight 0) x‖ ≤ 3 * P := by
        calc |Z x| * ‖fderiv ℝ (holderWeight 0) x‖ ≤ P * 3 :=
              mul_le_mul (hzP x hx) (hψb.trans (dpsi_le_of_one_le hr1)) (norm_nonneg _) hP
          _ = 3 * P := by ring
      have hB : (‖x‖ ^ (-2 : ℝ) + 1 / 2 * ‖x‖ ^ (-(1 / 2) : ℝ) + 1 / 5 * ‖x‖ ^ (-(1 / 6) : ℝ)) *
          ‖fderiv ℝ Z x‖ ≤ 2 * P := by
        exact mul_le_mul (psi_le_of_one_le hr1) ((h5 x hx).trans hKE) (norm_nonneg _)
          (by norm_num)
      linarith
  have hH := weightedSeminorm_holderGap_zero_le hHd hHa hHb
  have h27' : 3 * (2 * (2 * P) + 5 * P) = 27 * P := by ring
  rw [h27'] at hH
  exact hH

end Euler.BoundaryBlowup
