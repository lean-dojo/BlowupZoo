/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.MainTerms
public import EulerBlowup.Boundary.Velocity.SourceHolder
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The main source is close to the vorticity in `X₁` (Part I, (6.42))

## Motivation

The 3D velocity near the wall is the planar velocity of the main source `Ω`, not of the
vorticity `ω`. How far is `Ω` from `ω` in the norm `X₁` of the energy? The answer must carry the
small factor `C_l S`, which is the reason why the cylinder is a perturbation of the half-plane
(step 2 of the Euler outline, the main terms of the velocity, Part I (6.42); question
`bb-steps`).

## The idea

Chen and Hou, Part I, (6.42), compare the main source `Ω = Ω† χ₄ - Z` of (6.40) with the vorticity
`ω`: within the support `χ₄ = 1`, so `Ω - ω = ω (r^{3/2} - 1) - Z`, and with `|r - 1| ≲ C_l S`
on the support and Proposition 6.9 for `Z`,

`‖Ω - ω‖_{X₁} ≲ C_l S (‖ω‖_{X₁} + ‖|x|⁻¹ ω‖_∞)`

(the case `i = 0` of (6.42a)). The term `‖|x|⁻¹ ω‖_∞` is the part `‖Ω† |x|⁻¹‖_∞` of the quantity
`M` of Proposition 6.9 ((6.35)); Part I keeps it in (6.42) and drops it in (6.61a) and (6.62c),
where it is not controlled by the remaining norms. Here it is the hypothesis `|ω(y)| ≤ M |y|`.

The ingredients are:

* the product rule `‖ω h‖_{X₁} ≤ (A + 27 √(A Λ)) ‖ω‖_{X₁}` when `|h| ≤ A` and `h` is
  `Λ`-Lipschitz on the support of `ω` (with `ψ₁ ≤ 6 φ₁` and `g₁(h) |h|^{1/2} ≤ 3`); for
  `h = r^{3/2} - 1`, `A = 2 C_l S` and `Λ = 2 C_l`;
* Proposition 6.9 with the weighted Hölder hypothesis of (6.36),
  `|⟨y⟩^{-p} Ω†(y) - ⟨z⟩^{-p} Ω†(z)| ≤ M |y - z|^α`, which `X₁` sources satisfy with `p = 1/6`
  and `α = 1/2` (`exists_weighted`), with no dependence on the support size;
* the norm reads only the open quadrant and satisfies the triangle inequality.

## Main results

* `exists_sourceNorm_mainSource_sub_le`: Part I (6.42), `i = 0`. There are `ν < 1/32` and `C`
  such that `‖Ω - ω‖_{X₁} ≤ C C_l S M` and `‖Ω‖_{X₁} ≤ C M` whenever `C_l (1 + S) < ν`,
  `‖ω‖_{X₁} ≤ M` and `|ω(y)| ≤ M |y|` (all supported rescaled streams; `ν` and `C` are not
  computed).
* `exists_isSource_mainSource`: under the same hypotheses the main source is an `X₁` source.
* `sourceNorm_mul_le`: the product rule for the `X₁` norm (all `ω`, `h` with the stated bounds).
* `exists_correctedSource_le_of_weighted`: Proposition 6.9 with the weighted Hölder form (6.36)
  of `M`, with a constant that does not depend on the support size.
* `sourceNorm_congr`, `sourceNorm_sub_le`, `sourceNorm_le_ofReal`,
  `weightedNorm_decayWeight_le_sourceNorm`, `weightedNorm_growWeight_le_sourceNorm`,
  `weightedHolder_le_sourceNorm`, `abs_mul_le_of_sourceNorm_le`: reading and assembling the `X₁`
  norm.
* `abs_radius_mul_integratingFactor_le_one`, `abs_radius_mul_integratingFactor_sub_le`,
  `abs_radius_mul_integratingFactor_sub_one_le`: `r^{3/2}` is at most `1`, is `2 C_l`-Lipschitz
  and `|r^{3/2} - 1| ≤ 2 C_l y` on the closed upper half-plane.

## Relations

The main source is defined in `MainTerms.lean`; the class of `X₁` sources and its Hölder bounds
are in `SourceBounds.lean` and `SourceHolder.lean`; Proposition 6.9 is in the folder
`Localized`. `MainTermsWeighted.lean` proves the weighted form of (6.42).
`Stability/FiniteRankVorticity.lean`, `Stability/Rate.lean` and `Stability/FunctionalBounds.lean`
use the estimate for the coefficients of the modes and for the rate, and the comparisons of
`Stability/` use the lemmas on the `X₁` norm (`sourceNorm_congr` is used by more than twenty
declarations).

## What stays open

Nothing in this module. The bound `|ω(y)| ≤ M |y|` is a hypothesis of the estimate, as the term
`‖|x|⁻¹ ω‖_∞` in (6.42). The constants `ν` and `C` are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.33)-(6.36), (6.40)-(6.42).
-/

@[expose] public noncomputable section

open Set Filter Metric SobolevSpace Boussinesq.BoundaryBlowup
open scoped Topology ENNReal

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-! ### Reading and assembling the `X₁` norm -/

section Norm

variable {f g : ℝ^2 → ℝ}

/-- The decaying weighted sup norm is at most the `X₁` norm. -/
theorem weightedNorm_decayWeight_le_sourceNorm (f : ℝ^2 → ℝ) :
    weightedNorm f (decayWeight 0) ≤ sourceNorm f :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- The growing weighted sup norm is at most the `X₁` norm. -/
theorem weightedNorm_growWeight_le_sourceNorm (f : ℝ^2 → ℝ) :
    weightedNorm f (growWeight 0) ≤ sourceNorm f :=
  (le_max_right _ _).trans (le_max_left _ _)

/-- The weighted Hölder seminorm is at most the `X₁` norm. -/
theorem weightedHolder_le_sourceNorm (f : ℝ^2 → ℝ) : weightedHolder 0 f ≤ sourceNorm f :=
  le_max_right _ _

/-- The `X₁` norm reads its argument only on the open quadrant. -/
theorem sourceNorm_congr (h : EqOn f g quadrant) : sourceNorm f = sourceNorm g := by
  have hN (ρ : ℝ^2 → ℝ) : weightedNorm f ρ = weightedNorm g ρ := by
    unfold weightedNorm supNormOn
    exact iSup_congr fun x ↦ iSup_congr fun hx ↦ by simp only [h hx]
  have hH : weightedHolder 0 f = weightedHolder 0 g := by
    unfold weightedHolder HolderSpace.weightedSeminorm
    exact iSup_congr fun x ↦ iSup_congr fun hx ↦ iSup_congr fun z ↦ iSup_congr fun hz ↦ by
      simp only [h hx, h hz]
  unfold sourceNorm
  rw [hN, hN, hH]

/-- Assembling the `X₁` norm from its three parts. -/
theorem sourceNorm_le_ofReal {B : ℝ}
    (h1 : ∀ x ∈ quadrant, |f x| * decayWeight 0 x ≤ B)
    (h2 : ∀ x ∈ quadrant, |f x| * growWeight 0 x ≤ B)
    (h3 : ∀ x ∈ quadrant, ∀ z ∈ quadrant,
      |f x * holderWeight 0 x - f z * holderWeight 0 z| * holderGap 0 (x - z) ≤ B) :
    sourceNorm f ≤ ENNReal.ofReal B := by
  refine max_le (max_le ?_ ?_) ?_
  · exact weightedNorm_le_ofReal (fun x _ ↦ decayWeight_zero_nonneg x) h1
  · exact weightedNorm_le_ofReal (fun x _ ↦ growWeight_zero_nonneg x) h2
  · unfold weightedHolder
    refine HolderSpace.weightedSeminorm_le_iff.2 fun x hx z hz ↦ ?_
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h3 x hx z hz)

/-- The pointwise parts of an `X₁` bound. -/
theorem abs_mul_le_of_sourceNorm_le {M : ℝ} (hM : 0 ≤ M) (h : sourceNorm f ≤ ENNReal.ofReal M)
    {x : ℝ^2} (hx : x ∈ quadrant) :
    |f x| * decayWeight 0 x ≤ M ∧ |f x| * growWeight 0 x ≤ M := by
  have h1 := abs_mul_le_of_weightedNorm_le hM
    ((weightedNorm_decayWeight_le_sourceNorm f).trans h) hx
  have h2 := abs_mul_le_of_weightedNorm_le hM
    ((weightedNorm_growWeight_le_sourceNorm f).trans h) hx
  rw [abs_mul, abs_of_nonneg (decayWeight_zero_nonneg x)] at h1
  rw [abs_mul, abs_of_nonneg (growWeight_zero_nonneg x)] at h2
  exact ⟨h1, h2⟩

/-- **The triangle inequality for the `X₁` norm.** -/
theorem sourceNorm_sub_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : sourceNorm f ≤ ENNReal.ofReal A) (hg : sourceNorm g ≤ ENNReal.ofReal B) :
    sourceNorm (fun x ↦ f x - g x) ≤ ENNReal.ofReal (A + B) := by
  refine sourceNorm_le_ofReal (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (fun x hx z hz ↦ ?_)
  · have h1 := (abs_mul_le_of_sourceNorm_le hA hf hx).1
    have h2 := (abs_mul_le_of_sourceNorm_le hB hg hx).1
    have hw := decayWeight_zero_nonneg x
    calc |f x - g x| * decayWeight 0 x ≤ (|f x| + |g x|) * decayWeight 0 x := by
          gcongr; exact abs_sub _ _
      _ ≤ A + B := by linarith
  · have h1 := (abs_mul_le_of_sourceNorm_le hA hf hx).2
    have h2 := (abs_mul_le_of_sourceNorm_le hB hg hx).2
    have hw := growWeight_zero_nonneg x
    calc |f x - g x| * growWeight 0 x ≤ (|f x| + |g x|) * growWeight 0 x := by
          gcongr; exact abs_sub _ _
      _ ≤ A + B := by linarith
  · have h1 := abs_sub_mul_le_of_weightedHolder_le hA ((weightedHolder_le_sourceNorm f).trans hf)
      hx hz
    have h2 := abs_sub_mul_le_of_weightedHolder_le hB ((weightedHolder_le_sourceNorm g).trans hg)
      hx hz
    have hg0 : 0 ≤ holderGap 0 (x - z) :=
      anisotropicWeight_nonneg (fun j ↦ holderGapCoeff_zero_pos j) _
    calc |(f x - g x) * holderWeight 0 x - (f z - g z) * holderWeight 0 z| * holderGap 0 (x - z)
        ≤ (|f x * holderWeight 0 x - f z * holderWeight 0 z| +
            |g x * holderWeight 0 x - g z * holderWeight 0 z|) * holderGap 0 (x - z) := by
          gcongr
          rw [show (f x - g x) * holderWeight 0 x - (f z - g z) * holderWeight 0 z =
            (f x * holderWeight 0 x - f z * holderWeight 0 z) -
              (g x * holderWeight 0 x - g z * holderWeight 0 z) by ring]
          exact abs_sub _ _
      _ ≤ A + B := by nlinarith

end Norm

/-! ### The product rule -/

/-- On the quadrant `ψ₁ ≤ 6 φ₁`. -/
theorem holderWeight_zero_le_decayWeight_zero {x : ℝ^2} (hx : x ∈ quadrant) :
    holderWeight 0 x ≤ 6 * decayWeight 0 x := by
  have hx0 : 0 < |x 0| := abs_pos.mpr hx.1.ne'
  have hle := abs_apply_le_norm x 0
  have hr : 0 < ‖x‖ := lt_of_lt_of_le hx0 hle
  have h1 : ‖x‖ ^ (-(1 / 2) : ℝ) ≤ |x 0| ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hx0 hle (by norm_num)
  have e1 : ‖x‖ ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(12 / 5) : ℝ) = ‖x‖ ^ (-(29 / 10) : ℝ) := by
    rw [← Real.rpow_add hr]; norm_num
  have e2 : ‖x‖ ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(1 / 2) : ℝ) = ‖x‖ ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hr]; norm_num
  have h2 : ‖x‖ ^ (-2 : ℝ) ≤ ‖x‖ ^ (-(29 / 10) : ℝ) + ‖x‖ ^ (-1 : ℝ) := by
    rcases le_total ‖x‖ 1 with h | h
    · have := Real.rpow_le_rpow_of_exponent_ge hr h (by norm_num : (-(29 / 10) : ℝ) ≤ -2)
      have : 0 ≤ ‖x‖ ^ (-1 : ℝ) := by positivity
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (-2 : ℝ) ≤ -1)
      have : 0 ≤ ‖x‖ ^ (-(29 / 10) : ℝ) := by positivity
      linarith
  have h3 : ‖x‖ ^ (-(1 / 2) : ℝ) ≤ ‖x‖ ^ (-2 : ℝ) + ‖x‖ ^ (-(1 / 6) : ℝ) := by
    rcases le_total ‖x‖ 1 with h | h
    · have := Real.rpow_le_rpow_of_exponent_ge hr h (by norm_num : (-2 : ℝ) ≤ -(1 / 2))
      have : 0 ≤ ‖x‖ ^ (-(1 / 6) : ℝ) := by positivity
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (-(1 / 2) : ℝ) ≤ -(1 / 6))
      have : 0 ≤ ‖x‖ ^ (-2 : ℝ) := by positivity
      linarith
  rw [holderWeight_zero_eq, decayWeight_zero_eq]
  have hA : 0 ≤ ‖x‖ ^ (-(12 / 5) : ℝ) := by positivity
  have hB : 0 ≤ ‖x‖ ^ (-(1 / 2) : ℝ) := by positivity
  have hC : 0 ≤ ‖x‖ ^ (-(1 / 6) : ℝ) := by positivity
  have hm1 : ‖x‖ ^ (-(29 / 10) : ℝ) ≤ |x 0| ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(12 / 5) : ℝ) := by
    rw [← e1]; exact mul_le_mul_of_nonneg_right h1 hA
  have hm2 : ‖x‖ ^ (-1 : ℝ) ≤ |x 0| ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(1 / 2) : ℝ) := by
    rw [← e2]; exact mul_le_mul_of_nonneg_right h1 hB
  have hD : 0 ≤ ‖x‖ ^ (-1 : ℝ) := by positivity
  nlinarith

/-- `min(a, b) ≤ √(a b)` for `a, b ≥ 0`. -/
private theorem min_le_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ √(a * b) := by
  rw [Real.le_sqrt (le_min ha hb) (mul_nonneg ha hb), sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min ha hb) ha

/-- **The product rule for the `X₁` norm.** If `‖ω‖_{X₁} ≤ M`, and on the part of the quadrant where
`ω ≠ 0` the factor `h` satisfies `|h| ≤ A` and `|h(y) - h(z)| ≤ Λ |y - z|`, then
`‖ω h‖_{X₁} ≤ (A + 27 √(A Λ)) M`. -/
theorem sourceNorm_mul_le {ω h : ℝ^2 → ℝ} {M A Λ : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hΛ : 0 ≤ Λ)
    (hω : sourceNorm ω ≤ ENNReal.ofReal M)
    (hhA : ∀ y ∈ quadrant, ω y ≠ 0 → |h y| ≤ A)
    (hhΛ : ∀ y ∈ quadrant, ∀ z ∈ quadrant, ω y ≠ 0 → ω z ≠ 0 → |h y - h z| ≤ Λ * ‖y - z‖) :
    sourceNorm (fun y ↦ ω y * h y) ≤ ENNReal.ofReal ((A + 27 * √(A * Λ)) * M) := by
  have hsq : 0 ≤ √(A * Λ) := Real.sqrt_nonneg _
  have hAB : A * M ≤ (A + 27 * √(A * Λ)) * M := by nlinarith
  have hsup : ∀ y ∈ quadrant, ∀ ρ : ℝ^2 → ℝ, 0 ≤ ρ y → |ω y| * ρ y ≤ M →
      |ω y * h y| * ρ y ≤ (A + 27 * √(A * Λ)) * M := by
    intro y hy ρ hρ hωρ
    by_cases hω0 : ω y = 0
    · simp only [hω0, zero_mul, abs_zero]; positivity
    calc |ω y * h y| * ρ y = (|ω y| * ρ y) * |h y| := by rw [abs_mul]; ring
      _ ≤ M * A := mul_le_mul hωρ (hhA y hy hω0) (abs_nonneg _) hM
      _ ≤ (A + 27 * √(A * Λ)) * M := by linarith
  refine sourceNorm_le_ofReal
    (fun x hx ↦ hsup x hx _ (decayWeight_zero_nonneg x) (abs_mul_le_of_sourceNorm_le hM hω hx).1)
    (fun x hx ↦ hsup x hx _ (growWeight_zero_nonneg x) (abs_mul_le_of_sourceNorm_le hM hω hx).2)
    (fun x hx z hz ↦ ?_)
  set P : ℝ^2 → ℝ := fun y ↦ ω y * holderWeight 0 y with hP
  have hPH : |P x - P z| * holderGap 0 (x - z) ≤ M :=
    abs_sub_mul_le_of_weightedHolder_le hM ((weightedHolder_le_sourceNorm ω).trans hω) hx hz
  have hPb : ∀ y ∈ quadrant, |P y| ≤ 6 * M := by
    intro y hy
    have h1 := (abs_mul_le_of_sourceNorm_le hM hω hy).1
    have hψ := holderWeight_zero_le_decayWeight_zero hy
    rw [hP, abs_mul, abs_of_nonneg (holderWeight_zero_nonneg y)]
    calc |ω y| * holderWeight 0 y ≤ |ω y| * (6 * decayWeight 0 y) :=
          mul_le_mul_of_nonneg_left hψ (abs_nonneg _)
      _ = 6 * (|ω y| * decayWeight 0 y) := by ring
      _ ≤ 6 * M := by linarith
  have hg0 : 0 ≤ holderGap 0 (x - z) :=
    anisotropicWeight_nonneg (fun j ↦ holderGapCoeff_zero_pos j) _
  have hgs : holderGap 0 (x - z) * √‖x - z‖ ≤ 3 := holderGap_zero_mul_sqrt_le _
  have hfun : ∀ y, ω y * h y * holderWeight 0 y = P y * h y := fun y ↦ by rw [hP]; ring
  simp only [hfun]
  by_cases hx0 : ω x = 0
  · by_cases hz0 : ω z = 0
    · have hPx : P x = 0 := by simp [hP, hx0]
      have hPz : P z = 0 := by simp [hP, hz0]
      rw [hPx, hPz, zero_mul, zero_mul, sub_zero, abs_zero, zero_mul]
      positivity
    · have hPx : P x = 0 := by simp [hP, hx0]
      calc |P x * h x - P z * h z| * holderGap 0 (x - z)
          = (|P x - P z| * holderGap 0 (x - z)) * |h z| := by
            rw [hPx, zero_mul, zero_sub, abs_neg, abs_mul, zero_sub, abs_neg]; ring
        _ ≤ M * A := mul_le_mul hPH (hhA z hz hz0) (abs_nonneg _) hM
        _ ≤ _ := by linarith
  · by_cases hz0 : ω z = 0
    · have hPz : P z = 0 := by simp [hP, hz0]
      calc |P x * h x - P z * h z| * holderGap 0 (x - z)
          = (|P x - P z| * holderGap 0 (x - z)) * |h x| := by
            rw [hPz, zero_mul, sub_zero, sub_zero, abs_mul]; ring
        _ ≤ M * A := mul_le_mul hPH (hhA x hx hx0) (abs_nonneg _) hM
        _ ≤ _ := by linarith
    · have hhx := hhA x hx hx0
      have hhz := hhA z hz hz0
      have hd : |h x - h z| ≤ √(2 * A * Λ) * √‖x - z‖ := by
        have hmin : |h x - h z| ≤ min (Λ * ‖x - z‖) (2 * A) :=
          le_min (hhΛ x hx z hz hx0 hz0) (by
            calc |h x - h z| ≤ |h x| + |h z| := abs_sub _ _
              _ ≤ 2 * A := by linarith)
        refine hmin.trans ((min_le_sqrt_mul (by positivity) (by positivity)).trans (le_of_eq ?_))
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; ring
      have hsq2 : √(2 * A * Λ) ≤ 3 / 2 * √(A * Λ) := by
        rw [show 2 * A * Λ = 2 * (A * Λ) by ring, Real.sqrt_mul (by norm_num)]
        gcongr
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hsplit : |P x * h x - P z * h z| ≤ |P x - P z| * |h x| + |P z| * |h x - h z| := by
        rw [show P x * h x - P z * h z = (P x - P z) * h x + P z * (h x - h z) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
      have hPz := hPb z hz
      have hT1 : (|P x - P z| * holderGap 0 (x - z)) * |h x| ≤ M * A :=
        mul_le_mul hPH hhx (abs_nonneg _) hM
      have hT2 : |h x - h z| * holderGap 0 (x - z) ≤ √(2 * A * Λ) * 3 := by
        calc |h x - h z| * holderGap 0 (x - z)
            ≤ √(2 * A * Λ) * √‖x - z‖ * holderGap 0 (x - z) :=
              mul_le_mul_of_nonneg_right hd hg0
          _ = √(2 * A * Λ) * (holderGap 0 (x - z) * √‖x - z‖) := by ring
          _ ≤ √(2 * A * Λ) * 3 := mul_le_mul_of_nonneg_left hgs (Real.sqrt_nonneg _)
      have hT3 : |P z| * (|h x - h z| * holderGap 0 (x - z)) ≤ 6 * M * (√(2 * A * Λ) * 3) :=
        mul_le_mul hPz hT2 (by positivity) (by positivity)
      calc |P x * h x - P z * h z| * holderGap 0 (x - z)
          ≤ (|P x - P z| * |h x| + |P z| * |h x - h z|) * holderGap 0 (x - z) :=
            mul_le_mul_of_nonneg_right hsplit hg0
        _ = (|P x - P z| * holderGap 0 (x - z)) * |h x| +
              |P z| * (|h x - h z| * holderGap 0 (x - z)) := by ring
        _ ≤ (A + 27 * √(A * Λ)) * M := by
            have := mul_le_mul_of_nonneg_left hsq2 (by positivity : (0 : ℝ) ≤ 18 * M)
            nlinarith

/-! ### The factor `r^{3/2}` -/

/-- The profile `s ↦ s √s` is `2`-Lipschitz on `(-∞, 1]` (it vanishes for `s < 0`). -/
private theorem abs_mul_sqrt_sub_le {s t : ℝ} (hs : s ≤ 1) (ht : t ≤ 1) :
    |s * √s - t * √t| ≤ 2 * |s - t| := by
  wlog hst : t ≤ s generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s t]; exact this ht hs (le_of_not_ge hst)
  by_cases ht0 : t < 0
  · have htz : √t = 0 := Real.sqrt_eq_zero'.mpr ht0.le
    by_cases hs0 : s < 0
    · rw [Real.sqrt_eq_zero'.mpr hs0.le, htz]; simp
    · have hs0' : 0 ≤ s := le_of_not_gt hs0
      rw [htz, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg hs0' (Real.sqrt_nonneg _)),
        abs_of_nonneg (by linarith)]
      have : √s ≤ 1 := Real.sqrt_le_one.mpr hs
      nlinarith
  · have ht0' : 0 ≤ t := le_of_not_gt ht0
    have hs0 : 0 ≤ s := ht0'.trans hst
    have hss := Real.sqrt_nonneg s
    have hts := Real.sqrt_nonneg t
    have hs1 : √s ≤ 1 := Real.sqrt_le_one.mpr hs
    have ht1 : √t ≤ 1 := Real.sqrt_le_one.mpr ht
    have hsq : √t ≤ √s := Real.sqrt_le_sqrt hst
    have hdiff : (√s - √t) * (√s + √t) = s - t := by
      rw [show (√s - √t) * (√s + √t) = √s ^ 2 - √t ^ 2 by ring, Real.sq_sqrt hs0,
        Real.sq_sqrt ht0']
    have hm : t * √t ≤ s * √s := mul_le_mul hst hsq hts hs0
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have hd0 : 0 ≤ √s - √t := by linarith
    have h1 : √s * (√s - √t) ≤ s - t := by
      rw [← hdiff]; nlinarith [mul_nonneg hd0 hts]
    have h2 : s * (√s - √t) ≤ s - t := by
      calc s * (√s - √t) = √s * (√s * (√s - √t)) := by
            rw [← mul_assoc, Real.mul_self_sqrt hs0]
        _ ≤ 1 * (s - t) := mul_le_mul hs1 h1 (mul_nonneg hss hd0) zero_le_one
        _ = s - t := one_mul _
    have h3 : (s - t) * √t ≤ s - t := mul_le_of_le_one_right (by linarith) ht1
    nlinarith

/-- `r^{3/2} = r √r` is at most `1` in absolute value on the closed upper half-plane. -/
theorem abs_radius_mul_integratingFactor_le_one {c : ℝ} (hc : 0 ≤ c) {y : ℝ^2} (hy : 0 ≤ y 1) :
    |radius c y * integratingFactor c y| ≤ 1 := by
  have hr1 : radius c y ≤ 1 := by unfold radius; nlinarith [mul_nonneg hc hy]
  have h := abs_mul_sqrt_sub_le (s := radius c y) (t := 0) hr1 (by norm_num)
  unfold integratingFactor
  simp only [Real.sqrt_zero, mul_zero, sub_zero] at h
  by_cases hr : 0 ≤ radius c y
  · rw [abs_of_nonneg (mul_nonneg hr (Real.sqrt_nonneg _))]
    have : √(radius c y) ≤ 1 := Real.sqrt_le_one.mpr hr1
    nlinarith [Real.sqrt_nonneg (radius c y)]
  · rw [Real.sqrt_eq_zero'.mpr (le_of_not_ge hr)]; simp

/-- `r^{3/2}` is `2 C_l`-Lipschitz on the closed upper half-plane. -/
theorem abs_radius_mul_integratingFactor_sub_le {c : ℝ} (hc : 0 ≤ c) {y z : ℝ^2} (hy : 0 ≤ y 1)
    (hz : 0 ≤ z 1) :
    |radius c y * integratingFactor c y - radius c z * integratingFactor c z| ≤
      2 * c * ‖y - z‖ := by
  have h := abs_mul_sqrt_sub_le (s := radius c y) (t := radius c z)
    (by unfold radius; nlinarith [mul_nonneg hc hy])
    (by unfold radius; nlinarith [mul_nonneg hc hz])
  unfold integratingFactor
  refine h.trans ?_
  have hd : radius c y - radius c z = c * (z 1 - y 1) := by simp [radius]; ring
  rw [hd, abs_mul, abs_of_nonneg hc, mul_assoc]
  gcongr
  rw [abs_sub_comm]
  exact (abs_apply_le_norm (y - z) 1).trans_eq' (by simp)

/-- `|r^{3/2} - 1| ≤ 2 C_l y` on the closed upper half-plane. -/
theorem abs_radius_mul_integratingFactor_sub_one_le {c : ℝ} (hc : 0 ≤ c) {y : ℝ^2}
    (hy : 0 ≤ y 1) : |radius c y * integratingFactor c y - 1| ≤ 2 * c * y 1 := by
  have h := abs_mul_sqrt_sub_le (s := radius c y) (t := 1)
    (by unfold radius; nlinarith [mul_nonneg hc hy]) le_rfl
  unfold integratingFactor
  simp only [Real.sqrt_one, mul_one] at h
  refine h.trans (le_of_eq ?_)
  have hd : radius c y - 1 = -(c * y 1) := by simp [radius]
  rw [hd, abs_neg, abs_of_nonneg (by positivity)]; ring

/-! ### Proposition 6.9 with the weighted Hölder form of (6.36) -/

/-- **Part I, Proposition 6.9 with the weighted Hölder form (6.36) of `M`.** There are `ν < 1/32`
and `C` such that, whenever `C_l (1 + S) < ν`, `|Ω†(y)| (|y|⁻¹ + |y|^{1/16}) ≤ M` on the open upper
half-plane and `|⟨y⟩^{-p} Ω†(y) - ⟨z⟩^{-p} Ω†(z)| ≤ M |y - z|^α` on the closed upper half-plane
(`0 < α < 1`, `p ≥ 0`, `⟨y⟩ = 1 + |y|`), the corrected source `Z` of (6.34) satisfies
`‖Z φ₁‖_∞, ‖Z φ_{g,1}‖_∞, [Z ψ₁]_{C^{1/2}_{g₁}} ≤ C C_l S M` and `‖∇Z‖ ≤ C C_l M`. The constant does
not depend on the support size `S`; this is the form `X₁` sources satisfy (`p = 1/6`). -/
theorem exists_correctedSource_le_of_weighted {α p : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hp : 0 ≤ p) :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        (∀ y : ℝ^2, 0 < y 1 →
          |weightedVorticity c ω y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ)) ≤ M) →
        (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
          |(1 + ‖y‖) ^ (-p) * weightedVorticity c ω y -
            (1 + ‖z‖) ^ (-p) * weightedVorticity c ω z| ≤ M * ‖y - z‖ ^ α) →
        weightedNorm (correctedSource c φ) (decayWeight 0) ≤ ENNReal.ofReal (C * c * S * M) ∧
        weightedNorm (correctedSource c φ) (growWeight 0) ≤ ENNReal.ofReal (C * c * S * M) ∧
        weightedHolder 0 (correctedSource c φ) ≤ ENNReal.ofReal (C * c * S * M) ∧
        ∀ x : ℝ^2, 0 ≤ x 1 → ‖fderiv ℝ (correctedSource c φ) x‖ ≤ C * c * M := by
  obtain ⟨ν, C₀, hν, hν32, hC₀, h69⟩ := exists_correctedSource_le
  obtain ⟨K, hK, h659⟩ := IncompressibleFlow.exists_abs_hessian_le_of_weighted hα hα1
    (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (1 / 16 : ℝ) ≤ 1) hp
  refine ⟨ν, C₀ * (1 + 2 * K), hν, hν32, by positivity, fun c S M ω φ hS hcS hM hH ↦ ?_⟩
  have hM0 : 0 ≤ M := IncompressibleFlow.nonneg_of_weighted_le hM
  set M' := (1 + 2 * K) * M with hM'
  have hMM' : M ≤ M' := by rw [hM']; nlinarith
  have hodd : ∀ y : ℝ^2, 0 ≤ y 1 →
      weightedVorticity c ω (PDE.Common.coordinateReflection 0 y) = -weightedVorticity c ω y :=
    fun y hy ↦ weightedVorticity_coordinateReflection hS.odd hy
  have hdec := abs_weightedVorticity_le_of_weighted hS hM
  have hH2 : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |(1 + ‖y‖) ^ (-p) * weightedVorticity c ω y -
        (1 + ‖z‖) ^ (-p) * weightedVorticity c ω z| ≤ 2 * M * ‖y - z‖ ^ α := by
    intro y z hy hz
    have h0 : 0 ≤ ‖y - z‖ ^ α := by positivity
    nlinarith [hH y z hy hz]
  have hhess : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ ≤ cutoffRadius c 3 → ∀ i j : Fin 2,
      |(∂[i] (∂[j] (GreenFunction.halfSpaceGreenPotential (weightedVorticity c ω)))) y| ≤
        M' := by
    intro y hy _ i j
    rw [halfSpaceGreenPotential_weightedVorticity_eq_quadrantPotential hS]
    have h := h659 hodd hdec hH2 y hy j i
    have hw : (1 + ‖y‖) ^ (-(1 / 16 / 2) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
    calc |(∂[i] (∂[j] (GreenFunction.quadrantPotential (weightedVorticity c ω)))) y|
        ≤ K * (2 * M) * (1 + ‖y‖) ^ (-(1 / 16 / 2) : ℝ) := h
      _ ≤ K * (2 * M) * 1 := by gcongr
      _ ≤ M' := by rw [hM']; nlinarith
  have hMw : ∀ y : ℝ^2, 0 < y 1 →
      |weightedVorticity c ω y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ)) ≤ M' :=
    fun y hy ↦ (hM y hy).trans hMM'
  obtain ⟨h1, h2, h3, h4⟩ := h69 hS hcS hMw hhess
  have e1 : C₀ * c * S * M' = C₀ * (1 + 2 * K) * c * S * M := by rw [hM']; ring
  have e2 : C₀ * c * M' = C₀ * (1 + 2 * K) * c * M := by rw [hM']; ring
  refine ⟨?_, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [← e1]; exact h1
  · rw [← e1]; exact h2
  · rw [← e1]; exact h3
  · rw [← e2]; exact h4 x hx

/-! ### (6.42): the main source is close to the vorticity -/

/-- **Part I, (6.42), `i = 0`.** There are `ν < 1/32` and `C` such that, whenever `φ` is the
rescaled stream function of `ω` with support size `S` (`IsSupportedRescaledStream`),
`C_l (1 + S) < ν`, `‖ω‖_{X₁} ≤ M` and `|ω(y)| ≤ M |y|` on the open upper half-plane,
`‖Ω - ω‖_{X₁} ≤ C C_l S M` and `‖Ω‖_{X₁} ≤ C M` for the main source `Ω` of (6.40). -/
theorem exists_sourceNorm_mainSource_sub_le :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        sourceNorm ω ≤ ENNReal.ofReal M → (∀ y : ℝ^2, 0 < y 1 → |ω y| ≤ M * ‖y‖) →
        sourceNorm (fun x ↦ mainSource c ω φ x - ω x) ≤ ENNReal.ofReal (C * c * S * M) ∧
          sourceNorm (mainSource c ω φ) ≤ ENNReal.ofReal (C * M) := by
  obtain ⟨ν₁, C₀, hν₁, hν₁32, hC₀, h69⟩ :=
    exists_correctedSource_le_of_weighted (α := 1 / 2) (p := 1 / 6) (by norm_num) (by norm_num)
      (by norm_num)
  obtain ⟨C₁, hC₁, hW⟩ := exists_weighted
  set ν := min ν₁ (1 / 256) with hν
  set C := 56 + C₀ * (2 + 3 * C₁) with hC
  refine ⟨ν, C, lt_min hν₁ (by norm_num), (min_le_left _ _).trans_lt hν₁32, by positivity,
    fun c S M ω φ hS hcS hω hlin ↦ ?_⟩
  have hc := hS.scale_pos
  have hS1 := hS.one_le
  have hcS1 : c * (1 + S) < ν₁ := hcS.trans_le (min_le_left _ _)
  have hcS2 : c * (1 + S) < 1 / 256 := hcS.trans_le (min_le_right _ _)
  have hcSle : c * S ≤ 1 := by nlinarith
  have hM0 : 0 ≤ M := by
    have h := hlin (EuclideanSpace.single 1 1) (by simp)
    rw [PiLp.norm_single, norm_one, mul_one] at h
    exact (abs_nonneg _).trans h
  have hsrc : IsSource ω M := ⟨hM0, hS.continuous.continuousOn, hS.odd, hω⟩
  obtain ⟨hWd, hWh⟩ := hW hsrc
  -- the factor `r^{3/2}`
  set w := fun y : ℝ^2 ↦ radius c y * integratingFactor c y with hw
  have hw1 : ∀ y : ℝ^2, 0 ≤ y 1 → |w y| ≤ 1 := fun y hy ↦
    abs_radius_mul_integratingFactor_le_one hc.le hy
  have hΩ : ∀ y, weightedVorticity c ω y = ω y * w y := fun y ↦ rfl
  -- the weighted sup bound of `Ω†`
  have hsup : ∀ y : ℝ^2, 0 < y 1 →
      |weightedVorticity c ω y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ)) ≤ 2 * M := by
    intro y hy
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hy
    have hmin := hsrc.abs_le_min hy.le
    have hd : |ω y| ≤ M * ‖y‖ ^ (-(1 / 16) : ℝ) := hmin.trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hM0)
    have e1 : ‖y‖ ^ (-(1 / 16) : ℝ) * ‖y‖ ^ (1 / 16 : ℝ) = 1 := by
      rw [← Real.rpow_add hy0]; norm_num
    have e2 : ‖y‖ * ‖y‖ ^ (-1 : ℝ) = 1 := by
      rw [Real.rpow_neg_one, mul_inv_cancel₀ hy0.ne']
    have hwy := hw1 y hy.le
    have hpos1 : 0 ≤ ‖y‖ ^ (-1 : ℝ) := by positivity
    have hpos2 : 0 ≤ ‖y‖ ^ (1 / 16 : ℝ) := by positivity
    have ha : |ω y| * ‖y‖ ^ (-1 : ℝ) ≤ M := by
      calc |ω y| * ‖y‖ ^ (-1 : ℝ) ≤ M * ‖y‖ * ‖y‖ ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right (hlin y hy) hpos1
        _ = M := by rw [mul_assoc, e2, mul_one]
    have hb : |ω y| * ‖y‖ ^ (1 / 16 : ℝ) ≤ M := by
      calc |ω y| * ‖y‖ ^ (1 / 16 : ℝ) ≤ M * ‖y‖ ^ (-(1 / 16) : ℝ) * ‖y‖ ^ (1 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_right hd hpos2
        _ = M := by rw [mul_assoc, e1, mul_one]
    rw [hΩ, abs_mul]
    calc |ω y| * |w y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ))
        ≤ |ω y| * 1 * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ)) := by gcongr
      _ ≤ 2 * M := by linarith
  -- the weighted Hölder bound of `Ω†` with `p = 1/6`
  have hhol : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |(1 + ‖y‖) ^ (-(1 / 6) : ℝ) * weightedVorticity c ω y -
        (1 + ‖z‖) ^ (-(1 / 6) : ℝ) * weightedVorticity c ω z| ≤
        3 * C₁ * M * ‖y - z‖ ^ (1 / 2 : ℝ) := by
    intro y z hy hz
    set G := fun y : ℝ^2 ↦ (1 + ‖y‖) ^ (-(1 / 6) : ℝ) * ω y with hG
    have hGz : |G z| ≤ C₁ * M := by
      have hz' := hWd z hz
      have h1 : (1 + ‖z‖) ^ (-(1 / 6) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by norm_num)
      have h2 : (1 + ‖z‖) ^ (-(1 / 16) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by norm_num)
      have h0 : 0 ≤ (1 + ‖z‖) ^ (-(1 / 6) : ℝ) := by positivity
      rw [hG, abs_mul, abs_of_nonneg h0]
      calc (1 + ‖z‖) ^ (-(1 / 6) : ℝ) * |ω z| ≤ 1 * (C₁ * M * 1) := by
            gcongr
            exact hz'.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = C₁ * M := by ring
    have hwd : |w y - w z| ≤ 2 * ‖y - z‖ ^ (1 / 2 : ℝ) := by
      have hl := abs_radius_mul_integratingFactor_sub_le hc.le hy hz
      have hc1 : c ≤ 1 := by nlinarith
      have hb : |w y - w z| ≤ 2 := by
        have := abs_sub (w y) (w z)
        linarith [hw1 y hy, hw1 z hz]
      rcases le_total ‖y - z‖ 1 with ht | ht
      · have hsq : ‖y - z‖ ≤ ‖y - z‖ ^ (1 / 2 : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (y - z)) ht
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this
        calc |w y - w z| ≤ 2 * c * ‖y - z‖ := hl
          _ ≤ 2 * 1 * ‖y - z‖ := by gcongr
          _ ≤ 2 * ‖y - z‖ ^ (1 / 2 : ℝ) := by linarith
      · have : 1 ≤ ‖y - z‖ ^ (1 / 2 : ℝ) := Real.one_le_rpow ht (by norm_num)
        linarith
    have heq : ∀ y, (1 + ‖y‖) ^ (-(1 / 6) : ℝ) * weightedVorticity c ω y = G y * w y :=
      fun y ↦ by rw [hΩ, hG]; ring
    rw [heq, heq]
    have hsplit : |G y * w y - G z * w z| ≤ |G y - G z| * |w y| + |G z| * |w y - w z| := by
      rw [show G y * w y - G z * w z = (G y - G z) * w y + G z * (w y - w z) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (G y - G z), abs_mul (G z)]
    have hGd := hWh y z hy hz
    have hs0 : 0 ≤ ‖y - z‖ ^ (1 / 2 : ℝ) := by positivity
    calc |G y * w y - G z * w z| ≤ |G y - G z| * |w y| + |G z| * |w y - w z| := hsplit
      _ ≤ C₁ * M * ‖y - z‖ ^ (1 / 2 : ℝ) * 1 + C₁ * M * (2 * ‖y - z‖ ^ (1 / 2 : ℝ)) := by
          gcongr
          · exact hw1 y hy
      _ = 3 * C₁ * M * ‖y - z‖ ^ (1 / 2 : ℝ) := by ring
  -- Proposition 6.9 for `Z`
  set MZ := (2 + 3 * C₁) * M with hMZ
  have hsupZ : ∀ y : ℝ^2, 0 < y 1 →
      |weightedVorticity c ω y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ)) ≤ MZ := fun y hy ↦
    (hsup y hy).trans (by rw [hMZ]; nlinarith)
  have hholZ : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |(1 + ‖y‖) ^ (-(1 / 6) : ℝ) * weightedVorticity c ω y -
        (1 + ‖z‖) ^ (-(1 / 6) : ℝ) * weightedVorticity c ω z| ≤ MZ * ‖y - z‖ ^ (1 / 2 : ℝ) := by
    intro y z hy hz
    have h0 : 0 ≤ ‖y - z‖ ^ (1 / 2 : ℝ) := by positivity
    refine (hhol y z hy hz).trans ?_
    rw [hMZ]; nlinarith
  obtain ⟨hZ1, hZ2, hZ3, -⟩ := h69 hS hcS1 hsupZ hholZ
  have hZ : sourceNorm (correctedSource c φ) ≤ ENNReal.ofReal (C₀ * c * S * MZ) :=
    max_le (max_le hZ1 hZ2) hZ3
  -- the product `ω (r^{3/2} - 1)`
  have hprod : sourceNorm (fun y ↦ ω y * (w y - 1)) ≤ ENNReal.ofReal (56 * c * S * M) := by
    have h := sourceNorm_mul_le (h := fun y ↦ w y - 1) (A := 2 * c * S) (Λ := 2 * c) hM0
      (by positivity) (by positivity) hω
      (fun y hy hy0 ↦ by
        have hyS : ‖y‖ < S := by
          by_contra h'
          exact hy0 (hS.support y hy.2.le (le_of_not_gt h'))
        have hy1 : y 1 ≤ S := (le_of_lt (lt_of_le_of_lt (le_abs_self _)
          ((abs_apply_le_norm y 1).trans_lt hyS)))
        exact (abs_radius_mul_integratingFactor_sub_one_le hc.le hy.2.le).trans
          (by nlinarith))
      (fun y hy z hz _ _ ↦ by
        rw [show w y - 1 - (w z - 1) = w y - w z by ring]
        exact abs_radius_mul_integratingFactor_sub_le hc.le hy.2.le hz.2.le)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsq : √(2 * c * S * (2 * c)) ≤ 2 * c * S := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [mul_pos hc hc]
    nlinarith
  -- assembling
  have hEq : EqOn (fun x ↦ mainSource c ω φ x - ω x)
      (fun x ↦ ω x * (w x - 1) - correctedSource c φ x) quadrant := by
    intro x hx
    have hSR : S ≤ cutoffRadius c 4 := (lt_cutoffRadius_of_mul_lt hc (by
      norm_num; nlinarith)).le
    simp only [mainSource]
    rw [localizedVorticity_eq hS hSR hx.2.le, hΩ]
    ring
  have hsub : sourceNorm (fun x ↦ mainSource c ω φ x - ω x) ≤
      ENNReal.ofReal (56 * c * S * M + C₀ * c * S * MZ) := by
    rw [sourceNorm_congr hEq]
    exact sourceNorm_sub_le (by positivity) (by positivity) hprod hZ
  have hfinal : 56 * c * S * M + C₀ * c * S * MZ = C * c * S * M := by
    rw [hMZ, hC]; ring
  rw [hfinal] at hsub
  refine ⟨hsub, ?_⟩
  have hEq2 : EqOn (mainSource c ω φ) (fun x ↦ ω x - -(mainSource c ω φ x - ω x)) quadrant :=
    fun x _ ↦ by ring
  have hneg : sourceNorm (fun x ↦ -(mainSource c ω φ x - ω x)) ≤
      ENNReal.ofReal (C * c * S * M) := by
    have h := sourceNorm_sub_le (f := fun _ ↦ 0) (g := fun x ↦ mainSource c ω φ x - ω x)
      le_rfl (by positivity) (by
        refine sourceNorm_le_ofReal (fun x _ ↦ by simp) (fun x _ ↦ by simp)
          (fun x _ z _ ↦ by simp)) hsub
    simpa using h
  rw [sourceNorm_congr hEq2]
  refine (sourceNorm_sub_le hM0 (by positivity) hω hneg).trans (ENNReal.ofReal_le_ofReal ?_)
  have hC0 : 0 ≤ C := by positivity
  have hC2 : 2 ≤ C := by rw [hC]; nlinarith
  have hcS' : c * S ≤ 1 / 2 := by nlinarith
  have h1 : C * c * S * M ≤ C * (1 / 2) * M := by
    calc C * c * S * M = C * (c * S) * M := by ring
      _ ≤ C * (1 / 2) * M := by gcongr
  nlinarith

/-- **The main source is an `X₁` source** with `‖Ω‖_{X₁} ≤ C M` and `‖Ω - ω‖_{X₁} ≤ C C_l S M`,
under the hypotheses of `exists_sourceNorm_mainSource_sub_le`. -/
theorem exists_isSource_mainSource :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        sourceNorm ω ≤ ENNReal.ofReal M → (∀ y : ℝ^2, 0 < y 1 → |ω y| ≤ M * ‖y‖) →
        IsSource (mainSource c ω φ) (C * M) ∧
          sourceNorm (fun x ↦ mainSource c ω φ x - ω x) ≤ ENNReal.ofReal (C * c * S * M) := by
  obtain ⟨ν, C, hν, hν32, hC, h⟩ := exists_sourceNorm_mainSource_sub_le
  refine ⟨ν, C, hν, hν32, hC, fun c S M ω φ hS hcS hω hlin ↦ ?_⟩
  have hM0 : 0 ≤ M := by
    have h1 := hlin (EuclideanSpace.single 1 1) (by simp)
    rw [PiLp.norm_single, norm_one, mul_one] at h1
    exact (abs_nonneg _).trans h1
  obtain ⟨h1, h2⟩ := h hS hcS hω hlin
  exact ⟨⟨by positivity, (continuous_mainSource hS).continuousOn,
    fun y hy ↦ mainSource_coordinateReflection hS hy, h2⟩, h1⟩

end Euler.BoundaryBlowup
