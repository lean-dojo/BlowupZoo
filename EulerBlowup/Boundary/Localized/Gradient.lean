/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Localized.Gradient.Commutator
public import PDE.Fluid.Incompressible.HalfPlane.WeightedStreamBounds
import PDE.FDeriv.Calculus
import PDE.Analysis.MeasureTheory.Integral.PlanarRadialPower
import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.GradientBounds
import PDE.FDeriv.Reflection.Coordinate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PDE.FDeriv.PartialDeriv.Energy

/-!
# The gradient of the weighted stream function (Part I, Proposition 6.6)

## Motivation

The stream function of the cylinder solves an elliptic equation with variable coefficients. Is
its gradient near the wall bounded by the weighted sup norm of the vorticity, as in the
half-plane, and how small is it away from the support of the vorticity? (step 2 of the Euler
outline, the elliptic estimates; question `bb-euler`)

## The idea

Chen and Hou, Part I, Proposition 6.6: for `α > 0` and `0 < β < 1` there is `ν₁ < 1/32` such
that if `C_l (1 + S) < ν₁`, the weighted stream function `φ† = φ r^{1/2}` of (6.16) satisfies

`max_{|x| ≤ 2R₂} |∇φ†| (|x|^{-1} + |x|^{-1+β}) ≲ ‖Ω† (|x|^{-α} + |x|^β)‖_∞`,

and, away from the support, the improved estimate (6.25)

`|∇φ†(x)| ≲ ‖Ω† (|x|^{-α} + |x|^β)‖_∞ (S^{3-β}/|x|² + |x|^{1-β} (C_l S)^{2-β})`
for `8S ≤ |x| ≤ R₁/2`.

Here the first estimate is stated in the equivalent form
`|∇φ†(x)| ≤ C M min(|x|, |x|^{1-β})` (`exists_norm_fderiv_weightedStream_le`), with `M` any bound
of `|Ω†(y)| (|y|^{-α} + |y|^β)` on the open upper half-plane; for `x ≠ 0`,
`(|x|^{-1} + |x|^{-1+β})⁻¹` and `min(|x|, |x|^{1-β})` agree up to the factor `2`, and at the origin
the form with `min` also says `∇φ†(0) = 0`.

The proof is the paper's: on the closed upper half-disc of radius `2R₂`,
`∇φ† = ∇G[χ₁ Ω†] - ∇G[Z₁,₁] - ∇G[Z₂,₁]` ((6.26), `fderiv_weightedStream_eq`). The first term is
bounded by Lemma 6.5 (6.23a); the commutator term by the integration by parts of
`exists_norm_fderiv_greenPotential_commutatorSource_le` ((6.29)); the potential term
`Z₂,₁ = (a C_l²/r²) φ† χ₁` by Lemma 6.5 again, after bounding its weighted norm by
`(C_l S)^{2-β} (B + M)` ((6.28)), using the bound `B` for `∇φ†` near the support and Lemma 6.4
away from it. This gives `B ≤ C (M + (C_l S)^{2-β} B)` ((6.27)), which closes by absorption for
small `C_l S` from the a priori finiteness of `B` (`φ†` is `C²` and `∇φ†(0) = 0`). For the
improved estimate the first term is bounded by grouping the four images of `y` with `|y|` small
against `|x|` (`IncompressibleFlow.abs_integral_mul_le_of_near`).

## Main results

* `exists_norm_fderiv_weightedStream_le`: Proposition 6.6 and (6.25). For `α > 0` and
  `0 < β < 1` there are `ν < 1/32` and `C` such that for **all** supported rescaled streams with
  `C_l (1 + S) < ν` and `|Ω†(y)| (|y|^{-α} + |y|^β) ≤ M` on the open upper half-plane,
  `|∇φ†(x)| ≤ C M min(|x|, |x|^{1-β})` on the closed upper half-disc of radius `2R₂`, and
  `|∇φ†(x)| ≤ C M (S^{3-β}/|x|² + |x|^{1-β} (C_l S)^{2-β})` for `8S ≤ |x| ≤ R₁/2`.
* `abs_mixedDeriv_weightedStream_zero_le`: a gradient bound `|∇φ†| ≤ B min(|z|, |z|^{1-β})` on
  a half-disc at the origin gives `|∂₀∂₁φ†(0)| ≤ B` (all rescaled streams).
* `fderiv_weightedStream_zero`: `∇φ†(0) = 0` for every rescaled stream.
* `exists_norm_fderiv_weightedStream_le_mul_norm`: the a priori bound `‖∇φ†(x)‖ ≤ L |x|` on a
  closed disc of radius `ρ < 1/C_l`, with a constant `L` that depends on the stream.
* `abs_potentialSource_mul_le` ((6.28)): the weighted norm of `Z₂,₁` is at most
  `(18 + 288π (1 + 1/β)) (C_l S)^{2-β} (B + M)` under the gradient bound with the constant `B`.
* `norm_fderiv_greenPotential_localizedVorticity_le_near`: for `|x| ≥ 2S`,
  `|∇G[χ₁ Ω†](x)| ≤ 8 M S^{3-β}/|x|²`.
* `rpow_mul_one_add_abs_log_le`: `t^β (1 + |log t|) ≤ 1 + 1/β` on `(0, 1]`.
* `rpow_mul_one_add_abs_log_le_of_le`: `u^{31/16} (1 + |log t|) ≤ 17` for `0 < u ≤ t ≤ 1`.

## Relations

The localized quantities, the identity (6.26) (`fderiv_weightedStream_eq`) and the integrated
bound `abs_weightedStream_le_of_norm_fderiv_le` (`|φ†| ≤ B min(|x|², |x|^{2-β})`) are in
`Localized/Setting.lean`. The commutator term (6.29) is
`exists_norm_fderiv_greenPotential_commutatorSource_le` (`Localized/Gradient/Commutator.lean`).
Lemma 6.5 (6.23a) for the gradient of a Green potential
(`IncompressibleFlow.exists_norm_fderiv_greenPotential_le`) is in PDEAtlas.

`Localized/Hessian.lean` (Proposition 6.7), `Localized/Expansion.lean` (Proposition 6.8) and
`Localized/Correction.lean` (Proposition 6.9) use the gradient bound, and
`Localized/Correction.lean` also uses `abs_mixedDeriv_weightedStream_zero_le`.

## What stays open

Nothing in this module. The threshold `ν` and the constant `C` depend on `α` and `β` and are
not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Proposition 6.6, (6.24)-(6.29).
-/

@[expose] public noncomputable section

open PDE (laplacian)
open Set Filter Metric MeasureTheory GreenFunction SobolevSpace PotentialTheory.Planar
open scoped Topology

open PDE (coordinateLine hasDerivAt_coordinateLine)

open PDE (norm_partialDeriv_le_norm_fderiv)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

local notation "𝐑" => PDE.Common.coordinateReflection

variable {c : ℝ}

/-! ### The weighted stream at the origin -/

/-- **`∇φ†(0) = 0`**: the tangential derivative vanishes by the wall condition and the normal
derivative by the oddness in `x`, which forces `φ† = 0` on the half-axis `x = 0`, `y ≥ 0`. -/
theorem fderiv_weightedStream_zero (hc : 0 < c) {ω φ : ℝ^2 → ℝ}
    (hφ : IsRescaledStream c ω φ) : fderiv ℝ (weightedStream c φ) 0 = 0 := by
  have hdiff : DifferentiableAt ℝ (weightedStream c φ) 0 :=
    (contDiffAt_weightedStream hc hφ.contDiff (by simp [hc])).differentiableAt (by norm_num)
  have h0 : (∂[(0 : Fin 2)] (weightedStream c φ)) 0 = 0 := by
    have hzero : PDE.Common.VanishesOnCoordinateHyperplane (1 : Fin 2) (weightedStream c φ) :=
      fun y hy ↦ by simp [weightedStream, hφ.boundary y (Or.inl hy)]
    exact PDE.Common.VanishesOnCoordinateHyperplane.partialDeriv_eq_zero_of_ne (by decide) hzero
      (by simp [PDE.Common.coordinateHyperplane]) hdiff
  have h1 : (∂[(1 : Fin 2)] (weightedStream c φ)) 0 = 0 := by
    set g : ℝ → ℝ := weightedStream c φ ∘ coordinateLine 1 0 with hg
    have hline : ∀ t : ℝ, coordinateLine 1 (0 : ℝ^2) t = t • EuclideanSpace.single 1 1 := by
      intro t; simp [coordinateLine]
    have hd : HasDerivAt g ((∂[(1 : Fin 2)] (weightedStream c φ)) 0) 0 := by
      have hl0 : coordinateLine 1 (0 : ℝ^2) 0 = 0 := by simp [hline]
      have hd' : HasFDerivAt (weightedStream c φ) (fderiv ℝ (weightedStream c φ) 0)
          (coordinateLine 1 (0 : ℝ^2) 0) := by rw [hl0]; exact hdiff.hasFDerivAt
      exact hd'.comp_hasDerivAt (0 : ℝ) (hasDerivAt_coordinateLine 1 (0 : ℝ^2) 0)
    have hzero : ∀ t : ℝ, 0 ≤ t → g t = 0 := by
      intro t ht
      have hy : (t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : ℝ^2) 1 = t := by simp
      have hfix : 𝐑 0 (t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
          t • EuclideanSpace.single 1 1 :=
        (PDE.Common.coordinateReflection_eq_self_iff 0 _).mpr (by
          simp [PDE.Common.coordinateHyperplane])
      have hodd := weightedStream_coordinateReflection hφ
        (x := t • EuclideanSpace.single 1 1) (by rw [hy]; exact ht)
      rw [hfix] at hodd
      simp only [g, Function.comp, hline]
      linarith
    have hlim := hd.tendsto_slope_zero_right
    have hev : (fun t : ℝ ↦ t⁻¹ • (g (0 + t) - g 0)) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [zero_add, hzero t (le_of_lt ht), hzero 0 le_rfl, sub_zero, smul_zero]
    exact tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  have hn : ‖fderiv ℝ (weightedStream c φ) 0‖ ≤ 0 := by
    have := PDE.norm_fderiv_le_sum_norm_partialDeriv (weightedStream c φ) 0
    rw [Fin.sum_univ_two, h0, h1, norm_zero, add_zero] at this
    exact this
  exact norm_le_zero_iff.mp hn

/-- **A priori bound.** On a closed disc of radius `ρ < 1/C_l`, `‖∇φ†(x)‖ ≤ L |x|` for some `L`,
since `φ†` is `C²` there and `∇φ†(0) = 0`. -/
theorem exists_norm_fderiv_weightedStream_le_mul_norm (hc : 0 < c) {ω φ : ℝ^2 → ℝ}
    (hφ : IsRescaledStream c ω φ) {ρ : ℝ} (hρ : ρ < 1 / c) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ^2, ‖x‖ ≤ ρ → ‖fderiv ℝ (weightedStream c φ) x‖ ≤ L * ‖x‖ := by
  have hw := contDiffOn_weightedStream hc hφ.contDiff
  have hD : ContDiffOn ℝ 1 (fderiv ℝ (weightedStream c φ)) (ball (0 : ℝ^2) (1 / c)) :=
    hw.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hDD : ContinuousOn (fderiv ℝ (fderiv ℝ (weightedStream c φ))) (ball (0 : ℝ^2) (1 / c)) :=
    hD.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hK : closedBall (0 : ℝ^2) ρ ⊆ ball (0 : ℝ^2) (1 / c) := closedBall_subset_ball hρ
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ^2) ρ).exists_bound_of_continuousOn
    (E := ℝ^2 →L[ℝ] ℝ^2 →L[ℝ] ℝ) (hDD.mono hK)
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
  by_cases hρ0 : 0 ≤ ρ
  · have h0 : (0 : ℝ^2) ∈ closedBall (0 : ℝ^2) ρ := mem_closedBall_self hρ0
    have hxK : x ∈ closedBall (0 : ℝ^2) ρ := by simpa using hx
    have h := (convex_closedBall (0 : ℝ^2) ρ).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ (weightedStream c φ)) (C := max C 0)
      (fun y hy ↦ (hD.differentiableOn one_ne_zero y (hK hy)).differentiableAt
        (isOpen_ball.mem_nhds (hK hy))) (fun y hy ↦ (hC y hy).trans (le_max_left _ _)) h0 hxK
    rwa [fderiv_weightedStream_zero hc hφ, sub_zero, sub_zero] at h
  · exact absurd ((norm_nonneg x).trans hx) hρ0

/-- On `0 ≤ t ≤ ρ`, `t ≤ max(1, ρ) min(t, t^{1-β})` for `0 ≤ β ≤ 1`. -/
private theorem le_max_mul_min_rpow {t ρ β : ℝ} (ht : 0 ≤ t) (htρ : t ≤ ρ) (hβ : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    t ≤ max 1 ρ * min t (t ^ (1 - β)) := by
  rcases le_total t 1 with h1 | h1
  · have hm : min t (t ^ (1 - β)) = t :=
      min_eq_left (Real.self_le_rpow_of_le_one ht h1 (by linarith))
    rw [hm]
    nlinarith [le_max_left 1 ρ]
  · have hle : t ^ (1 - β) ≤ t := by
      calc t ^ (1 - β) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
        _ = t := Real.rpow_one t
    have hm : min t (t ^ (1 - β)) = t ^ (1 - β) := min_eq_right hle
    have h1' : 1 ≤ t ^ (1 - β) := Real.one_le_rpow h1 (by linarith)
    rw [hm]
    calc t ≤ max 1 ρ := htρ.trans (le_max_right _ _)
      _ = max 1 ρ * 1 := (mul_one _).symm
      _ ≤ max 1 ρ * t ^ (1 - β) := by gcongr

/-- **The mixed derivative at the origin.** If `‖∇φ†(z)‖ ≤ B min(|z|, |z|^{1-β})` on the closed
upper half-disc of radius `ρ > 0`, then `|∂₀∂₁φ†(0)| ≤ B`. -/
theorem abs_mixedDeriv_weightedStream_zero_le (hc : 0 < c) {ω φ : ℝ^2 → ℝ}
    (hφ : IsRescaledStream c ω φ) {β B ρ : ℝ} (hρ : 0 < ρ)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ ρ →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β))) :
    |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0| ≤ B := by
  have hline : ∀ t : ℝ, coordinateLine 0 (0 : ℝ^2) t = t • EuclideanSpace.single 0 1 := by
    intro t; simp [coordinateLine]
  have hnorm : ∀ t : ℝ, ‖(t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : ℝ^2)‖ = |t| := by
    intro t; rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  have hy1 : ∀ t : ℝ, (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : ℝ^2) 1 = 0 := by
    intro t; simp
  have hB : 0 ≤ B := by
    have h := hgrad (ρ • EuclideanSpace.single 0 1) (by rw [hy1]) (by rw [hnorm, abs_of_pos hρ])
    rw [hnorm, abs_of_pos hρ] at h
    have hm : 0 < min ρ (ρ ^ (1 - β)) := lt_min hρ (Real.rpow_pos_of_pos hρ _)
    by_contra hneg
    have : B * min ρ (ρ ^ (1 - β)) < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) hm
    linarith [norm_nonneg (fderiv ℝ (weightedStream c φ) (ρ • EuclideanSpace.single 0 1))]
  have hC2 : ContDiffAt ℝ 2 (weightedStream c φ) 0 :=
    contDiffAt_weightedStream hc hφ.contDiff (by simp [hc])
  have hdiff : DifferentiableAt ℝ (∂[(1 : Fin 2)] (weightedStream c φ)) 0 :=
    (hC2.partialDeriv 1 (k := 1) (by norm_num)).differentiableAt (by norm_num)
  -- `g(t) = ∂₁φ†(t, 0)` has `g(0) = 0` and `g'(0) = ∂₀∂₁φ†(0)`; the gradient bound on the wall
  -- gives `|g(t)| ≤ B t`, and the difference quotient passes to the limit
  set g : ℝ → ℝ := (∂[(1 : Fin 2)] (weightedStream c φ)) ∘ coordinateLine 0 0 with hg
  have hd : HasDerivAt g ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0) 0 := by
    have hl0 : coordinateLine 0 (0 : ℝ^2) 0 = 0 := by simp [hline]
    have hd' : HasFDerivAt (∂[(1 : Fin 2)] (weightedStream c φ))
        (fderiv ℝ (∂[(1 : Fin 2)] (weightedStream c φ)) 0) (coordinateLine 0 (0 : ℝ^2) 0) := by
      rw [hl0]; exact hdiff.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℝ) (hasDerivAt_coordinateLine 0 (0 : ℝ^2) 0)
  have hg0 : g 0 = 0 := by
    simp only [g, Function.comp, hline, zero_smul]
    change fderiv ℝ (weightedStream c φ) 0 (EuclideanSpace.single 1 1) = 0
    rw [fderiv_weightedStream_zero hc hφ]; rfl
  have hlim := (hd.tendsto_slope_zero_right).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hρ] with t ht
  rw [zero_add, hg0, sub_zero, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht.1]
  have hgt : |g t| ≤ B * t := by
    simp only [g, Function.comp, hline]
    have h1 := norm_partialDeriv_le_norm_fderiv (1 : Fin 2) (weightedStream c φ)
      (t • EuclideanSpace.single 0 1)
    have h2 := hgrad (t • EuclideanSpace.single 0 1) (by rw [hy1])
      (by rw [hnorm, abs_of_pos ht.1]; exact ht.2.le)
    rw [hnorm, abs_of_pos ht.1] at h2
    rw [← Real.norm_eq_abs]
    calc _ ≤ _ := h1
      _ ≤ B * min t (t ^ (1 - β)) := h2
      _ ≤ B * t := mul_le_mul_of_nonneg_left (min_le_left _ _) hB
  rw [inv_mul_le_iff₀ ht.1]
  linarith

/-! ### Elementary inequalities -/

/-- `t^β (1 + |log t|) ≤ 1 + 1/β` on `(0, 1]`. -/
theorem rpow_mul_one_add_abs_log_le {t β : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hβ : 0 < β) :
    t ^ β * (1 + |Real.log t|) ≤ 1 + 1 / β := by
  have h1 : t ^ β ≤ 1 := Real.rpow_le_one ht.le ht1 hβ.le
  have h2 := Real.abs_log_mul_self_rpow_lt t β ht ht1 hβ
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht β)] at h2
  nlinarith

/-- For `0 < u ≤ t ≤ 1`, `u^{31/16} (1 + |log t|) ≤ 17`. -/
theorem rpow_mul_one_add_abs_log_le_of_le {u t : ℝ} (hu : 0 < u) (hut : u ≤ t)
    (ht1 : t ≤ 1) : u ^ (31 / 16 : ℝ) * (1 + |Real.log t|) ≤ 17 := by
  have hu1 : u ≤ 1 := hut.trans ht1
  have hlog : |Real.log t| ≤ |Real.log u| := by
    have h1 : Real.log u ≤ Real.log t := Real.log_le_log hu hut
    have h2 : Real.log t ≤ 0 := Real.log_nonpos (hu.le.trans hut) ht1
    rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
    linarith
  have hpow : u ^ (31 / 16 : ℝ) ≤ u ^ (1 / 16 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num)
  calc u ^ (31 / 16 : ℝ) * (1 + |Real.log t|) ≤ u ^ (1 / 16 : ℝ) * (1 + |Real.log u|) := by
        apply mul_le_mul hpow (by linarith) (by positivity) (by positivity)
    _ ≤ 17 := (rpow_mul_one_add_abs_log_le hu hu1 (by norm_num)).trans (by norm_num)

/-- `C_l² S^{2-β} = (C_l S)^{2-β} C_l^β`. -/
private theorem sq_mul_rpow_eq {S β : ℝ} (hc : 0 < c) (hS : 0 < S) :
    c ^ 2 * S ^ (2 - β) = (c * S) ^ (2 - β) * c ^ β := by
  rw [Real.mul_rpow hc.le hS.le]
  have : c ^ (2 - β) * c ^ β = c ^ 2 := by
    rw [← Real.rpow_add hc, show (2 - β) + β = ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [← this]
  ring

/-- `C_l^β t ≤ min(t, t^{1-β})` when `C_l ≤ 1` and `C_l t ≤ 1`. -/
private theorem rpow_mul_le_min_rpow {t β : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (ht : 0 ≤ t)
    (hct : c * t ≤ 1) (hβ : 0 ≤ β) : c ^ β * t ≤ min t (t ^ (1 - β)) := by
  have hcβ : c ^ β ≤ 1 := Real.rpow_le_one hc.le hc1 hβ
  refine le_min (mul_le_of_le_one_left ht hcβ) ?_
  rcases eq_or_lt_of_le ht with h0 | hpos
  · rw [← h0, mul_zero]; exact Real.rpow_nonneg le_rfl _
  · have ht' : t = t ^ β * t ^ (1 - β) := by
      rw [← Real.rpow_add hpos, show β + (1 - β) = 1 by ring, Real.rpow_one]
    have hct' : (c * t) ^ β ≤ 1 := Real.rpow_le_one (by positivity) hct hβ
    calc c ^ β * t = (c * t) ^ β * t ^ (1 - β) := by
          rw [Real.mul_rpow hc.le ht]; nth_rewrite 1 [ht']; ring
      _ ≤ 1 * t ^ (1 - β) := by gcongr
      _ = t ^ (1 - β) := one_mul _

/-! ### The potential source -/

/-- **The weighted norm of `Z₂,₁` (6.28).** Given the gradient bound
`‖∇φ†(z)‖ ≤ B min(|z|, |z|^{1-β})` on the closed upper half-disc of radius `2R₂`, on the open
upper half-plane `|Z₂,₁(y)| (|y|^{-1} + |y|^β) ≤ (18 + 288π (1 + 1/β)) (C_l S)^{2-β} (B + M)`:
near the support by the integrated gradient bound, beyond `2S` by Lemma 6.4. -/
theorem abs_potentialSource_mul_le {S α β M B : ℝ} {ω φ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S ω φ) (hν : c * (1 + S) < (4 ^ 6)⁻¹) (hα : 0 ≤ α)
    (hβ : 0 < β) (hβ1 : β < 1)
    (hM : ∀ y : ℝ^2, 0 < y 1 → |weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M)
    (hB : 0 ≤ B)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β)))
    {y : ℝ^2} (hy : 0 < y 1) :
    |potentialSource c 1 φ y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ β) ≤
      (18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) * (B + M) := by
  have hc := hS.scale_pos
  have hS1 := hS.one_le
  have hS0 : 0 < S := by linarith
  have hM0 : 0 ≤ M := IncompressibleFlow.nonneg_of_weighted_le hM
  have h46 : ((4 : ℝ) ^ 6)⁻¹ = 1 / 4096 := by norm_num
  have hcS : c * S < 1 / 4096 := by rw [h46] at hν; nlinarith
  have hcSpos : 0 < c * S := by positivity
  have hpos : 0 < ‖y‖ := by
    have : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
    rw [abs_of_pos hy] at this; linarith
  have hK0 : 0 ≤ 18 + 288 * Real.pi * (1 + 1 / β) := by positivity
  have hcSβ : 0 ≤ (c * S) ^ (2 - β) := Real.rpow_nonneg hcSpos.le _
  have hw0 : 0 ≤ ‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ β := by positivity
  have h2R1 := two_mul_cutoffRadius_one hc
  by_cases hfar : 2 * cutoffRadius c 1 ≤ ‖y‖
  · rw [potentialSource_eq_zero hc φ hfar, abs_zero, zero_mul]
    positivity
  have hyR : ‖y‖ < 1 / (2 * c) := by rw [← h2R1]; exact not_le.mp hfar
  -- `|Z₂,₁| ≤ 3 C_l² |φ†|` where `r ≥ 1/2`
  have hy1 : y 1 ≤ ‖y‖ := by
    have : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
    linarith [le_abs_self (y 1)]
  have hr : 1 / 2 ≤ radius c y := by
    have : c * y 1 ≤ c * (1 / (2 * c)) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    rw [show c * (1 / (2 * c)) = 1 / 2 by field_simp] at this
    unfold radius; linarith
  have hZ : |potentialSource c 1 φ y| ≤ 3 * c ^ 2 * |weightedStream c φ y| := by
    unfold potentialSource
    have hr2 : 0 < radius c y ^ 2 := by positivity
    have hq : c ^ 2 / radius c y ^ 2 ≤ 4 * c ^ 2 := by
      have hr' : 1 / 4 ≤ radius c y ^ 2 := by nlinarith
      rw [div_le_iff₀ hr2]
      nlinarith [mul_le_mul_of_nonneg_left hr' (sq_nonneg c)]
    rw [abs_mul, abs_mul, abs_of_nonneg (localCutoff_nonneg c 1 y),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4 * c ^ 2 / radius c y ^ 2)]
    have hχ := localCutoff_le_one c 1 y
    calc 3 / 4 * c ^ 2 / radius c y ^ 2 * |weightedStream c φ y| * localCutoff c 1 y
        ≤ 3 / 4 * c ^ 2 / radius c y ^ 2 * |weightedStream c φ y| * 1 := by
          gcongr
      _ = 3 / 4 * (c ^ 2 / radius c y ^ 2) * |weightedStream c φ y| := by ring
      _ ≤ 3 / 4 * (4 * c ^ 2) * |weightedStream c φ y| := by gcongr
      _ = 3 * c ^ 2 * |weightedStream c φ y| := by ring
  by_cases hnear : ‖y‖ ≤ 2 * S
  · -- near the support: the integrated gradient bound
    have hSR2 : S < cutoffRadius c 2 :=
      lt_cutoffRadius_of_mul_lt hc (by norm_num; linarith)
    have hR2 : 2 * cutoffRadius c 2 < 1 / c := by
      unfold cutoffRadius
      rw [show (2 : ℝ) * (4 ^ 2 * c)⁻¹ = 1 / (8 * c) by field_simp; norm_num,
        div_lt_div_iff₀ (by positivity) hc]
      linarith
    have hφ := abs_weightedStream_le_of_norm_fderiv_le hc hS.stream hβ1.le hB hR2 hgrad hy.le
      (by linarith)
    have hmin : min (‖y‖ ^ 2) (‖y‖ ^ (2 - β)) * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ β) ≤
        ‖y‖ + ‖y‖ ^ 2 := by
      have e1 : ‖y‖ ^ 2 * ‖y‖ ^ (-1 : ℝ) = ‖y‖ := by
        rw [Real.rpow_neg_one]; field_simp
      have e2 : ‖y‖ ^ (2 - β) * ‖y‖ ^ β = ‖y‖ ^ 2 := by
        rw [← Real.rpow_add hpos, show (2 - β) + β = ((2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      have ha : 0 ≤ ‖y‖ ^ (-1 : ℝ) := by positivity
      have hb : 0 ≤ ‖y‖ ^ β := by positivity
      calc min (‖y‖ ^ 2) (‖y‖ ^ (2 - β)) * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ β)
          = min (‖y‖ ^ 2) (‖y‖ ^ (2 - β)) * ‖y‖ ^ (-1 : ℝ) +
            min (‖y‖ ^ 2) (‖y‖ ^ (2 - β)) * ‖y‖ ^ β := by ring
        _ ≤ ‖y‖ ^ 2 * ‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (2 - β) * ‖y‖ ^ β := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
        _ = ‖y‖ + ‖y‖ ^ 2 := by rw [e1, e2]
    have hsq : (c * S) ^ 2 ≤ (c * S) ^ (2 - β) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hcSpos (by linarith) (by push_cast; linarith)
    calc |potentialSource c 1 φ y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ β)
        ≤ 3 * c ^ 2 * (B * min (‖y‖ ^ 2) (‖y‖ ^ (2 - β))) * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ β) := by
          gcongr
          exact hZ.trans (by gcongr)
      _ = 3 * c ^ 2 * B * (min (‖y‖ ^ 2) (‖y‖ ^ (2 - β)) * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ β)) := by
          ring
      _ ≤ 3 * c ^ 2 * B * (‖y‖ + ‖y‖ ^ 2) := by gcongr
      _ ≤ 3 * c ^ 2 * B * (2 * S + (2 * S) ^ 2) := by gcongr
      _ ≤ 18 * B * (c * S) ^ 2 := by
          have hSS : c ^ 2 * B * S ≤ c ^ 2 * B * S ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          have : 3 * c ^ 2 * B * (2 * S + (2 * S) ^ 2) = 6 * (c ^ 2 * B * S) +
              12 * (c ^ 2 * B * S ^ 2) := by ring
          rw [this, mul_pow]
          linarith
      _ ≤ 18 * B * (c * S) ^ (2 - β) := by gcongr
      _ ≤ (18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) * (B + M) := by
          have : 0 ≤ 288 * Real.pi * (1 + 1 / β) := by positivity
          nlinarith [mul_nonneg hcSβ hB, mul_nonneg hcSβ hM0,
            mul_nonneg (mul_nonneg this hcSβ) hB, mul_nonneg (mul_nonneg this hcSβ) hM0]
  · -- beyond `2S`: Lemma 6.4
    have hfar' := abs_weightedStream_le_far hS (by linarith : c * S < 1 / 4) hα hβ hβ1 hM hy.le
      (not_le.mp hnear) hyR.le
    have hy2 : 1 ≤ ‖y‖ := by linarith [not_le.mp hnear]
    have hw : ‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ β ≤ 2 * ‖y‖ ^ β := by
      have h1 : ‖y‖ ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy2 (by norm_num)
      have h2 : 1 ≤ ‖y‖ ^ β := Real.one_le_rpow hy2 hβ.le
      linarith
    have ht : 0 < c * ‖y‖ := by positivity
    have ht1 : c * ‖y‖ ≤ 1 := by
      have : c * ‖y‖ ≤ c * (1 / (2 * c)) := mul_le_mul_of_nonneg_left hyR.le hc.le
      rw [show c * (1 / (2 * c)) = 1 / 2 by field_simp] at this
      linarith
    have hlog := rpow_mul_one_add_abs_log_le ht ht1 hβ
    have hsplit : c ^ 2 * ‖y‖ ^ β * S ^ (2 - β) = (c * S) ^ (2 - β) * (c * ‖y‖) ^ β := by
      rw [Real.mul_rpow hc.le (norm_nonneg y), mul_comm (c ^ 2) _, mul_assoc,
        sq_mul_rpow_eq hc hS0]
      ring
    have hL : 0 ≤ 1 + |Real.log (c * ‖y‖)| := by positivity
    have hSβ : 0 ≤ S ^ (2 - β) := Real.rpow_nonneg hS0.le _
    calc |potentialSource c 1 φ y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ β)
        ≤ 3 * c ^ 2 * (48 * Real.pi * M * (1 + |Real.log (c * ‖y‖)|) * S ^ (2 - β)) *
            (2 * ‖y‖ ^ β) := by
          gcongr
          exact hZ.trans (by gcongr)
      _ = 288 * Real.pi * M * ((c ^ 2 * ‖y‖ ^ β * S ^ (2 - β)) *
            (1 + |Real.log (c * ‖y‖)|)) := by ring
      _ = 288 * Real.pi * M * (c * S) ^ (2 - β) *
            ((c * ‖y‖) ^ β * (1 + |Real.log (c * ‖y‖)|)) := by rw [hsplit]; ring
      _ ≤ 288 * Real.pi * M * (c * S) ^ (2 - β) * (1 + 1 / β) := by gcongr
      _ ≤ (18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) * (B + M) := by
          have : 0 ≤ 288 * Real.pi * (1 + 1 / β) := by positivity
          nlinarith [mul_nonneg hcSβ hB, mul_nonneg hcSβ hM0,
            mul_nonneg (mul_nonneg this hcSβ) hB, mul_nonneg (mul_nonneg this hcSβ) hM0]

/-! ### The vorticity term away from the support -/

/-- **The near-field bound in the improved estimate (6.25).** For `|x| ≥ 2S`, grouping the four
images of each point `y` of the support (`|y| < S ≤ |x|/2`) gives
`|∇G[χ₁ Ω†](x)| ≤ 8 M S^{3-β} / |x|²`. -/
theorem norm_fderiv_greenPotential_localizedVorticity_le_near {S α β M : ℝ}
    {ω φ : ℝ^2 → ℝ} (hS : IsSupportedRescaledStream c S ω φ) (hβ1 : β < 1)
    (hM : ∀ y : ℝ^2, 0 < y 1 → |weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M)
    {x : ℝ^2} (hx : 2 * S ≤ ‖x‖) :
    ‖fderiv ℝ (halfSpaceGreenPotential fun y ↦ localCutoff c 1 y * weightedVorticity c ω y) x‖ ≤
      8 * M * S ^ (3 - β) / ‖x‖ ^ 2 := by
  have hc := hS.scale_pos
  have hS0 : 0 < S := by linarith [hS.one_le]
  have hM0 : 0 ≤ M := IncompressibleFlow.nonneg_of_weighted_le hM
  have hpi := Real.pi_pos
  have hxpos : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
  set f : ℝ^2 → ℝ := fun y ↦ localCutoff c 1 y * weightedVorticity c ω y with hfdef
  have hf : Continuous f := continuous_localizedVorticity hS.continuous
  have hfc : HasCompactSupport f := hasCompactSupport_localizedVorticity hc ω
  set g : ℝ^2 → ℝ := fun y ↦ if ‖y‖ < S then M * ‖y‖ ^ (-β) else 0 with hgdef
  have hg0 : ∀ y, 0 ≤ g y := fun y ↦ by
    simp only [g]; split_ifs
    · exact mul_nonneg hM0 (Real.rpow_nonneg (norm_nonneg _) _)
    · exact le_rfl
  have hgR : ∀ y, g (𝐑 1 y) = g y := fun y ↦ by simp only [g, PDE.Common.norm_coordinateReflection]
  have hfg : ∀ y : ℝ^2, 0 < y 1 → |f y| ≤ g y := by
    intro y hy
    by_cases hyS : ‖y‖ < S
    · simp only [g, hyS, ↓reduceIte, f, abs_mul, abs_of_nonneg (localCutoff_nonneg c 1 y)]
      have h1 := IncompressibleFlow.abs_le_mul_rpow_neg_of_weighted_le hM hy
      calc localCutoff c 1 y * |weightedVorticity c ω y| ≤ 1 * |weightedVorticity c ω y| :=
            mul_le_mul_of_nonneg_right (localCutoff_le_one c 1 y) (abs_nonneg _)
        _ ≤ M * ‖y‖ ^ (-β) := by rw [one_mul]; exact h1
    · have h0 := hS.support y hy.le (not_lt.mp hyS)
      simp only [g, hyS, ↓reduceIte, f, weightedVorticity, h0, zero_mul, mul_zero, abs_zero,
        le_refl]
  have hW := IncompressibleFlow.abs_oddHalfSpaceExtension_le_of_forall hfg hgR hg0
  have hsupp : ∀ y, oddHalfSpaceExtension f y ≠ 0 → 2 * ‖y‖ ≤ ‖x‖ := by
    intro y hy
    by_contra hcon
    have hyS : ¬ ‖y‖ < S := fun h ↦ hcon (by linarith)
    have := hW y
    simp only [g, hyS, ↓reduceIte] at this
    exact hy (abs_nonpos_iff.mp this)
  have hF₀ : ∀ y, oddHalfSpaceExtension f (𝐑 0 y) = -1 * oddHalfSpaceExtension f y :=
    IncompressibleFlow.oddHalfSpaceExtension_reflect_zero_eq_mul (fun y hy ↦ by
      rw [neg_one_mul]; exact localizedVorticity_coordinateReflection hS.odd hy.le)
  have hF₁ : ∀ y, oddHalfSpaceExtension f (𝐑 1 y) = -1 * oddHalfSpaceExtension f y := fun y ↦ by
    rw [IncompressibleFlow.oddHalfSpaceExtension_reflect_one, neg_one_mul]
  -- the moment of the odd extension
  have hmom : ∫ y, ‖y‖ * |oddHalfSpaceExtension f y| ≤ Real.pi * M * S ^ (3 - β) := by
    have hgi : Integrable ((ball (0 : ℝ^2) S).indicator fun _ ↦ M * S ^ (1 - β)) :=
      (integrableOn_const (C := M * S ^ (1 - β)) measure_ball_lt_top.ne).integrable_indicator
        measurableSet_ball
    have hval : ∫ y, (ball (0 : ℝ^2) S).indicator (fun _ ↦ M * S ^ (1 - β)) y =
        Real.pi * M * S ^ (3 - β) := by
      rw [integral_indicator_const _ measurableSet_ball,
        MeasureTheory.measureReal_ball_two 0 hS0.le, smul_eq_mul]
      have : S ^ 2 * S ^ (1 - β) = S ^ (3 - β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hS0]; norm_num; ring_nf
      rw [← this]; ring
    rw [← hval]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ by positivity) hgi
      (Eventually.of_forall fun y ↦ ?_)
    change ‖y‖ * |oddHalfSpaceExtension f y| ≤ _
    by_cases hyS : ‖y‖ < S
    · rw [indicator_of_mem (by simpa using hyS)]
      have h1 : |oddHalfSpaceExtension f y| ≤ M * ‖y‖ ^ (-β) := by
        have := hW y; simpa only [g, hyS, ↓reduceIte] using this
      rcases eq_or_lt_of_le (norm_nonneg y) with h0 | hpos
      · rw [← h0, zero_mul]; positivity
      · have e : ‖y‖ * ‖y‖ ^ (-β) = ‖y‖ ^ (1 - β) := by
          rw [show (1 : ℝ) - β = 1 + -β by ring, Real.rpow_add hpos, Real.rpow_one]
        calc ‖y‖ * |oddHalfSpaceExtension f y| ≤ ‖y‖ * (M * ‖y‖ ^ (-β)) :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          _ = M * ‖y‖ ^ (1 - β) := by rw [← e]; ring
          _ ≤ M * S ^ (1 - β) := by
              gcongr
    · rw [indicator_of_notMem (by simpa using hyS)]
      have := hW y
      simp only [g, hyS, ↓reduceIte] at this
      rw [abs_nonpos_iff.mp this, abs_zero, mul_zero]
  have hpart : ∀ j : Fin 2, |(∂[j] (halfSpaceGreenPotential f)) x| ≤
      4 * M * S ^ (3 - β) / ‖x‖ ^ 2 := by
    intro j
    rw [partialDeriv_halfSpaceGreenPotential_eq_integral hf hfc j x]
    have h := IncompressibleFlow.abs_integral_mul_le_of_near (k := gradientKernel j)
      (A := 1 / Real.pi) (q := 2) (ε₀ := -1) (ε₁ := -1)
      (fun z hz ↦ IncompressibleFlow.differentiableAt_gradientKernel j hz)
      (fun z hz ↦ IncompressibleFlow.norm_fderiv_gradientKernel_le j hz) (by norm_num)
      (by norm_num) (by norm_num) hF₀ hF₁ (integrable_oddHalfSpaceExtension hf hfc) hx0 hsupp
      (integrable_gradientKernel_sub_mul_oddHalfSpaceExtension hf hfc j x)
    refine h.trans ?_
    have hx2 : 0 < ‖x‖ ^ 2 := by positivity
    calc 1 / Real.pi * 2 ^ 2 / ‖x‖ ^ 2 * ∫ y, ‖y‖ * |oddHalfSpaceExtension f y|
        ≤ 1 / Real.pi * 2 ^ 2 / ‖x‖ ^ 2 * (Real.pi * M * S ^ (3 - β)) := by gcongr
      _ = 4 * M * S ^ (3 - β) / ‖x‖ ^ 2 := by field_simp; ring
  calc ‖fderiv ℝ (halfSpaceGreenPotential f) x‖
      ≤ |(∂[(0 : Fin 2)] (halfSpaceGreenPotential f)) x| +
        |(∂[(1 : Fin 2)] (halfSpaceGreenPotential f)) x| :=
        (PDE.norm_fderiv_le_sum_norm_partialDeriv _ x).trans_eq (Fin.sum_univ_two _)
    _ ≤ 4 * M * S ^ (3 - β) / ‖x‖ ^ 2 + 4 * M * S ^ (3 - β) / ‖x‖ ^ 2 :=
        add_le_add (hpart 0) (hpart 1)
    _ = 8 * M * S ^ (3 - β) / ‖x‖ ^ 2 := by ring

/-! ### Proposition 6.6 -/

/-- `C_l² S^{2-β} |x| ≤ (C_l S)^{2-β} min(|x|, |x|^{1-β})` when `C_l ≤ 1` and `C_l |x| ≤ 1`. -/
private theorem sq_mul_rpow_mul_norm_le {S β : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hS0 : 0 < S)
    (hβ : 0 ≤ β) {x : ℝ^2} (hcx : c * ‖x‖ ≤ 1) :
    c ^ 2 * S ^ (2 - β) * ‖x‖ ≤ (c * S) ^ (2 - β) * min ‖x‖ (‖x‖ ^ (1 - β)) := by
  rw [sq_mul_rpow_eq hc hS0, mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_mul_le_min_rpow hc hc1 (norm_nonneg _) hcx hβ)
    (Real.rpow_nonneg (by positivity) _)

/-- The three terms of `∇φ†` on the closed upper half-disc of radius `R₁/2`, given a gradient
bound `B` near the support: (6.26) with Lemma 6.5 for `Z₂,₁` and (6.28). -/
private theorem norm_fderiv_weightedStream_le_add {S α β M B Cb K : ℝ} {ω φ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S ω φ) (hν6 : c * (1 + S) < ((4 : ℝ) ^ 6)⁻¹)
    (hα : 0 ≤ α) (hβ : 0 < β) (hβ1 : β < 1)
    (hM : ∀ y : ℝ^2, 0 < y 1 → |weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M)
    (hCbb : ∀ (f : ℝ^2 → ℝ) (M : ℝ), Continuous f → HasCompactSupport f →
      (∀ y : ℝ^2, 0 < y 1 → f (𝐑 0 y) = -f y) →
      (∀ y : ℝ^2, 0 < y 1 → |f y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ β) ≤ M) →
      ∀ x : ℝ^2, ‖fderiv ℝ (halfSpaceGreenPotential f) x‖ ≤ Cb * M * min ‖x‖ (‖x‖ ^ (1 - β)))
    (hKb : ∀ x : ℝ^2, ‖x‖ ≤ cutoffRadius c 1 / 2 →
      ‖fderiv ℝ (halfSpaceGreenPotential (commutatorSource c 1 φ)) x‖ ≤
        K * M * c ^ 2 * S ^ (2 - β) * ‖x‖)
    (hB : 0 ≤ B)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β)))
    {x : ℝ^2} (hx : 0 ≤ x 1) (hxR : ‖x‖ ≤ cutoffRadius c 1 / 2) :
    ‖fderiv ℝ (weightedStream c φ) x‖ ≤
      ‖fderiv ℝ (halfSpaceGreenPotential fun y ↦ localCutoff c 1 y * weightedVorticity c ω y) x‖ +
        K * M * c ^ 2 * S ^ (2 - β) * ‖x‖ +
        Cb * ((18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) * (B + M)) *
          min ‖x‖ (‖x‖ ^ (1 - β)) := by
  have hc := hS.scale_pos
  have hxR1 : ‖x‖ < cutoffRadius c 1 := by linarith [cutoffRadius_pos hc 1]
  rw [fderiv_weightedStream_eq hc le_rfl hS.stream hS.continuous hx hxR1]
  have h2 := hKb x hxR
  have h3 := hCbb (potentialSource c 1 φ)
    ((18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) * (B + M))
    (contDiff_potentialSource hc le_rfl hS.stream.contDiff).continuous
    (hasCompactSupport_potentialSource hc φ)
    (fun y hy ↦ potentialSource_coordinateReflection hS.stream hy.le)
    (fun y hy ↦ abs_potentialSource_mul_le hS hν6 hα hβ hβ1 hM hB hgrad hy) x
  refine (norm_sub_le _ _).trans ?_
  refine add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl h2)) h3

/-- **Part (i) of Proposition 6.6 from the constants.** With the constants `C_a`, `C_b` of
Lemma 6.5 for the exponents `α` and `1`, the constant `K` of (6.29), and
`C_b (18 + 288π(1 + 1/β)) (C_l S)^{2-β} ≤ 1/2`, the absorption of (6.27) gives
`|∇φ†(x)| ≤ 2 (C_a + K + C_b K₀) M min(|x|, |x|^{1-β})` on the closed upper half-disc of radius
`2R₂`. -/
private theorem norm_fderiv_weightedStream_le_of_absorb {S α β M Ca Cb K : ℝ} {ω φ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S ω φ) (hν6 : c * (1 + S) < ((4 : ℝ) ^ 6)⁻¹)
    (hα : 0 ≤ α) (hβ : 0 < β) (hβ1 : β < 1)
    (hM : ∀ y : ℝ^2, 0 < y 1 → |weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M)
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hK : 0 ≤ K)
    (hCab : ∀ x : ℝ^2, ‖fderiv ℝ (halfSpaceGreenPotential
      fun y ↦ localCutoff c 1 y * weightedVorticity c ω y) x‖ ≤
        Ca * M * min ‖x‖ (‖x‖ ^ (1 - β)))
    (hCbb : ∀ (f : ℝ^2 → ℝ) (M : ℝ), Continuous f → HasCompactSupport f →
      (∀ y : ℝ^2, 0 < y 1 → f (𝐑 0 y) = -f y) →
      (∀ y : ℝ^2, 0 < y 1 → |f y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ β) ≤ M) →
      ∀ x : ℝ^2, ‖fderiv ℝ (halfSpaceGreenPotential f) x‖ ≤ Cb * M * min ‖x‖ (‖x‖ ^ (1 - β)))
    (hKb : ∀ x : ℝ^2, ‖x‖ ≤ cutoffRadius c 1 / 2 →
      ‖fderiv ℝ (halfSpaceGreenPotential (commutatorSource c 1 φ)) x‖ ≤
        K * M * c ^ 2 * S ^ (2 - β) * ‖x‖)
    (hb : Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) ≤ 1 / 2) :
    ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤
        2 * ((Ca + K + Cb * (18 + 288 * Real.pi * (1 + 1 / β))) * M) *
          min ‖x‖ (‖x‖ ^ (1 - β)) := by
  have hc := hS.scale_pos
  have hS0 : 0 < S := by linarith [hS.one_le]
  have hM0 : 0 ≤ M := IncompressibleFlow.nonneg_of_weighted_le hM
  have h46 : ((4 : ℝ) ^ 6)⁻¹ = 1 / 4096 := by norm_num
  have hcS : c * S < 1 / 4096 := by rw [h46] at hν6; nlinarith [hS.one_le]
  have hc1 : c ≤ 1 := by rw [h46] at hν6; nlinarith [hS.one_le]
  have hcSpos : 0 < c * S := by positivity
  have hcSβ1 : (c * S) ^ (2 - β) ≤ 1 := Real.rpow_le_one hcSpos.le (by linarith) (by linarith)
  have hcSβ0 : 0 ≤ (c * S) ^ (2 - β) := Real.rpow_nonneg hcSpos.le _
  have hK₀ : 0 ≤ 18 + 288 * Real.pi * (1 + 1 / β) := by positivity
  have hR1 : cutoffRadius c 1 = 1 / (4 * c) := by unfold cutoffRadius; field_simp
  have hR2 : 2 * cutoffRadius c 2 = cutoffRadius c 1 / 2 := by
    rw [cutoffRadius_succ c 1]; ring
  have hR2c : 2 * cutoffRadius c 2 < 1 / c := by
    rw [hR2, hR1, div_div, div_lt_div_iff₀ (by positivity) hc]; linarith
  obtain ⟨L, hL, hLb⟩ := exists_norm_fderiv_weightedStream_le_mul_norm hc hS.stream hR2c
  intro x hx hxR
  refine forall_le_two_mul_of_absorb (K := {x : ℝ^2 | 0 ≤ x 1 ∧ ‖x‖ ≤ 2 * cutoffRadius c 2})
    (v := fun x ↦ ‖fderiv ℝ (weightedStream c φ) x‖) (w := fun x ↦ min ‖x‖ (‖x‖ ^ (1 - β)))
    (a := (Ca + K + Cb * (18 + 288 * Real.pi * (1 + 1 / β))) * M)
    (b := Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β))
    (B₀ := L * max 1 (2 * cutoffRadius c 2))
    (by positivity) hb (fun y _ ↦ le_min (norm_nonneg _) (by positivity)) (by positivity)
    (fun y hy ↦ ?_) (fun B hB hgradB y hy ↦ ?_) x ⟨hx, hxR⟩
  · calc ‖fderiv ℝ (weightedStream c φ) y‖ ≤ L * ‖y‖ := hLb y hy.2
      _ ≤ L * (max 1 (2 * cutoffRadius c 2) * min ‖y‖ (‖y‖ ^ (1 - β))) :=
          mul_le_mul_of_nonneg_left
            (le_max_mul_min_rpow (norm_nonneg _) hy.2 hβ.le hβ1.le) hL
      _ = _ := by ring
  · have hyR : ‖y‖ ≤ cutoffRadius c 1 / 2 := by rw [← hR2]; exact hy.2
    have h := norm_fderiv_weightedStream_le_add hS hν6 hα hβ hβ1 hM hCbb hKb hB
      (fun x h1 h2 ↦ hgradB x ⟨h1, h2⟩) hy.1 hyR
    have h1 := hCab y
    have hcy : c * ‖y‖ ≤ 1 := by
      have : c * ‖y‖ ≤ c * (cutoffRadius c 1 / 2) := mul_le_mul_of_nonneg_left hyR hc.le
      rw [hR1, show c * (1 / (4 * c) / 2) = 1 / 8 by field_simp; norm_num] at this
      linarith
    have h2 := sq_mul_rpow_mul_norm_le hc hc1 hS0 hβ.le hcy
    set m := min ‖y‖ (‖y‖ ^ (1 - β)) with hm
    have hm0 : 0 ≤ m := le_min (norm_nonneg _) (by positivity)
    have hK2 : K * M * c ^ 2 * S ^ (2 - β) * ‖y‖ ≤ K * M * m := by
      calc K * M * c ^ 2 * S ^ (2 - β) * ‖y‖ = K * M * (c ^ 2 * S ^ (2 - β) * ‖y‖) := by ring
        _ ≤ K * M * ((c * S) ^ (2 - β) * m) := by gcongr
        _ ≤ K * M * (1 * m) := by gcongr
        _ = K * M * m := by ring
    have hK3 : Cb * ((18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) * (B + M)) * m ≤
        Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * M * m +
          Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) * B * m := by
      have e : Cb * ((18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) * (B + M)) * m =
          Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) * M * m +
            Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) * B * m := by ring
      rw [e]
      have : Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) * M * m ≤
          Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * 1 * M * m := by gcongr
      linarith
    calc ‖fderiv ℝ (weightedStream c φ) y‖ ≤ _ := h
      _ ≤ Ca * M * m + K * M * m +
          (Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * M * m +
            Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) * B * m) := by
          gcongr
      _ = ((Ca + K + Cb * (18 + 288 * Real.pi * (1 + 1 / β))) * M +
          Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) * B) * m := by ring

/-- **Part (ii) of Proposition 6.6 from the bounds: (6.25).** Given the gradient bound `B` near
the support, for `8S ≤ |x| ≤ R₁/2` in the closed upper half-plane,
`|∇φ†(x)| ≤ 8 M S^{3-β}/|x|² + (K M + C_b K₀ (B + M)) |x|^{1-β} (C_l S)^{2-β}`. -/
private theorem norm_fderiv_weightedStream_le_far {S α β M B Cb K : ℝ} {ω φ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S ω φ) (hν6 : c * (1 + S) < ((4 : ℝ) ^ 6)⁻¹)
    (hα : 0 ≤ α) (hβ : 0 < β) (hβ1 : β < 1)
    (hM : ∀ y : ℝ^2, 0 < y 1 → |weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M)
    (hCb : 0 ≤ Cb) (hK : 0 ≤ K)
    (hCbb : ∀ (f : ℝ^2 → ℝ) (M : ℝ), Continuous f → HasCompactSupport f →
      (∀ y : ℝ^2, 0 < y 1 → f (𝐑 0 y) = -f y) →
      (∀ y : ℝ^2, 0 < y 1 → |f y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ β) ≤ M) →
      ∀ x : ℝ^2, ‖fderiv ℝ (halfSpaceGreenPotential f) x‖ ≤ Cb * M * min ‖x‖ (‖x‖ ^ (1 - β)))
    (hKb : ∀ x : ℝ^2, ‖x‖ ≤ cutoffRadius c 1 / 2 →
      ‖fderiv ℝ (halfSpaceGreenPotential (commutatorSource c 1 φ)) x‖ ≤
        K * M * c ^ 2 * S ^ (2 - β) * ‖x‖)
    (hB : 0 ≤ B)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β)))
    {x : ℝ^2} (hx : 0 ≤ x 1) (h8 : 8 * S ≤ ‖x‖) (hxR : ‖x‖ ≤ cutoffRadius c 1 / 2) :
    ‖fderiv ℝ (weightedStream c φ) x‖ ≤ 8 * M * S ^ (3 - β) / ‖x‖ ^ 2 +
      (K * M + Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (B + M)) *
        (‖x‖ ^ (1 - β) * (c * S) ^ (2 - β)) := by
  have hc := hS.scale_pos
  have hS0 : 0 < S := by linarith [hS.one_le]
  have hM0 : 0 ≤ M := IncompressibleFlow.nonneg_of_weighted_le hM
  have h46 : ((4 : ℝ) ^ 6)⁻¹ = 1 / 4096 := by norm_num
  have hc1 : c ≤ 1 := by rw [h46] at hν6; nlinarith [hS.one_le]
  have hcSβ0 : 0 ≤ (c * S) ^ (2 - β) := Real.rpow_nonneg (by positivity) _
  have hK₀ : 0 ≤ 18 + 288 * Real.pi * (1 + 1 / β) := by positivity
  have hR1 : cutoffRadius c 1 = 1 / (4 * c) := by unfold cutoffRadius; field_simp
  have h := norm_fderiv_weightedStream_le_add hS hν6 hα hβ hβ1 hM hCbb hKb hB hgrad hx hxR
  have h1 := norm_fderiv_greenPotential_localizedVorticity_le_near hS hβ1 hM
    (by linarith : 2 * S ≤ ‖x‖)
  have hcx : c * ‖x‖ ≤ 1 := by
    have : c * ‖x‖ ≤ c * (cutoffRadius c 1 / 2) := mul_le_mul_of_nonneg_left hxR hc.le
    rw [hR1, show c * (1 / (4 * c) / 2) = 1 / 8 by field_simp; norm_num] at this
    linarith
  have h2 := sq_mul_rpow_mul_norm_le hc hc1 hS0 hβ.le hcx
  set m := min ‖x‖ (‖x‖ ^ (1 - β)) with hm
  have hm1 : m ≤ ‖x‖ ^ (1 - β) := min_le_right _ _
  have hK2 : K * M * c ^ 2 * S ^ (2 - β) * ‖x‖ ≤ K * M * (‖x‖ ^ (1 - β) * (c * S) ^ (2 - β)) := by
    calc K * M * c ^ 2 * S ^ (2 - β) * ‖x‖ = K * M * (c ^ 2 * S ^ (2 - β) * ‖x‖) := by ring
      _ ≤ K * M * ((c * S) ^ (2 - β) * m) := by gcongr
      _ ≤ K * M * ((c * S) ^ (2 - β) * ‖x‖ ^ (1 - β)) := by gcongr
      _ = K * M * (‖x‖ ^ (1 - β) * (c * S) ^ (2 - β)) := by ring
  have hK3 : Cb * ((18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) * (B + M)) * m ≤
      Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (B + M) * (‖x‖ ^ (1 - β) * (c * S) ^ (2 - β)) := by
    calc Cb * ((18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) * (B + M)) * m
        ≤ Cb * ((18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) * (B + M)) *
            ‖x‖ ^ (1 - β) := by gcongr
      _ = _ := by ring
  calc ‖fderiv ℝ (weightedStream c φ) x‖ ≤ _ := h
    _ ≤ 8 * M * S ^ (3 - β) / ‖x‖ ^ 2 + K * M * (‖x‖ ^ (1 - β) * (c * S) ^ (2 - β)) +
        Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (B + M) *
          (‖x‖ ^ (1 - β) * (c * S) ^ (2 - β)) := by gcongr
    _ = _ := by ring

/-- **Chen and Hou, Part I, Proposition 6.6, with the improved estimate (6.25).** For `α > 0` and
`0 < β < 1` there are `ν < 1/32` and `C` such that, whenever `φ` is the rescaled stream function
of a vorticity `ω` supported in the disc of radius `S ≥ 1` (`IsSupportedRescaledStream`),
`C_l (1 + S) < ν` and `|Ω†(y)| (|y|^{-α} + |y|^β) ≤ M` on the open upper half-plane:

* `|∇φ†(x)| ≤ C M min(|x|, |x|^{1-β})` on the closed upper half-disc of radius `2R₂`
  (the paper's `max_{|x| ≤ 2R₂} |∇φ†| (|x|^{-1} + |x|^{-1+β}) ≲ M`);
* `|∇φ†(x)| ≤ C M (S^{3-β}/|x|² + |x|^{1-β} (C_l S)^{2-β})` for `8S ≤ |x| ≤ R₁/2` in the closed
  upper half-plane ((6.25)).

It is the first elliptic estimate of the cylinder: the later propositions on the Hessian, on the
expansion at the origin and on the localization error all start from it. Proof: `∇φ†` is the sum
of three gradients of Green potentials ((6.26)). Lemma 6.5 bounds the vorticity term, an
integration by parts the commutator term, and the potential term is bounded by
`(C_l S)^{2-β} (B + M)` in terms of the bound `B` of `∇φ†` itself, which is absorbed for small
`C_l S`. -/
theorem exists_norm_fderiv_weightedStream_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβ1 : β < 1) :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1 / 32 ∧ 0 ≤ C ∧
      ∀ ⦃c S M : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        (∀ y : ℝ^2, 0 < y 1 → |weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M) →
        (∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
          ‖fderiv ℝ (weightedStream c φ) x‖ ≤ C * M * min ‖x‖ (‖x‖ ^ (1 - β))) ∧
        (∀ x : ℝ^2, 0 ≤ x 1 → 8 * S ≤ ‖x‖ → ‖x‖ ≤ cutoffRadius c 1 / 2 →
          ‖fderiv ℝ (weightedStream c φ) x‖ ≤
            C * M * (S ^ (3 - β) / ‖x‖ ^ 2 + ‖x‖ ^ (1 - β) * (c * S) ^ (2 - β))) := by
  -- the constants: Lemma 6.5 for the exponents `α` and `1`, and the commutator bound (6.29)
  obtain ⟨Ca, hCa, hCab⟩ := IncompressibleFlow.exists_norm_fderiv_greenPotential_le hα hβ hβ1
  obtain ⟨Cb, hCb, hCbb⟩ :=
    IncompressibleFlow.exists_norm_fderiv_greenPotential_le one_pos hβ hβ1
  obtain ⟨K, hK, hKb⟩ := exists_norm_fderiv_greenPotential_commutatorSource_le
  have hK₀ : 0 ≤ 18 + 288 * Real.pi * (1 + 1 / β) := by positivity
  have hD : 0 < 2 * (Cb * (18 + 288 * Real.pi * (1 + 1 / β)) + 1) := by positivity
  refine ⟨min ((4 : ℝ) ^ 6)⁻¹ (1 / (2 * (Cb * (18 + 288 * Real.pi * (1 + 1 / β)) + 1))),
    max (2 * (Ca + K + Cb * (18 + 288 * Real.pi * (1 + 1 / β))))
      (8 + K + Cb * (18 + 288 * Real.pi * (1 + 1 / β)) *
        (2 * (Ca + K + Cb * (18 + 288 * Real.pi * (1 + 1 / β))) + 1)),
    lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num),
    le_max_of_le_left (by positivity), ?_⟩
  intro c S M ω φ hS hν hM
  have hc := hS.scale_pos
  have hS0 : 0 < S := by linarith [hS.one_le]
  have hM0 : 0 ≤ M := IncompressibleFlow.nonneg_of_weighted_le hM
  have hν6 : c * (1 + S) < ((4 : ℝ) ^ 6)⁻¹ := hν.trans_le (min_le_left _ _)
  have hνb := hν.trans_le (min_le_right _ _)
  have hcSpos : 0 < c * S := by positivity
  have h46 : ((4 : ℝ) ^ 6)⁻¹ = 1 / 4096 := by norm_num
  have hcS1 : c * S ≤ 1 := by rw [h46] at hν6; nlinarith
  have hcSβ : (c * S) ^ (2 - β) ≤ c * S := by
    calc (c * S) ^ (2 - β) ≤ (c * S) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hcSpos hcS1 (by linarith)
      _ = c * S := Real.rpow_one _
  -- the smallness of `C_l S` that makes the absorption of (6.27) possible
  have hb : Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β) ≤ 1 / 2 := by
    have hlt : (c * S) ^ (2 - β) ≤ 1 / (2 * (Cb * (18 + 288 * Real.pi * (1 + 1 / β)) + 1)) :=
      hcSβ.trans (by nlinarith)
    calc Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (c * S) ^ (2 - β)
        ≤ (Cb * (18 + 288 * Real.pi * (1 + 1 / β)) + 1) *
            (1 / (2 * (Cb * (18 + 288 * Real.pi * (1 + 1 / β)) + 1))) := by
          gcongr
          linarith
      _ = 1 / 2 := by field_simp
  have hKb' := hKb hS hν6 hα.le hβ hβ1 hM
  -- part (i): the bound on the half-disc of radius `2R₂`, by absorption
  have hpart1 := norm_fderiv_weightedStream_le_of_absorb hS hν6 hα.le hβ hβ1 hM hCa hCb hK
    (hCab _ M (continuous_localizedVorticity hS.continuous)
      (hasCompactSupport_localizedVorticity hc ω)
      (fun y hy ↦ localizedVorticity_coordinateReflection hS.odd hy.le)
      (fun y hy ↦ by
        have hw : 0 ≤ ‖y‖ ^ (-α) + ‖y‖ ^ β := by positivity
        refine le_trans ?_ (hM y hy)
        refine mul_le_mul_of_nonneg_right ?_ hw
        rw [abs_mul, abs_of_nonneg (localCutoff_nonneg c 1 y)]
        exact mul_le_of_le_one_left (abs_nonneg _) (localCutoff_le_one c 1 y)))
    hCbb hKb' hb
  set C₁ := 2 * (Ca + K + Cb * (18 + 288 * Real.pi * (1 + 1 / β))) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hgradC : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ C₁ * M * min ‖x‖ (‖x‖ ^ (1 - β)) := by
    intro x h1 h2
    calc _ ≤ _ := hpart1 x h1 h2
      _ = C₁ * M * min ‖x‖ (‖x‖ ^ (1 - β)) := by rw [hC₁]; ring
  refine ⟨fun x h1 h2 ↦ (hgradC x h1 h2).trans ?_, fun x hx h8 hxR ↦ ?_⟩
  · have hm : 0 ≤ min ‖x‖ (‖x‖ ^ (1 - β)) := le_min (norm_nonneg _) (by positivity)
    gcongr
    exact le_max_left _ _
  -- part (ii): the improved bound (6.25) for `8S ≤ |x| ≤ R₁/2`, with part (i) as the gradient
  -- bound near the support
  have h := norm_fderiv_weightedStream_le_far hS hν6 hα.le hβ hβ1 hM hCb hK hCbb hKb'
    (by positivity : 0 ≤ C₁ * M) hgradC hx h8 hxR
  have hxpos : 0 < ‖x‖ := by linarith
  have hA : 0 ≤ S ^ (3 - β) / ‖x‖ ^ 2 := by positivity
  have hP : 0 ≤ ‖x‖ ^ (1 - β) * (c * S) ^ (2 - β) := by positivity
  refine h.trans ?_
  have e : 8 * M * S ^ (3 - β) / ‖x‖ ^ 2 = 8 * M * (S ^ (3 - β) / ‖x‖ ^ 2) := by ring
  rw [e]
  have hmax := le_max_right C₁ (8 + K + Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (C₁ + 1))
  set D := max C₁ (8 + K + Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (C₁ + 1))
  have h1 : 8 * M * (S ^ (3 - β) / ‖x‖ ^ 2) ≤ D * M * (S ^ (3 - β) / ‖x‖ ^ 2) := by
    have : (8 : ℝ) ≤ D := by
      refine le_trans ?_ hmax
      have : 0 ≤ Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (C₁ + 1) := by positivity
      linarith
    gcongr
  have h2 : (K * M + Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (C₁ * M + M)) *
      (‖x‖ ^ (1 - β) * (c * S) ^ (2 - β)) ≤ D * M * (‖x‖ ^ (1 - β) * (c * S) ^ (2 - β)) := by
    have e2 : K * M + Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (C₁ * M + M) =
        (K + Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (C₁ + 1)) * M := by ring
    rw [e2]
    have : K + Cb * (18 + 288 * Real.pi * (1 + 1 / β)) * (C₁ + 1) ≤ D := by
      refine le_trans ?_ hmax; linarith
    gcongr
  linarith

end Euler.BoundaryBlowup
