/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import BoussinesqBlowup.Boundary.Analysis.InitialData

/-!
# The radial majorant of the strain integrand

## Motivation

Why is the integrand `f_* f` of the strain functional `c_ω(f)` integrable on the quadrant when
`f` vanishes like a power of `|y|` at the origin and decays like a power at infinity? (step 3 of
the outline, the energy: the scalars of `E₄` that are strain functionals; question `bb-steps`)

## The idea

Part I, Remark 4.9 and (4.65): for `ω₁` vanishing to second order at the origin,
`|c_ω(ω₁)| ≲ ‖ω₁ (|x|^{-2-α} + |x|^β)‖_∞`, which `E₄` controls; this is what makes the
coefficients of the finite-rank modes finite and continuous for the energy class. The mechanism
is that the kernel `|f_*| ≤ |y|⁻²` is integrable against `|y|^a` near the origin and against
`|y|^{-b}` at infinity in two dimensions, for `a, b > 0`. So if
`|f(y)| ≤ M min(|y|^a, |y|^{-b})` on the quadrant, the integrand `f_* f` is bounded by `M` times
the radial majorant `|y|⁻² min(|y|^a, |y|^{-b})`, and this module proves that the majorant is
integrable: inside the ball of radius `2` it is at most `|y|^{a - 2}`, and outside it is at most
a constant times `(1 + |y|)^{-(2 + b)}`.

## Main results

* `integrableOn_norm_rpow_ball`: `|y|^{a - 2}` is integrable on the balls of the plane (all
  `a > 0`, all radii).
* `integrableOn_strainMajorant`: `|y|⁻² min(|y|^a, |y|^{-b})` is integrable on the quadrant (all
  `a, b > 0`).
* `decayWeight_nonneg`: the decaying weights `φᵢ` are nonnegative at every point of the plane
  (all `i`).

## Relations

The module uses `isOpen_quadrant` (`Analysis/EnergyContinuity.lean`) and
`ne_zero_of_mem_quadrant` (`Analysis/EnergyBootstrap.lean`), and the integrability of radial
functions of Mathlib (`integrableOn_fun_norm_addHaar`, `integrable_one_add_norm`).

`Stability/StrainPairingBounds.lean` uses `integrableOn_strainMajorant` with `a = 2` and
`b = 1/16` for the envelope of the functions that the weighted sup norms of `E₄` control, and
bounds the strain pairings with it. `Stability/StrainForcing.lean` and modules of
`EulerBlowup/Boundary/Stability/` use `decayWeight_nonneg`.

## What stays open

The integral of the majorant is not computed. The bound of `c_ω` by the energy with an explicit
constant, Part I (5.82), is not in this module. The other functionals of (4.65) belong to the
velocity approximation, whose bound is the theorem `VelocityCertificates.functional_le`
(`Analysis/EnergyControl.lean`).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory PDE.Common
open scoped ENNReal Topology

namespace Boussinesq.BoundaryBlowup

/-- `|y|^{a - 2}` is integrable on balls of the plane for `a > 0`. -/
theorem integrableOn_norm_rpow_ball {a : ℝ} (ha : 0 < a) (r : ℝ) :
    IntegrableOn (fun y : ℝ^2 ↦ ‖y‖ ^ (a - 2)) (Metric.ball 0 r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.2 hr]; exact integrableOn_empty
  refine (integrableOn_fun_norm_addHaar (μ := (volume : Measure (ℝ^2)))
    (f := fun s : ℝ ↦ s ^ (a - 2)) (r := r)).2 ?_
  rw [finrank_euclideanSpace_fin]
  refine ((intervalIntegral.integrableOn_Ioo_rpow_iff hr).2 (show -1 < a - 1 by linarith)).congr_fun
    (fun s hs ↦ ?_) measurableSet_Ioo
  simp only [Nat.add_one_sub_one, pow_one, smul_eq_mul]
  rw [show a - 1 = 1 + (a - 2) by ring, Real.rpow_add hs.1, Real.rpow_one]

/-- **The radial majorant of the strain integrand** `|y|⁻² min(|y|^a, |y|^{-b})` is integrable
on the quadrant for `a, b > 0`. It makes the strain functional finite for functions bounded by
`min(|y|^a, |y|^{-b})`. Proof: inside the ball of radius `2` the majorant is at most
`|y|^{a - 2}`, which is integrable there; outside it is at most `4 · 2^b (1 + |y|)^{-(2 + b)}`,
which is integrable on the plane. -/
theorem integrableOn_strainMajorant {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y : ℝ^2 ↦ (‖y‖ ^ 2)⁻¹ * min (‖y‖ ^ a) (‖y‖ ^ (-b))) quadrant := by
  -- the dominating function: `|y|^{a - 2}` on the ball of radius `2`, plus a far-field term
  set F : ℝ^2 → ℝ := fun y ↦ (Metric.ball (0 : ℝ^2) 2).indicator (fun z ↦ ‖z‖ ^ (a - 2)) y +
    4 * 2 ^ b * (1 + ‖y‖) ^ (-(2 + b))
  have hF : Integrable F := by
    refine Integrable.add ?_ ((integrable_one_add_norm ?_).const_mul _)
    · rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
      exact integrableOn_norm_rpow_ball ha 2
    · rw [finrank_euclideanSpace_fin]; push_cast; linarith
  have hmeas : AEStronglyMeasurable (fun y : ℝ^2 ↦ (‖y‖ ^ 2)⁻¹ * min (‖y‖ ^ a) (‖y‖ ^ (-b)))
      (volume.restrict quadrant) :=
    (((measurable_norm.pow_const 2).inv).mul ((measurable_norm.pow_const a).min
      (measurable_norm.pow_const (-b)))).aestronglyMeasurable
  refine hF.integrableOn.mono' hmeas ((ae_restrict_iff' isOpen_quadrant.measurableSet).2
    (Eventually.of_forall fun y hy ↦ ?_))
  have ht : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
  have hind : 0 ≤ (Metric.ball (0 : ℝ^2) 2).indicator (fun z ↦ ‖z‖ ^ (a - 2)) y :=
    Set.indicator_nonneg (fun z _ ↦ Real.rpow_nonneg (norm_nonneg z) _) y
  have hfar : 0 ≤ 4 * 2 ^ b * (1 + ‖y‖) ^ (-(2 + b)) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  -- inside the ball the minimum is at most `|y|^a`; outside it is at most `|y|^{-b}`
  by_cases hy2 : ‖y‖ < 2
  · have hmem : y ∈ Metric.ball (0 : ℝ^2) 2 := by simpa using hy2
    calc (‖y‖ ^ 2)⁻¹ * min (‖y‖ ^ a) (‖y‖ ^ (-b)) ≤ (‖y‖ ^ 2)⁻¹ * ‖y‖ ^ a := by
          gcongr; exact min_le_left _ _
      _ = ‖y‖ ^ (a - 2) := by
          rw [Real.rpow_sub ht, ← Real.rpow_natCast]; push_cast; field_simp
      _ ≤ F y := by
          simp only [F, Set.indicator_of_mem hmem]
          exact le_add_of_nonneg_right hfar
  · push Not at hy2
    have h1 : 1 + ‖y‖ ≤ 2 * ‖y‖ := by linarith
    have hinv : (‖y‖ ^ 2)⁻¹ ≤ 4 * (1 + ‖y‖) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two, inv_le_comm₀ (by positivity)
        (by positivity)]
      calc (4 * ((1 + ‖y‖) ^ 2)⁻¹)⁻¹ = (1 + ‖y‖) ^ 2 / 4 := by field_simp
        _ ≤ ‖y‖ ^ 2 := by nlinarith
    have hpow : ‖y‖ ^ (-b) ≤ 2 ^ b * (1 + ‖y‖) ^ (-b) := by
      rw [Real.rpow_neg ht.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖y‖),
        ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
        one_mul, ← Real.mul_rpow (by norm_num) ht.le]
      exact Real.rpow_le_rpow (by positivity) h1 hb.le
    have hmul : (1 + ‖y‖) ^ (-2 : ℝ) * (1 + ‖y‖) ^ (-b) = (1 + ‖y‖) ^ (-(2 + b)) := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    calc (‖y‖ ^ 2)⁻¹ * min (‖y‖ ^ a) (‖y‖ ^ (-b)) ≤ (‖y‖ ^ 2)⁻¹ * ‖y‖ ^ (-b) := by
          gcongr; exact min_le_right _ _
      _ ≤ (4 * (1 + ‖y‖) ^ (-2 : ℝ)) * (2 ^ b * (1 + ‖y‖) ^ (-b)) :=
          mul_le_mul hinv hpow (by positivity) (by positivity)
      _ = 4 * 2 ^ b * (1 + ‖y‖) ^ (-(2 + b)) := by rw [← hmul]; ring
      _ ≤ F y := le_add_of_nonneg_left hind

/-- The decaying weights are nonnegative, at every point of the plane. Proof: the coefficients of
the powers are nonnegative. -/
theorem decayWeight_nonneg (i : Fin 3) (x : ℝ^2) : 0 ≤ decayWeight i x := by
  have hc : ∀ k, 0 ≤ (decayCoeff i k : ℝ) := by
    intro k; fin_cases i <;> fin_cases k <;> norm_num [decayCoeff]
  unfold decayWeight
  refine add_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc _) (Real.rpow_nonneg (norm_nonneg _) _)))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc _) (Real.rpow_nonneg (norm_nonneg _) _))

end Boussinesq.BoundaryBlowup
