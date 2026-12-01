/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveFieldModes
public import NavierStokes.Unforced.Cert.CoerciveFrequencySeminormTransport
public import NavierStokes.Unforced.Cert.CoerciveFrequencySeminormAngular
public import NavierStokes.Unforced.Cert.CoerciveFrequencySeminormWeight
import PDE.Analysis.Scalar.Discrete
import PDE.Analysis.Scalar.Inequalities

/-!
# The weighted sum of the frequencies of the modes of a perturbation is finite

The frequency seminorm of a perturbation sums over the modes a weight times a frequency times
`|v_ι|²`, and the velocity itself need not be square integrable.
`Breakdown.Coercive.FrequencySeminorm.Internal.weightedFrequency_lt_top` shows that
`Σ_ι ∫∫ (|ι₁| + |ι₂|) wt |v_ι|²` is finite for a perturbation with period `P > 0` and a continuous
weight `wt ≥ 0` with `wt ≤ B` and `|y|² wt ≤ B`. It assumes three node propositions on the modes,
and `NavierStokes.Unforced.Cert.CoerciveField` and `NavierStokes.Unforced.Cert.CoercivePieceField`
deduce that the frequency seminorm is finite.

## Motivation

The norm of the multiplier field is controlled by the frequency seminorm, the sum over the
modes of the weight `muW` times the absolute shifted frequency times `|v_ι|²`; is this sum
finite for a perturbation, whose velocity need not be square integrable? This module proves a
finiteness statement that implies it, for the coercive chain; the certificate and cell chains
reach it too (question `unforced`).

## The idea

A mode `ι = (ι₁, ι₂)` has the time frequency `2π ι₁/P` and the angular order `ι₂`. The
transport equation of a perturbation, `(1/P) ∂σv + ½ v + ½ (y·∇)v = g`, gives for each mode
`((2π ι₁/P)² + ¼) |v_ι|² = |g_ι - ½ G_ι y|²`, so `ι₁² |v_ι|²` is bounded by `|g_ι|²` and
`|y|² |G_ι|²`. The derivative in the angle gives `ι₂² |v_ι|² ≤ 2 |v_ι|² + 2 |y|² |G_ι|²`. With a
weight `wt` such that `wt ≤ B` and `|y|² wt ≤ B`, the product `(ι₁² + ι₂²) wt |v_ι|²` is at
most a constant times `|g_ι|² + |G_ι|² + |v_ι|²/(1 + |y|²)`. The square sum identity sums the
right side over the modes to `∫∫ |g|² + |G|² + |v|²/(1 + |y|²)`, which is finite for a
perturbation. Since `|n| ≤ n²` for integers, the sum with `|ι₁| + |ι₂|` is finite too.

## Main results

* **all** `Breakdown.Coercive.FrequencySeminorm.Internal.weightedFrequency_lt_top`: under
  `ModeSquareSumHolds`, `ModeDerivativeHolds` and `ModeRotationHolds`, for a perturbation with
  period `P > 0` and a continuous weight `wt ≥ 0` with `wt ≤ B` and `|y|² wt ≤ B`,
  `Σ_ι ∫∫ (|ι₁| + |ι₂|) wt |v_ι|²` is finite.
* **all** `Breakdown.Coercive.FrequencySeminorm.Internal.weightedFrequencySq_lt_top`: the same
  with `ι₁² + ι₂²` in place of `|ι₁| + |ι₂|`.
* **general lemma** `Breakdown.Coercive.FrequencySeminorm.Internal.cnormSq_sub_half_le`:
  `|a - ½ M y|² ≤ 2 |a|² + ½ |y|² |M|²` for a complex vector `a` and a complex matrix `M`.

There are 3 further lemmas.

## Relations

The two bounds of a mode are
`Breakdown.Coercive.FrequencySeminorm.Internal.transport_mode_normSq` of
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminormTransport` and
`Breakdown.Coercive.FrequencySeminorm.Internal.angular_mode_bound` of
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminormAngular`; the finiteness of
`∫∫ |v|²/(1 + |y|²)` is from `NavierStokes.Unforced.Cert.CoerciveFrequencySeminormWeight`.
`NavierStokes.Unforced.Cert.CoerciveField` and `NavierStokes.Unforced.Cert.CoercivePieceField`
use `weightedFrequency_lt_top` to show that the frequency seminorm of a perturbation is
finite, and `NavierStokes.Unforced.Cert.CoerciveFrequencySeminormBound` makes the bound
quantitative.

The module uses the shared lemmas `PDE.Analysis.add_mul_mul_le_of_mul_le` of
`PDE.Analysis.Scalar.Inequalities`, and `PDE.Analysis.abs_intCast_le_intCast_sq` of
`PDE.Analysis.Scalar.Discrete`.

The module uses the shared lemmas `Breakdown.dampedField` of `NavierStokes.Unforced.Space.Coord`.

## What stays open

The three node hypotheses on the modes are proved in other modules. Nothing else is assumed
beyond the bounds of the weight.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace FrequencySeminorm

namespace Internal

open Breakdown.Coercive.Internal.FieldModes

/-- `|a - ½ M y|² ≤ 2 |a|² + ½ |y|² |M|²` for a complex vector `a` and a complex matrix `M`. -/
theorem cnormSq_sub_half_le (a : Fin 3 → ℂ) (M : Fin 3 × Fin 3 → ℂ) (y : Space) :
    cnormSq (fun i => a i - (1 / 2 : ℂ) * ∑ j : Fin 3, M (i, j) * ((y j : ℝ) : ℂ)) ≤
      2 * cnormSq a + 1 / 2 * ‖y‖ ^ 2 * cnormSq M := by
  have hy : ‖y‖ ^ 2 = ∑ j : Fin 3, y j ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have hrow : ∀ i : Fin 3, ‖∑ j : Fin 3, M (i, j) * ((y j : ℝ) : ℂ)‖ ^ 2 ≤
      (∑ j : Fin 3, ‖M (i, j)‖ ^ 2) * ‖y‖ ^ 2 := by
    intro i
    rw [hy]
    have h1 : ‖∑ j : Fin 3, M (i, j) * ((y j : ℝ) : ℂ)‖ ≤ ∑ j : Fin 3, ‖M (i, j)‖ * |y j| := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖M (i, j)‖) (fun j => |y j|)
    simp only [sq_abs] at h2
    calc _ ≤ (∑ j : Fin 3, ‖M (i, j)‖ * |y j|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
  have hcomp : ∀ i : Fin 3, ‖a i - (1 / 2 : ℂ) * ∑ j : Fin 3, M (i, j) * ((y j : ℝ) : ℂ)‖ ^ 2 ≤
      2 * ‖a i‖ ^ 2 + 1 / 2 * ((∑ j : Fin 3, ‖M (i, j)‖ ^ 2) * ‖y‖ ^ 2) := by
    intro i
    have h := hrow i
    set s := ∑ j : Fin 3, M (i, j) * ((y j : ℝ) : ℂ)
    have h3 : ‖a i - (1 / 2 : ℂ) * s‖ ≤ ‖a i‖ + 1 / 2 * ‖s‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      norm_num
    have h4 : 0 ≤ ‖a i - (1 / 2 : ℂ) * s‖ := norm_nonneg _
    have h5 := mul_le_mul h3 h3 h4 (by positivity)
    nlinarith [norm_nonneg (a i), norm_nonneg s, sq_nonneg (‖a i‖ - 1 / 2 * ‖s‖)]
  unfold cnormSq
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ i : Fin 3, (2 * ‖a i‖ ^ 2 + 1 / 2 * ((∑ j : Fin 3, ‖M (i, j)‖ ^ 2) * ‖y‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ => hcomp i
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
        ring

/-- If `ModeSquareSumHolds`, `ModeDerivativeHolds` and `ModeRotationHolds` hold, then
`Σ_ι ∫∫ (ι₁² + ι₂²) wt |v_ι|²` is finite. This is for a perturbation `(v, G, H, g)` with period
`P > 0` and a continuous weight `wt ≥ 0` with `wt ≤ B` and `|y|² wt ≤ B` for some `B`. Here
`v_ι = modeVel ι v σ y`, and the integrals are over one period and `ℝ³`. -/
theorem weightedFrequencySq_lt_top (hP : ModeSquareSumHolds) (hD : ModeDerivativeHolds)
    (hR : ModeRotationHolds) {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) (hP0 : 0 < P) (wt : Space → ℝ)
    (hwt0 : ∀ y, 0 ≤ wt y) (_hwtc : Continuous wt) (hwtB : ∃ B, ∀ y, wt y ≤ B ∧ ‖y‖ ^ 2 * wt y ≤ B) :
    ∑' ι : ℤ × ℤ, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
      ENNReal.ofReal (((ι.1 : ℝ) ^ 2 + (ι.2 : ℝ) ^ 2) * wt y * cnormSq (modeVel ι v σ y)) < ⊤ := by
  obtain ⟨B, hB⟩ := hwtB
  have hB0 : 0 ≤ B := (hwt0 0).trans (hB 0).1
  have hpi : 0 < Real.pi := Real.pi_pos
  set K : ℝ := (P / (2 * Real.pi)) ^ 2 with hK
  have hK0 : 0 ≤ K := sq_nonneg _
  set C : ℝ := B * (2 * K + 4) with hC
  have hC0 : 0 ≤ C := mul_nonneg hB0 (by linarith)
  have hXm : AEStronglyMeasurable (fun z : ℝ × Space => dampedField v z.1 z.2) volume := by
    have hc : Continuous (fun z : ℝ × Space => (Real.sqrt (1 + ‖z.2‖ ^ 2))⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) fun z => ?_
      exact (Real.sqrt_pos.2 (by positivity)).ne'
    exact hc.aestronglyMeasurable.smul hv.measurable_velocity
  have hXp : IsTimePeriodic (dampedField v) := fun σ y => by
    unfold dampedField
    rw [hv.periodic_velocity σ y]
  have hX2 : periodLIntegral (fun σ y => ‖dampedField v σ y‖ ^ 2) < ⊤ := by
    simp only [norm_dampedField_sq]
    exact weighted_velocity_lt_top hv
  have eg := hP.1 g hv.measurable_derivative hv.periodic_derivative hv.derivative_finite
  have eG := hP.2.1 G hv.measurable_gradient hv.periodic_gradient hv.gradient_finite
  have eX := hP.1 (dampedField v) hXm hXp hX2
  have hmode : ∀ ι : ℤ × ℤ, (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
      ENNReal.ofReal (((ι.1 : ℝ) ^ 2 + (ι.2 : ℝ) ^ 2) * wt y * cnormSq (modeVel ι v σ y))) ≤
      ENNReal.ofReal C * ((∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι g σ y)))
        + (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeGrad ι G σ y)))
        + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
          ENNReal.ofReal (cnormSq (modeVel ι (dampedField v) σ y))) := by
    intro ι
    have ma : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (cnormSq (modeVel ι g z.1 z.2))) slab :=
      (continuous_cnormSq.measurable.comp_aemeasurable
        (aemeasurable_modeVel hv.measurable_derivative ι)).ennreal_ofReal
    have mb : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (cnormSq (modeGrad ι G z.1 z.2))) slab :=
      (continuous_cnormSq.measurable.comp_aemeasurable
        (aemeasurable_modeGrad hv.measurable_gradient ι)).ennreal_ofReal
    have mc : AEMeasurable (fun z : ℝ × Space =>
        ENNReal.ofReal (cnormSq (modeVel ι (dampedField v) z.1 z.2))) slab :=
      (continuous_cnormSq.measurable.comp_aemeasurable (aemeasurable_modeVel hXm ι)).ennreal_ofReal
    have h1 := transport_mode_normSq hP hD hR hv hP0 ι
    have h2 := angular_mode_bound hP hD hR hv hP0 ι
    have hpt : ∀ᵐ z ∂slab, ENNReal.ofReal (((ι.1 : ℝ) ^ 2 + (ι.2 : ℝ) ^ 2) * wt z.2 *
        cnormSq (modeVel ι v z.1 z.2)) ≤
        ENNReal.ofReal C * (ENNReal.ofReal (cnormSq (modeVel ι g z.1 z.2))
          + ENNReal.ofReal (cnormSq (modeGrad ι G z.1 z.2))
          + ENNReal.ofReal (cnormSq (modeVel ι (dampedField v) z.1 z.2))) := by
      rw [slab_eq]
      refine ae_restrict_of_ae ?_
      filter_upwards [h1, h2] with z hz1 hz2
      have ha := cnorm_nonneg (modeVel ι v z.1 z.2)
      have hb := cnorm_nonneg (modeVel ι g z.1 z.2)
      have hc := cnorm_nonneg (modeGrad ι G z.1 z.2)
      rw [← ENNReal.ofReal_add hb hc, ← ENNReal.ofReal_add (add_nonneg hb hc) (cnorm_nonneg _),
        ← ENNReal.ofReal_mul hC0, cnormSq_modeVel_dampedField]
      apply ENNReal.ofReal_le_ofReal
      have hs := cnormSq_sub_half_le (modeVel ι g z.1 z.2) (modeGrad ι G z.1 z.2) z.2
      have ht : (2 * Real.pi * ι.1 / P) ^ 2 * cnormSq (modeVel ι v z.1 z.2) ≤
          2 * cnormSq (modeVel ι g z.1 z.2) + 1 / 2 * ‖z.2‖ ^ 2 * cnormSq (modeGrad ι G z.1 z.2) := by
        nlinarith
      have hKι : K * (2 * Real.pi * ι.1 / P) ^ 2 = (ι.1 : ℝ) ^ 2 := by
        rw [hK]
        field_simp
      have h1' : (ι.1 : ℝ) ^ 2 * cnormSq (modeVel ι v z.1 z.2) ≤
          K * (2 * cnormSq (modeVel ι g z.1 z.2) + 1 / 2 * ‖z.2‖ ^ 2 * cnormSq (modeGrad ι G z.1 z.2)) := by
        rw [← hKι, mul_assoc]
        exact mul_le_mul_of_nonneg_left ht hK0
      exact add_mul_mul_le_of_mul_le ha hb hc (sq_nonneg ‖z.2‖) hK0 (hwt0 z.2) (hB z.2).1 (hB z.2).2 h1' hz2
    have hae := Measure.ae_ae_of_ae_prod hpt
    calc _ ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal C *
            (ENNReal.ofReal (cnormSq (modeVel ι g σ y)) + ENNReal.ofReal (cnormSq (modeGrad ι G σ y))
              + ENNReal.ofReal (cnormSq (modeVel ι (dampedField v) σ y))) :=
          lintegral_mono_ae (hae.mono fun σ hσ => lintegral_mono_ae hσ)
      _ = ENNReal.ofReal C * ∫⁻ z, (ENNReal.ofReal (cnormSq (modeVel ι g z.1 z.2))
            + ENNReal.ofReal (cnormSq (modeGrad ι G z.1 z.2))
            + ENNReal.ofReal (cnormSq (modeVel ι (dampedField v) z.1 z.2))) ∂slab := by
          have hF : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal C *
              (ENNReal.ofReal (cnormSq (modeVel ι g z.1 z.2))
                + ENNReal.ofReal (cnormSq (modeGrad ι G z.1 z.2))
                + ENNReal.ofReal (cnormSq (modeVel ι (dampedField v) z.1 z.2)))) slab :=
            ((ma.add mb).add mc).const_mul _
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact (lintegral_prod _ hF).symm
      _ = _ := by
          have mab : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (cnormSq (modeVel ι g z.1 z.2))
              + ENNReal.ofReal (cnormSq (modeGrad ι G z.1 z.2))) slab := ma.add mb
          have e1 : ∫⁻ z, (ENNReal.ofReal (cnormSq (modeVel ι g z.1 z.2))
              + ENNReal.ofReal (cnormSq (modeGrad ι G z.1 z.2))
              + ENNReal.ofReal (cnormSq (modeVel ι (dampedField v) z.1 z.2))) ∂slab =
              (∫⁻ z, (ENNReal.ofReal (cnormSq (modeVel ι g z.1 z.2))
                + ENNReal.ofReal (cnormSq (modeGrad ι G z.1 z.2))) ∂slab)
              + ∫⁻ z, ENNReal.ofReal (cnormSq (modeVel ι (dampedField v) z.1 z.2)) ∂slab :=
            lintegral_add_left' mab _
          have e2 : ∫⁻ z, (ENNReal.ofReal (cnormSq (modeVel ι g z.1 z.2))
              + ENNReal.ofReal (cnormSq (modeGrad ι G z.1 z.2))) ∂slab =
              (∫⁻ z, ENNReal.ofReal (cnormSq (modeVel ι g z.1 z.2)) ∂slab)
              + ∫⁻ z, ENNReal.ofReal (cnormSq (modeGrad ι G z.1 z.2)) ∂slab :=
            lintegral_add_left' ma _
          rw [e1, e2, lintegral_prod _ ma, lintegral_prod _ mb, lintegral_prod _ mc]
  refine lt_of_le_of_lt (tsum_le_tsum hmode) ?_
  rw [ENNReal.tsum_mul_left, tsum_add, tsum_add, ← eg, ← eG, ← eX]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hv.derivative_finite, hv.gradient_finite⟩, hX2⟩)

/-- If `ModeSquareSumHolds`, `ModeDerivativeHolds` and `ModeRotationHolds` hold, then
`Σ_ι ∫∫ (|ι₁| + |ι₂|) wt |v_ι|²` is finite. This is for a perturbation `(v, G, H, g)` with period
`P > 0` and a continuous weight `wt ≥ 0` with `wt ≤ B` and `|y|² wt ≤ B` for some `B`. Here
`v_ι = modeVel ι v σ y`, and the integrals are over one period and `ℝ³`. -/
theorem weightedFrequency_lt_top (hP : ModeSquareSumHolds) (hD : ModeDerivativeHolds)
    (hR : ModeRotationHolds) {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) (hP0 : 0 < P) (wt : Space → ℝ)
    (hwt0 : ∀ y, 0 ≤ wt y) (hwtc : Continuous wt) (hwtB : ∃ B, ∀ y, wt y ≤ B ∧ ‖y‖ ^ 2 * wt y ≤ B) :
    ∑' ι : ℤ × ℤ, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
      ENNReal.ofReal ((|(ι.1 : ℝ)| + |(ι.2 : ℝ)|) * wt y * cnormSq (modeVel ι v σ y)) < ⊤ := by
  refine lt_of_le_of_lt ?_ (weightedFrequencySq_lt_top hP hD hR hv hP0 wt hwt0 hwtc hwtB)
  refine tsum_le_tsum fun ι => lintegral_mono fun σ => lintegral_mono fun y => ?_
  apply ENNReal.ofReal_le_ofReal
  have hc : 0 ≤ wt y * cnormSq (modeVel ι v σ y) :=
    mul_nonneg (hwt0 y) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h1 := abs_intCast_le_intCast_sq ι.1
  have h2 := abs_intCast_le_intCast_sq ι.2
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (add_le_add h1 h2) hc

end Internal

end FrequencySeminorm

end Coercive

end Breakdown
