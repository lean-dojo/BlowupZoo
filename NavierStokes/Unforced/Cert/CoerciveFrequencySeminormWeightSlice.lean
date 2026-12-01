/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveFrequencySeminormWeightSmooth
public import NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof
public import NavierStokes.Unforced.FreqTr.Realization
public import PDE.Analysis.Complex.Definitions

/-!
# A Hardy inequality with the weight `1/(1 + |y|²)` for a weakly differentiable field

A time slice of a perturbation has only a weak gradient, and the weighted `L²` bound of a
perturbation is an inequality for each slice. The main result is
`Breakdown.Coercive.FrequencySeminorm.Internal.slice_weighted_sq_le`: if `F` is the weak gradient of
`f` on `ℝ³`, the trace of `F` is zero almost everywhere, and `∫ |f|⁶` and `∫ |F|²` are finite, then
`∫ |f|²/(1 + |y|²) ≤ 4 ∫ |F|²`. `NavierStokes.Unforced.Cert.CoerciveFrequencySeminormWeight` uses
it.

## Motivation

The weighted `L²` bound of a perturbation is an inequality for each time slice, and a slice has
only a weak gradient. This module proves the inequality `∫ |f|²/(1 + |y|²) ≤ 4 ∫ |∇f|²` for such
a field on `ℝ³`. It serves the coercive estimate of a certificate (question `unforced`), in the
proof that the frequency seminorm of a perturbation is finite. The certificate, coercive and
cell chains reach it.

## The idea

For a test field (smooth, of compact support, divergence free) the inequality follows from the
scalar inequality of `NavierStokes.Unforced.Cert.CoerciveFrequencySeminormWeightSmooth`, applied
to the three components. The space `Freq.X` is the homogeneous Sobolev space of order one of
divergence-free fields, written on the Fourier side, and its elements are limits of test
fields. The map `Freq.velocity` from `Freq.X` to `L⁶` is continuous, so along a subsequence the
velocities converge almost everywhere, and Fatou's lemma gives
`∫ |velocity x|²/(1 + |y|²) ≤ 4 ‖x‖²` for every `x`. A divergence-free field `f` in `L⁶` whose
weak gradient `F` is in `L²` is the velocity of an element `x` with `‖x‖² = ∫ |F|²`
(`slice_embed`). This gives the inequality for `f`.

## Main results

* **general lemma** `Breakdown.Coercive.FrequencySeminorm.Internal.weighted_sq_le_grad_test`: for a
  test field `φ`, `∫ |φ|²/(1 + |y|²) ≤ 4 ∫ Σᵢ |∂ᵢφ|²`.
* **general lemma** `Breakdown.Coercive.FrequencySeminorm.Internal.weighted_sq_le_velocity_norm`:
  for every `x` in `Freq.X`, `∫ |velocity x|²/(1 + |y|²) ≤ 4 ‖x‖²`.
* **general lemma** `Breakdown.Coercive.FrequencySeminorm.Internal.slice_weighted_sq_le`: if `F` is
  the weak gradient of `f`, the trace of `F` is zero almost everywhere, `∫ |f|⁶ < ∞` and
  `∫ |F|² < ∞`, then `∫ |f|²/(1 + |y|²) ≤ 4 ∫ |F|²`.
* **general lemma** `Breakdown.Coercive.FrequencySeminorm.Internal.integrable_of_vanish_field`: a
  continuous function that vanishes outside the support of a field of compact support is
  integrable.

## Relations

The module uses `Breakdown.Coercive.FrequencySeminorm.Internal.weighted_sq_le_grad_smooth`, the
density of test fields in `Freq.X` (`Breakdown.Freq.testDense_holds`,
`Breakdown.Freq.testSpan_holds`), the velocity map `Breakdown.Freq.velocity`, and
`Breakdown.Coercive.Internal.PerturbationFacts.slice_embed` of
`NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof`. The last lemma is used in
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminormWeight`.

## What stays open

Nothing: the lemmas are proved in full generality as stated. The constant `4` is not claimed to
be the best one.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace FrequencySeminorm

namespace Internal

open Filter Topology

/-- A continuous function that vanishes outside the support of a field of compact support is
integrable. -/
theorem integrable_of_vanish_field {φ : Space → Space} (hc : HasCompactSupport φ) {F : Space → ℝ}
    (hF : Continuous F) (h : ∀ y, y ∉ tsupport φ → F y = 0) : Integrable F :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.intro hc h)

/-- For a test field `φ`, `∫ |φ|²/(1 + |y|²) ≤ 4 ∫ Σᵢ |∂ᵢφ|²`. -/
theorem weighted_sq_le_grad_test {φ : Space → Space} (hφ : IsTestField φ) :
    ∫⁻ y, ENNReal.ofReal (‖φ y‖ ^ 2 * radialDamp y) ≤
      ENNReal.ofReal (4 * ∫ y, ∑ i : Fin 3, ‖fderiv ℝ φ y (unitVector i)‖ ^ 2) := by
  have hc := hφ.2.1
  have hcont : Continuous φ := hφ.1.continuous
  have hcomp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y => φ y i) := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hφ.1
  have hz : ∀ y, y ∉ tsupport φ → φ y = 0 ∧ fderiv ℝ φ y = 0 := fun y hy =>
    ⟨image_eq_zero_of_notMem_tsupport hy, fderiv_of_notMem_tsupport ℝ hy⟩
  have hsupp : ∀ i : Fin 3, HasCompactSupport (fun y => φ y i) := fun i =>
    HasCompactSupport.intro hc fun y hy => by simp [(hz y hy).1]
  have hder : ∀ i j : Fin 3, ∀ y, fderiv ℝ (fun y => φ y i) y (unitVector j) =
      fderiv ℝ φ y (unitVector j) i := by
    intro i j y
    have hd : DifferentiableAt ℝ φ y := hφ.1.differentiable (by simp) y
    have h := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp y hd.hasFDerivAt
    rw [show (fun y => φ y i) = (EuclideanSpace.proj i : Space →L[ℝ] ℝ) ∘ φ from rfl, h.fderiv]
    rfl
  have hH : ∀ i : Fin 3, ∫ y, φ y i ^ 2 * radialDamp y ≤
      4 * ∫ y, ∑ j : Fin 3, fderiv ℝ φ y (unitVector j) i ^ 2 := by
    intro i
    have := weighted_sq_le_grad_smooth (hcomp i) (hsupp i)
    simp only [hder] at this
    exact this
  have hcd : ∀ j : Fin 3, Continuous (fun y => fderiv ℝ φ y (unitVector j)) := fun j =>
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcw : Continuous radialDamp := contDiff_radialDamp.continuous
  have hi1 : Integrable (fun y => ‖φ y‖ ^ 2 * radialDamp y) :=
    integrable_of_vanish_field hc ((hcont.norm.pow 2).mul hcw) fun y hy => by simp [(hz y hy).1]
  have hi2 : ∀ i : Fin 3, Integrable (fun y => φ y i ^ 2 * radialDamp y) := fun i =>
    integrable_of_vanish_field hc ((((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp hcont).pow 2).mul hcw)
      fun y hy => by simp [(hz y hy).1]
  have hi3 : ∀ i : Fin 3, Integrable (fun y => ∑ j : Fin 3, fderiv ℝ φ y (unitVector j) i ^ 2) := fun i =>
    integrable_of_vanish_field hc (continuous_finsetSum _ fun j _ =>
      (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp (hcd j)).pow 2))
      fun y hy => by simp [(hz y hy).2]
  have e1 : ∫ y, ‖φ y‖ ^ 2 * radialDamp y = ∑ i : Fin 3, ∫ y, φ y i ^ 2 * radialDamp y := by
    rw [← integral_finsetSum _ fun i _ => hi2 i]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  have e2 : ∑ i : Fin 3, ∫ y, ∑ j : Fin 3, fderiv ℝ φ y (unitVector j) i ^ 2 =
      ∫ y, ∑ j : Fin 3, ‖fderiv ℝ φ y (unitVector j)‖ ^ 2 := by
    rw [← integral_finsetSum _ fun i _ => hi3 i]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (EuclideanSpace.real_norm_sq_eq _).symm
  rw [← ofReal_integral_eq_lintegral_ofReal hi1 (Eventually.of_forall fun y =>
    mul_nonneg (sq_nonneg _) (by unfold radialDamp; positivity))]
  apply ENNReal.ofReal_le_ofReal
  rw [e1, ← e2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hH i

/-- Every `x` in `Freq.X` satisfies `∫ |velocity x|²/(1 + |y|²) ≤ 4 ‖x‖²`. The proof approximates
`x` by test fields, for which `weighted_sq_le_grad_test` gives the inequality, passes to a
subsequence whose velocities converge almost everywhere, and applies Fatou's lemma. -/
theorem weighted_sq_le_velocity_norm (x : Freq.X) :
    ∫⁻ y, ENNReal.ofReal (‖(Freq.velocity x : Space → Space) y‖ ^ 2 * radialDamp y) ≤
      ENNReal.ofReal (4 * ‖x‖ ^ 2) := by
  obtain ⟨a, ha, hax⟩ := mem_closure_iff_seq_limit.1 (Freq.testDense_holds.2 x)
  choose φ hφ hφa using fun n => Freq.testSpan_holds (a n) (ha n)
  have hV : Tendsto (fun n => Freq.velocity (a n)) atTop (𝓝 (Freq.velocity x)) :=
    (Freq.velocity.continuous.tendsto x).comp hax
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hV).exists_seq_tendsto_ae
  have hcw : Continuous radialDamp := contDiff_radialDamp.continuous
  have hmeas : ∀ n, AEMeasurable (fun y => ENNReal.ofReal
      (‖(Freq.velocity (a (ns n)) : Space → Space) y‖ ^ 2 * radialDamp y)) := fun n =>
    (((Lp.aestronglyMeasurable _).norm.pow 2).mul hcw.aestronglyMeasurable).aemeasurable.ennreal_ofReal
  calc _ = ∫⁻ y, liminf (fun n => ENNReal.ofReal
          (‖(Freq.velocity (a (ns n)) : Space → Space) y‖ ^ 2 * radialDamp y)) atTop := by
        refine lintegral_congr_ae (hns.mono fun y hy => ?_)
        have ht : Tendsto (fun n => ENNReal.ofReal
            (‖(Freq.velocity (a (ns n)) : Space → Space) y‖ ^ 2 * radialDamp y)) atTop
            (𝓝 (ENNReal.ofReal (‖(Freq.velocity x : Space → Space) y‖ ^ 2 * radialDamp y))) :=
          ENNReal.tendsto_ofReal ((hy.norm.pow 2).mul_const _)
        exact ht.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal
          (‖(Freq.velocity (a (ns n)) : Space → Space) y‖ ^ 2 * radialDamp y)) atTop :=
        lintegral_liminf_le' hmeas
    _ ≤ liminf (fun n => ENNReal.ofReal (4 * ‖a (ns n)‖ ^ 2)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        have he := Freq.velocityDecay_holds _ (isDecayField_of_isTestField (hφ (ns n)))
        rw [← hφa (ns n)]
        calc _ = ∫⁻ y, ENNReal.ofReal (‖φ (ns n) y‖ ^ 2 * radialDamp y) :=
              lintegral_congr_ae (he.mono fun y hy => by simp only [hy])
          _ ≤ _ := weighted_sq_le_grad_test (hφ (ns n))
          _ = _ := by
              rw [Freq.embedNormLinear_holds.1 _ (isDecayField_of_isTestField (hφ (ns n)))]
    _ = ENNReal.ofReal (4 * ‖x‖ ^ 2) := by
        have ht : Tendsto (fun n => ENNReal.ofReal (4 * ‖a (ns n)‖ ^ 2)) atTop
            (𝓝 (ENNReal.ofReal (4 * ‖x‖ ^ 2))) :=
          ENNReal.tendsto_ofReal ((((hax.comp hmono.tendsto_atTop).norm).pow 2).const_mul 4)
        exact ht.liminf_eq

/-- A divergence-free field `f` on `ℝ³` with weak gradient `F` satisfies
`∫ |f|²/(1 + |y|²) ≤ 4 ∫ |F|²`. The hypotheses are that the trace of `F` is zero almost everywhere
and that `∫ |f|⁶` and `∫ matSq F` are finite. The proof writes `f` as the velocity of an element `x`
of `Freq.X` with `‖x‖² = ∫ matSq F`, by `Breakdown.Coercive.Internal.PerturbationFacts.slice_embed`,
and applies `weighted_sq_le_velocity_norm`. -/
theorem slice_weighted_sq_le {f : Space → Space} {F : Space → (Space →L[ℝ] Space)}
    (hg : IsWeakGradient f F) (hdiv : ∀ᵐ y, ∑ i : Fin 3, (F y (unitVector i)) i = 0)
    (h6 : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 6) < ⊤) (h2 : ∫⁻ y, ENNReal.ofReal (matSq (F y)) < ⊤) :
    ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2 / (1 + ‖y‖ ^ 2)) ≤ 4 * ∫⁻ y, ENNReal.ofReal (matSq (F y)) := by
  obtain ⟨x, hx1, hx2⟩ := Breakdown.Coercive.Internal.PerturbationFacts.slice_embed hg hdiv h6 h2
  calc _ = ∫⁻ y, ENNReal.ofReal (‖(Freq.velocity x : Space → Space) y‖ ^ 2 * radialDamp y) :=
        lintegral_congr_ae (hx1.mono fun y hy => by dsimp only; rw [hy, radialDamp, div_eq_mul_inv])
    _ ≤ ENNReal.ofReal (4 * ‖x‖ ^ 2) := weighted_sq_le_velocity_norm x
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), hx2, ENNReal.ofReal_ofNat]

end Internal

end FrequencySeminorm

end Coercive

end Breakdown
