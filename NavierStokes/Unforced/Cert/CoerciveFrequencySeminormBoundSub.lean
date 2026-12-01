/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof
public import NavierStokes.Unforced.Cert.CoerciveSmoothIsPerturbation
public import NavierStokes.Unforced.Cert.CoerciveModeL2
import PDE.Analysis.Integration.CompactPairing

/-!
# The difference of two perturbations is a perturbation

Two perturbations with the same period `P` can be subtracted: the defining conditions of a
perturbation are linear, and its integrability conditions pass to differences.
`Breakdown.Coercive.FrequencyBound.isPerturbation_sub` states it for `u - v` with the differences of
the gradients, second derivatives and transport fields, and with the empty set of symmetries. So no
symmetry is claimed for the difference. `NavierStokes.Unforced.Cert.CoerciveFrequencySeminormBound`
and `NavierStokes.Unforced.Cert.CoerciveDensityPassage` apply it to a perturbation and its smooth
approximants.

## Motivation

The coercive estimate of a certificate is proved first for smooth perturbations and then passed
to all perturbations along a smooth approximation (question `unforced`). That passage applies
bounds to the difference of a perturbation and its approximant. This module shows that such a
difference is again a perturbation, and collects the lemmas on integrals over one period that
the proof needs. The coercive and the cell chains reach it.

## The idea

A perturbation (`IsPerturbation Γ P v G H g`) is a field `v(σ, y)` of period one in `σ` with a
weak gradient `G`, a weak second derivative `H` and a field `g` that equals
`(1/P) ∂_σ v + ½ v + ½ (y·∇) v` in the weak sense. It is divergence free, `v(σ)` is in `L⁶` for
almost every `σ`, and `G`, the trace of `H` and `g` are square integrable over one period.
Measurability, periodicity, the weak derivatives and the zero divergence are linear conditions,
so they pass to `u - v` at once. The integrability conditions follow from
`‖a - b‖⁶ ≤ 64 (‖a‖⁶ + ‖b‖⁶)` and `‖a - b‖² ≤ 2 ‖a‖² + 2 ‖b‖²`. The weak transport identity may
be subtracted because each of its four integrals converges: a field of period one that is
square integrable over a period is locally integrable, and a locally integrable field has an
integrable inner product with a continuous field of compact support. The difference is stated
with the empty set of symmetries, so no symmetry is claimed for it.

## Main results

* **all** `Breakdown.Coercive.FrequencyBound.isPerturbation_sub`: if `u` and `v` are
  perturbations with the same period `P`, for any two sets of symmetries, then `u - v` with the
  differences of the gradients, of the second derivatives and of the transport fields is a
  perturbation with the empty set of symmetries.
* **definition** `Breakdown.Coercive.FrequencyBound.Internal.testTransport`: for a field `φ`,
  the field `-(1/P) ∂_s φ - φ - ½ (y·∇) φ`, which is the factor of `v` in the weak transport
  identity. For a smooth `φ` of compact support it is continuous with compact support
  (`testTransport_continuous`, `testTransport_hasCompactSupport`).

There are 8 further lemmas: the pointwise inequalities for differences, the continuity of
`matSq` and `secondDerivTrace`, and a finiteness criterion for integrals over one period.

## Relations

The proof uses `Breakdown.Coercive.perturbationLocalIntegrabilityHolds_proof` of
`NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof`: the velocity of a perturbation is
locally integrable. `Breakdown.Coercive.FrequencyBound.isPerturbation_sub` is used in
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminormBound` and in
`NavierStokes.Unforced.Cert.CoerciveDensityPassage`. The integrability lemma for inner products
is used in `NavierStokes.Unforced.CertCell.AssemblyPressureFlip`.

The module uses the shared lemmas `Breakdown.weak_sub` of `NavierStokes.Unforced.Space.Coord`,
`Breakdown.locallyIntegrable_of_periodic` of `NavierStokes.Unforced.Cert.CoerciveBordered`, and
`MeasureTheory.LocallyIntegrable.integrable_inner_right_of_hasCompactSupport` of `NavierStokes.Unforced.Space.Measure`.

## What stays open

Nothing: the lemmas are proved in full generality as stated. The theorem keeps no symmetry of
the two perturbations.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace FrequencyBound

namespace Internal

open Breakdown.Coercive.Internal.SmoothIsPerturbation

/-- For a field `φ`, the field `-(1/P) ∂_s φ - φ - ½ (y·∇) φ`, which is the factor of a perturbation
`v` in its weak transport identity. For a smooth `φ` of compact support it is continuous with
compact support (`testTransport_continuous`, `testTransport_hasCompactSupport`). -/
def testTransport (P : ℝ) (φ : ℝ → Space → Space) (z : ℝ × Space) : Space :=
  -(1 / P) • deriv (fun s => φ s z.2) z.1 - φ z.1 z.2 - (1 / 2 : ℝ) • fderiv ℝ (φ z.1) z.2 z.2

theorem testTransport_continuous (P : ℝ) {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestVector φ) :
    Continuous (testTransport P φ) := by
  have h1 := (time_contDiff (u := φ) hφ.1).continuous
  have h2 := ((grad_contDiff (u := φ) hφ.1).continuous).clm_apply continuous_snd
  unfold testTransport
  exact ((h1.const_smul (-(1 / P))).sub (hφ.1.continuous)).sub (h2.const_smul (1 / 2 : ℝ))

theorem testTransport_hasCompactSupport (P : ℝ) {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestVector φ) :
    HasCompactSupport (testTransport P φ) := by
  have hJ : HasCompactSupport (joint φ) := hφ.2
  have hD : HasCompactSupport (fderiv ℝ (joint φ)) := hJ.fderiv (𝕜 := ℝ)
  have h1 : ContDiff ℝ 1 (joint φ) := hφ.1.of_le (by simp)
  have hsub : Function.support (testTransport P φ) ⊆
      Function.support (joint φ) ∪ Function.support (fderiv ℝ (joint φ)) := by
    intro z hz
    by_contra hn
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
    apply hz
    unfold testTransport
    rw [deriv_line h1, fderiv_slice h1, hn.2]
    have h0 : φ z.1 z.2 = 0 := hn.1
    simp [h0]
  refine (hJ.union hD).of_isClosed_subset (isClosed_tsupport _) ?_
  exact closure_minimal (hsub.trans (Set.union_subset_union (subset_tsupport _) (subset_tsupport _)))
    ((isClosed_tsupport _).union (isClosed_tsupport _))

end Internal

open Breakdown.Coercive.FrequencyBound.Internal

/-- The difference `u - v` of two perturbations with the same period `P` is a perturbation with the
empty set of symmetries. Its gradient, second derivative and transport field are the differences of
those of `u` and `v`, and the symmetry sets of `u` and `v` are arbitrary. -/
theorem isPerturbation_sub {Γ₁ Γ₂ : Set Symmetry} {P : ℝ} {u v : ℝ → Space → Space}
    {Gu G : ℝ → Space → (Space →L[ℝ] Space)} {Hu H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {gu g : ℝ → Space → Space} (hu : IsPerturbation Γ₁ P u Gu Hu gu) (hv : IsPerturbation Γ₂ P v G H g) :
    IsPerturbation ∅ P (fun σ y => u σ y - v σ y) (fun σ y => Gu σ y - G σ y)
      (fun σ y => Hu σ y - H σ y) (fun σ y => gu σ y - g σ y) := by
  obtain ⟨hul, -, -⟩ := perturbationLocalIntegrabilityHolds_proof Γ₁ P u Gu Hu gu hu
  obtain ⟨hvl, -, -⟩ := perturbationLocalIntegrabilityHolds_proof Γ₂ P v G H g hv
  have hgul := locallyIntegrable_of_periodic hu.measurable_derivative hu.periodic_derivative
    hu.derivative_finite
  have hgl := locallyIntegrable_of_periodic hv.measurable_derivative hv.periodic_derivative
    hv.derivative_finite
  have mG : ∀ {A : ℝ → Space → (Space →L[ℝ] Space)},
      AEStronglyMeasurable (fun z : ℝ × Space => A z.1 z.2) volume →
      AEStronglyMeasurable (fun z : ℝ × Space => matSq (A z.1 z.2)) volume := fun h =>
    continuous_entrySq.comp_aestronglyMeasurable h
  have mV : ∀ {X : ℝ → Space → Space}, AEStronglyMeasurable (fun z : ℝ × Space => X z.1 z.2) volume →
      AEStronglyMeasurable (fun z : ℝ × Space => ‖X z.1 z.2‖ ^ 2) volume := fun h => h.norm.pow 2
  have mT : ∀ {A : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)},
      AEStronglyMeasurable (fun z : ℝ × Space => A z.1 z.2) volume →
      AEStronglyMeasurable (fun z : ℝ × Space => ‖secondDerivTrace (A z.1 z.2)‖ ^ 2) volume := fun h =>
    (continuous_secondDerivTrace.comp_aestronglyMeasurable h).norm.pow 2
  refine
    { measurable_velocity := hu.measurable_velocity.sub hv.measurable_velocity
      measurable_gradient := hu.measurable_gradient.sub hv.measurable_gradient
      measurable_secondDeriv := hu.measurable_secondDeriv.sub hv.measurable_secondDeriv
      measurable_derivative := hu.measurable_derivative.sub hv.measurable_derivative
      periodic_velocity := fun σ y => by
        show u (σ + 1) y - v (σ + 1) y = u σ y - v σ y
        rw [hu.periodic_velocity, hv.periodic_velocity]
      periodic_gradient := fun σ y => by
        show Gu (σ + 1) y - G (σ + 1) y = Gu σ y - G σ y
        rw [hu.periodic_gradient, hv.periodic_gradient]
      periodic_secondDeriv := fun σ y => by
        show Hu (σ + 1) y - H (σ + 1) y = Hu σ y - H σ y
        rw [hu.periodic_secondDeriv, hv.periodic_secondDeriv]
      periodic_derivative := fun σ y => by
        show gu (σ + 1) y - g (σ + 1) y = gu σ y - g σ y
        rw [hu.periodic_derivative, hv.periodic_derivative]
      weak_gradient := ?_
      weak_secondDeriv := ?_
      divergence_free := ?_
      sixth_power := ?_
      gradient_finite := ?_
      sumSecondPartials_finite := ?_
      derivative_finite := ?_
      transport := ?_
      invariant := ?_ }
  · filter_upwards [hu.weak_gradient, hv.weak_gradient] with σ h1 h2
    exact weak_sub h1 h2
  · filter_upwards [hu.weak_secondDeriv, hv.weak_secondDeriv] with σ h1 h2 j
    have h := weak_sub (h1 j) (h2 j)
    have e1 : (fun y => Gu σ y (unitVector j) - G σ y (unitVector j)) =
        fun y => (Gu σ y - G σ y) (unitVector j) := by
      funext y
      rw [sub_apply]
    have e2 : (fun y => (Hu σ y).flip (unitVector j) - (H σ y).flip (unitVector j)) =
        fun y => (Hu σ y - H σ y).flip (unitVector j) := by
      funext y
      ext x
      simp
    rw [e1, e2] at h
    exact h
  · filter_upwards [hu.divergence_free, hv.divergence_free] with σ h1 h2
    filter_upwards [h1, h2] with y hy1 hy2
    simp only [sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib, hy1, hy2, sub_zero]
  · have s1 := AEStronglyMeasurable.prodMk_left (μ := (volume : Measure ℝ)) (ν := (volume : Measure Space))
      hu.measurable_velocity
    have s2 := AEStronglyMeasurable.prodMk_left (μ := (volume : Measure ℝ)) (ν := (volume : Measure Space))
      hv.measurable_velocity
    filter_upwards [hu.sixth_power, hv.sixth_power, s1, s2] with σ h1 h2 m1 m2
    have hpt : ∀ y, ENNReal.ofReal (‖u σ y - v σ y‖ ^ 6) ≤
        ENNReal.ofReal 64 * (ENNReal.ofReal (‖u σ y‖ ^ 6) + ENNReal.ofReal (‖v σ y‖ ^ 6)) := by
      intro y
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (sixth_sub_le _ _)
    calc (∫⁻ y, ENNReal.ofReal (‖u σ y - v σ y‖ ^ 6))
        ≤ ∫⁻ y, ENNReal.ofReal 64 * (ENNReal.ofReal (‖u σ y‖ ^ 6) + ENNReal.ofReal (‖v σ y‖ ^ 6)) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal 64 * ((∫⁻ y, ENNReal.ofReal (‖u σ y‖ ^ 6)) + ∫⁻ y, ENNReal.ofReal (‖v σ y‖ ^ 6)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' (m1.norm.aemeasurable.pow_const 6).ennreal_ofReal]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨h1, h2⟩)
  · exact periodLIntegral_lt_top_of_two (a := fun σ y => matSq (Gu σ y)) (b := fun σ y => matSq (G σ y))
      (fun σ y => matSq_sub_le _ _) (fun σ y => matSq_nonneg _)
      (fun σ y => matSq_nonneg _) (mG hu.measurable_gradient) (mG hv.measurable_gradient)
      hu.gradient_finite hv.gradient_finite
  · refine periodLIntegral_lt_top_of_two (a := fun σ y => ‖secondDerivTrace (Hu σ y)‖ ^ 2)
      (b := fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2) (fun σ y => ?_) (fun σ y => sq_nonneg _)
      (fun σ y => sq_nonneg _) (mT hu.measurable_secondDeriv) (mT hv.measurable_secondDeriv)
      hu.sumSecondPartials_finite hv.sumSecondPartials_finite
    show ‖secondDerivTrace (Hu σ y - H σ y)‖ ^ 2 ≤ _
    rw [secondDerivTrace_sub]
    exact sq_norm_sub_le _ _
  · exact periodLIntegral_lt_top_of_two (a := fun σ y => ‖gu σ y‖ ^ 2) (b := fun σ y => ‖g σ y‖ ^ 2)
      (fun σ y => sq_norm_sub_le _ _) (fun σ y => sq_nonneg _)
      (fun σ y => sq_nonneg _) (mV hu.measurable_derivative) (mV hv.measurable_derivative)
      hu.derivative_finite hv.derivative_finite
  · intro φ hφ
    have hTc := testTransport_continuous P hφ
    have hTs := testTransport_hasCompactSupport P hφ
    have hφc : Continuous (fun z : ℝ × Space => φ z.1 z.2) := hφ.1.continuous
    have iu := MeasureTheory.LocallyIntegrable.integrable_inner_right_of_hasCompactSupport hul hTc hTs
    have iv := MeasureTheory.LocallyIntegrable.integrable_inner_right_of_hasCompactSupport hvl hTc hTs
    have igu := MeasureTheory.LocallyIntegrable.integrable_inner_right_of_hasCompactSupport hgul hφc hφ.2
    have ig := MeasureTheory.LocallyIntegrable.integrable_inner_right_of_hasCompactSupport hgl hφc hφ.2
    have tu := hu.transport φ hφ
    have tv := hv.transport φ hφ
    unfold testTransport at iu iv
    simp only [inner_sub_left]
    rw [integral_sub iu iv, integral_sub igu ig, tu, tv]
  · intro γ hγ
    simp at hγ

end FrequencyBound

end Coercive

end Breakdown
