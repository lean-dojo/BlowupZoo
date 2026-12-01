/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedNodes
import PDE.Analysis.Complex.Definitions
import PDE.Analysis.LinearAlgebra.InnerProduct
import PDE.Analysis.Scalar.Powers.Basic

/-!
# From a held solution with vanishing force to a weak profile, extended certificate

Where the multipliers of the extra forces vanish, the profile plus the perturbation must be shown to
be a weak profile. `Breakdown.Cert.extendedSigmaProfileOfHeldHolds_of` derives from three node
propositions that a held solution `(f, κ)` of an extended certificate with `d.multiplier q + κ = 0`
gives `P`, `W`, `G`, `H`, `C` with `IsSigmaProfile P W G H C`. The proof takes `W = d.profile q + v`
for a reading `(v, G, H)` of the perturbation. `Breakdown.extended_certificate_orbit_proved` passes
it to the fixed point chain.

## Motivation

Once a parameter is found at which the multipliers of the extra forces vanish, the profile plus
the perturbation has to be shown to be a weak profile: measurable, periodic, with weak first
and second derivatives, divergence free, with the bounds of the energy class, a weak solution,
and not zero. This module collects these properties for an extended certificate. It serves the
fixed point argument that leads from an extended certificate to a weak profile
(question `unforced`); the chains certificate and cell reach it.

## The idea

Take a reading `(v, G, H)` of the perturbation `freeInv (d.period q) f` that has a weak
gradient at every time, zero divergence, `∫|v|⁶` and `∫|G|²` bounded uniformly in time, and
`H` square integrable over a period. The candidate is `W = W^a + v` with gradient `∇W^a + G`
and second derivative `H_a + H`, where `H_a` is the weak second derivative of the certificate.
The profile is `C¹`, so its gradient is a weak gradient. The decay clauses
`|W^a| ≤ C/(1 + |y|)`, `|∇W^a| ≤ C/(1 + |y|)²`, `|H_a| ≤ C/(1 + |y|)³` make `|W^a|⁶`, `|∇W^a|²`
and `|H_a|²` integrable on `ℝ³`, and `|a + b|ⁿ ≤ 2ⁿ(|a|ⁿ + |b|ⁿ)` adds the bounds. The weak
equation and the nonvanishing are two other nodes.

## Main results

* **all** `Breakdown.Cert.extendedSigmaProfileOfHeldHolds_of`: the proposition
  `ExtendedSigmaProfileOfHeldHolds`. For every extended certificate `d`, every `q` in
  `d.params` and every held solution `(f, κ)` at `q` with `d.multiplier q + κ = 0`, there are
  `P`, `W`, `G`, `H`, `C` with `IsSigmaProfile P W G H C`. The proof takes `P = d.period q` and
  `W = d.profile q + v`. Hypotheses: `SliceReadingHolds`, `ExtendedHeldWeakEquationHolds`,
  `ExtendedHeldNonzeroHolds`.
* **all** `Breakdown.Cert.Internal.ExtendedSigmaProfileOfHeld.sixth_bound`,
  `Breakdown.Cert.Internal.ExtendedSigmaProfileOfHeld.grad_bound`: if `∫|v(σ)|⁶ ≤ B` and
  `∫|G(σ)|² ≤ B` for all `σ`, then `∫|W^a + v|⁶ ≤ 2⁶ (∫ C⁶ (1 + |y|)⁻⁶ + max B 0)` and
  `∫|∇W^a + G|² ≤ 2² (∫ C² (1 + |y|)⁻⁴ + max B 0)` at every time, with `C = d.decay`.
* **all** `Breakdown.Cert.Internal.ExtendedSigmaProfileOfHeld.secondDeriv_finite_of_period`: if
  `H` is square integrable over a period, so is `d.profileSecondDeriv q + H`.
* **all** `Breakdown.Cert.Internal.ExtendedSigmaProfileOfHeld.weak_secondDeriv_sum`,
  `Breakdown.Cert.Internal.ExtendedSigmaProfileOfHeld.divergence_sum`: the sum of the two
  second derivatives is a weak derivative of the sum of the gradients, and the sum of the
  gradients has zero trace almost everywhere.
* **general lemma** `Breakdown.Cert.Internal.isWeakGradient_of_contDiff` (in
  `NavierStokes.Unforced.Space.Calculus`), `Breakdown.isWeakGradient_add` (in
  `NavierStokes.Unforced.Space.Coord`): the derivative of a `C¹` field on `ℝ³` is a weak gradient,
  and weak gradients add.
* **general lemma** `Breakdown.Cert.Internal.ExtendedSigmaProfileOfHeld.lintegral_le_of_decay`: for
  `c ≥ 0` and `r > 3`, the lower integral of `c (1 + |y|)^(-r)` over `ℝ³` is at most its
  integral, a real number.

The other 11 public declarations are pointwise bounds of the profile and elementary
inequalities.

## Relations

`Breakdown.IsSigmaProfile` is defined in `NavierStokes.Unforced.Cert.StConclusion`. The three
hypotheses are proved by `Breakdown.Cert.sliceReadingHolds_of`,
`Breakdown.Cert.extendedHeldWeakEquationHolds_of` and
`Breakdown.Cert.extendedHeldNonzeroHolds_of`. In `Breakdown.Cert.extended_normal_orbit_of_nodes`
the result is rescaled in time by `Breakdown.weakPeriodicSimilarityProfileExists_of_sigma` of
`NavierStokes.Unforced.Cert.Rescale`. The first form of a certificate has the same statement in
`NavierStokes.Unforced.Cert.SigmaProfileOfHeld`.

## What stays open

The three propositions are hypotheses here; other modules prove them. The statement starts from
a held solution with `d.multiplier q + κ = 0`; that one exists is the node
`Breakdown.Cert.ExtendedExistsZeroHeldHolds`. The decay of the profile is a clause of the
certificate.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

namespace Internal.ExtendedSigmaProfileOfHeld

theorem continuous_decay (c r : ℝ) : Continuous fun y : Space => c * (1 + ‖y‖) ^ (-r) :=
  continuous_const.mul ((continuous_const.add continuous_norm).rpow_const
    fun y => Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg y)).ne')

theorem lintegral_norm_add_pow_le {E : Type*} [NormedAddCommGroup E] {a b : Space → E}
    {D : Space → ℝ} (hD : Continuous D) (n : ℕ) (haD : ∀ y, ‖a y‖ ^ n ≤ D y) :
    ∫⁻ y, ENNReal.ofReal (‖a y + b y‖ ^ n) ≤
      ENNReal.ofReal (2 ^ n) * (∫⁻ y, ENNReal.ofReal (D y))
        + ENNReal.ofReal (2 ^ n) * ∫⁻ y, ENNReal.ofReal (‖b y‖ ^ n) := by
  calc ∫⁻ y, ENNReal.ofReal (‖a y + b y‖ ^ n)
      ≤ ∫⁻ y, (ENNReal.ofReal (2 ^ n) * ENNReal.ofReal (D y)
          + ENNReal.ofReal (2 ^ n) * ENNReal.ofReal (‖b y‖ ^ n)) := by
        refine lintegral_mono fun y => ?_
        have hDy : 0 ≤ D y := (by positivity : (0 : ℝ) ≤ ‖a y‖ ^ n).trans (haD y)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
        refine ENNReal.ofReal_le_ofReal ((norm_add_pow_le _ _ n).trans ?_)
        gcongr
        exact haD y
    _ = _ := by
        have hm : Measurable fun y => ENNReal.ofReal (2 ^ n) * ENNReal.ofReal (D y) :=
          (hD.measurable.ennreal_ofReal).const_mul _
        rw [lintegral_add_left hm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- For `c ≥ 0` and `r > 3`, the lower integral of `c (1 + |y|)^(-r)` over `ℝ³` is at most its
integral, a real number. -/
theorem lintegral_le_of_decay {c r : ℝ} (hc : 0 ≤ c) (hr : 3 < r) :
    ∫⁻ y : Space, ENNReal.ofReal (c * (1 + ‖y‖) ^ (-r)) ≤
      ENNReal.ofReal (∫ y : Space, c * (1 + ‖y‖) ^ (-r)) := by
  have hi : Integrable (fun y : Space => c * (1 + ‖y‖) ^ (-r)) :=
    (integrable_one_add_norm (by simpa [finrank_euclideanSpace] using hr)).const_mul c
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => by positivity)]

variable {k : ℕ} {d : ExtendedCertificateData k}

theorem profile_sixth (hd : IsExtendedCertificate d) {q : Fin k → ℝ} (hq : q ∈ d.params) (σ : ℝ)
    (y : Space) : ‖d.profile q σ y‖ ^ 6 ≤ d.decay ^ 6 * (1 + ‖y‖) ^ (-(6 : ℝ)) := by
  have h := (hd.profile_decay q hq σ y).1
  exact pow_le_pow_mul_rpow_neg 1 6 (norm_nonneg _) (norm_nonneg _) (by norm_num) (by simpa using h)

theorem profile_secondDeriv_sq (hd : IsExtendedCertificate d) {q : Fin k → ℝ} (hq : q ∈ d.params) (σ : ℝ)
    (y : Space) : ‖d.profileSecondDeriv q σ y‖ ^ 2 ≤ d.decay ^ 2 * (1 + ‖y‖) ^ (-(6 : ℝ)) :=
  pow_le_pow_mul_rpow_neg 3 2 (norm_nonneg _) (norm_nonneg _) (by norm_num) (hd.profile_decay q hq σ y).2.2

theorem sixth_bound (hd : IsExtendedCertificate d) {q : Fin k → ℝ} (hq : q ∈ d.params)
    {v : VelField} {B : ℝ} (hB : ∀ σ, ∫⁻ y, ENNReal.ofReal (‖v σ y‖ ^ 6) ≤ ENNReal.ofReal B)
    (σ : ℝ) :
    ∫⁻ y, ENNReal.ofReal (‖d.profile q σ y + v σ y‖ ^ 6) ≤
      ENNReal.ofReal (2 ^ 6 * (∫ y : Space, d.decay ^ 6 * (1 + ‖y‖) ^ (-(6 : ℝ)))
        + 2 ^ 6 * max B 0) := by
  have hD := decay_nonneg hd hq
  have hK : 0 ≤ ∫ y : Space, d.decay ^ 6 * (1 + ‖y‖) ^ (-(6 : ℝ)) :=
    integral_decay_nonneg _ _ (by positivity)
  refine (lintegral_norm_add_pow_le (b := v σ) (continuous_decay _ _) 6
    (profile_sixth hd hq σ)).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num)]
  gcongr
  · exact lintegral_le_of_decay (by positivity) (by norm_num)
  · exact (hB σ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

theorem grad_bound (hd : IsExtendedCertificate d) {q : Fin k → ℝ} (hq : q ∈ d.params)
    {G : GradField} {B : ℝ} (hB : ∀ σ, ∫⁻ y, ENNReal.ofReal (‖G σ y‖ ^ 2) ≤ ENNReal.ofReal B)
    (σ : ℝ) :
    ∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (d.profile q σ) y + G σ y‖ ^ 2) ≤
      ENNReal.ofReal (2 ^ 2 * (∫ y : Space, d.decay ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ)))
        + 2 ^ 2 * max B 0) := by
  have hD := decay_nonneg hd hq
  have hK : 0 ≤ ∫ y : Space, d.decay ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ)) :=
    integral_decay_nonneg _ _ (by positivity)
  refine (lintegral_norm_add_pow_le (b := G σ) (continuous_decay _ _) 2
    (sq_fderiv_le hd hq σ)).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num)]
  gcongr
  · exact lintegral_le_of_decay (by positivity) (by norm_num)
  · exact (hB σ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

/-- For an extended certificate `d` and `q` in `d.params`, if `H` is square integrable over a
period, so is `d.profileSecondDeriv q + H`. -/
theorem secondDeriv_finite_of_period (hd : IsExtendedCertificate d) {q : Fin k → ℝ} (hq : q ∈ d.params)
    {H : SecondField} (hH : periodLIntegral (fun σ y => ‖H σ y‖ ^ 2) < ⊤) :
    (∫⁻ σ in Set.Icc 0 1, ∫⁻ y,
      ENNReal.ofReal (‖d.profileSecondDeriv q σ y + H σ y‖ ^ 2)) < ⊤ := by
  have hD := decay_nonneg hd hq
  have hslice : ∀ σ, ∫⁻ y, ENNReal.ofReal (‖d.profileSecondDeriv q σ y + H σ y‖ ^ 2)
      ≤ ENNReal.ofReal (2 ^ 2) * ENNReal.ofReal (∫ y : Space, d.decay ^ 2 * (1 + ‖y‖) ^ (-(6 : ℝ)))
        + ENNReal.ofReal (2 ^ 2) * ∫⁻ y, ENNReal.ofReal (‖H σ y‖ ^ 2) := by
    intro σ
    refine (lintegral_norm_add_pow_le (b := H σ) (continuous_decay _ _) 2
      (profile_secondDeriv_sq hd hq σ)).trans ?_
    gcongr
    exact lintegral_le_of_decay (by positivity) (by norm_num)
  refine (lintegral_mono hslice).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Real.volume_Icc]
  exact ENNReal.add_lt_top.2 ⟨by simp [ENNReal.mul_lt_top],
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH⟩

theorem weak_secondDeriv_sum (hd : IsExtendedCertificate d) {q : Fin k → ℝ} (hq : q ∈ d.params)
    {G : GradField} {H : SecondField} (σ : ℝ) (hσ : ∀ j : Fin 3,
      IsWeakGradient (fun y => G σ y (unitVector j)) (fun y => (H σ y).flip (unitVector j)))
    (j : Fin 3) :
    IsWeakGradient (fun y => (fderiv ℝ (d.profile q σ) y + G σ y) (unitVector j))
      (fun y => (d.profileSecondDeriv q σ y + H σ y).flip (unitVector j)) := by
  have e : (fun y => (d.profileSecondDeriv q σ y + H σ y).flip (unitVector j)) =
      fun y => (d.profileSecondDeriv q σ y).flip (unitVector j)
        + (H σ y).flip (unitVector j) := by
    funext y
    rw [ContinuousLinearMap.flip_add, add_apply]
  have e' : (fun y => (fderiv ℝ (d.profile q σ) y + G σ y) (unitVector j)) =
      fun y => fderiv ℝ (d.profile q σ) y (unitVector j) + G σ y (unitVector j) := by
    funext y
    rw [add_apply]
  rw [e, e']
  exact isWeakGradient_add (hd.profileSecondDeriv_weak q hq σ j) (hσ j)

theorem divergence_sum (hd : IsExtendedCertificate d) {q : Fin k → ℝ} (hq : q ∈ d.params)
    {G : GradField} (σ : ℝ) (hdiv : ∀ᵐ y, ∑ i : Fin 3, (G σ y (unitVector i)) i = 0) :
    ∀ᵐ y, ∑ i : Fin 3, ((fderiv ℝ (d.profile q σ) y + G σ y) (unitVector i)) i = 0 := by
  filter_upwards [hdiv] with y hy
  have h0 := hd.profile_divergence q hq σ y
  unfold divergenceAt at h0
  have e : ∀ i : Fin 3, ((fderiv ℝ (d.profile q σ) y + G σ y) (unitVector i)) i =
      (fderiv ℝ (d.profile q σ) y (unitVector i)) i + (G σ y (unitVector i)) i := fun i => by
    rw [add_apply, PiLp.add_apply]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, h0, hy, add_zero]

end Internal.ExtendedSigmaProfileOfHeld

open Internal.ExtendedSigmaProfileOfHeld in
/-- A held solution whose force vanishes gives a weak profile in the time variable of period one.
This is `ExtendedSigmaProfileOfHeldHolds`, derived from `SliceReadingHolds`,
`ExtendedHeldWeakEquationHolds` and `ExtendedHeldNonzeroHolds`: for an extended certificate and a
held solution at `q` with `d.multiplier q + κ = 0` there are `P`, `W`, `G`, `H`, `C` with
`IsSigmaProfile P W G H C`. The proof takes `P = d.period q` and `W = d.profile q + v` for a reading
`(v, G, H)` from `SliceReadingHolds`, bounds it with `sixth_bound`, `grad_bound` and
`secondDeriv_finite_of_period`, and gets the weak equation and the nonvanishing from the two other
hypotheses. -/
theorem extendedSigmaProfileOfHeldHolds_of (h1 : SliceReadingHolds)
    (h2 : ExtendedHeldWeakEquationHolds) (h3 : ExtendedHeldNonzeroHolds) :
    ExtendedSigmaProfileOfHeldHolds := by
  intro k d hd q hq f κ hf hκ
  obtain ⟨v, G, H, hr, hgrad, hdiv, ⟨B, hB⟩, hH⟩ := h1 (d.period q) (hd.period_pos q hq) f
  refine ⟨d.period q, fun σ y => d.profile q σ y + v σ y,
    fun σ y => fderiv ℝ (d.profile q σ) y + G σ y,
    fun σ y => d.profileSecondDeriv q σ y + H σ y,
    max (2 ^ 6 * (∫ y : Space, d.decay ^ 6 * (1 + ‖y‖) ^ (-(6 : ℝ))) + 2 ^ 6 * max B 0)
      (2 ^ 2 * (∫ y : Space, d.decay ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ))) + 2 ^ 2 * max B 0), ?_⟩
  exact
    { period_pos := hd.period_pos q hq
      measurable_velocity :=
        (profile_slice_smooth hd q).continuous.aestronglyMeasurable.add hr.measurable_velocity
      measurable_gradient := (measurable_fderiv_with_param ℝ (f := d.profile q)
        (profile_slice_smooth hd q).continuous).aestronglyMeasurable.add hr.measurable_gradient
      measurable_secondDeriv :=
        (hd.profileSecondDeriv_measurable q hq).add hr.measurable_second
      periodic := fun σ y => by
        rw [hd.profile_periodic q σ y, hr.periodic_velocity σ y]
      weak_gradient := fun σ => isWeakGradient_add
        (Internal.isWeakGradient_of_contDiff (profile_slice_contDiff hd q σ)) (hgrad σ)
      weak_secondDeriv := by
        filter_upwards [hr.weak_second] with σ hσ j
        exact weak_secondDeriv_sum hd hq σ hσ j
      divergence_free := fun σ => divergence_sum hd hq σ (hdiv σ)
      sixth_power := fun σ =>
        (sixth_bound hd hq (fun σ => (hB σ).1) σ).trans
          (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      gradient_bound := fun σ =>
        (grad_bound hd hq (fun σ => (hB σ).2) σ).trans
          (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      secondDeriv_finite := secondDeriv_finite_of_period hd hq hH
      weak_equation := fun φ hφ => h2 d hd q hq f κ hf hκ v G H hr φ hφ
      nonzero := h3 d hd q hq f κ hf v G H hr }

end Breakdown.Cert
