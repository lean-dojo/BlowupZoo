/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.Nodes
import PDE.Analysis.Complex.Definitions
import PDE.Analysis.LinearAlgebra.InnerProduct
import PDE.Analysis.Scalar.Powers.Basic

/-!
# A held solution with vanishing total multiplier gives a profile in the time of period one

## Motivation

When the extra forces cancel at a parameter `p`, the approximate profile plus the
perturbation should be a weak profile. This module checks the conditions of `IsSigmaProfile`
for that sum. It serves the step "the weak profile" of the fixed point of a certificate
(question `unforced`), in the chain certificate.

## The idea

Take a reading `(v, G, H)` of the perturbation with the properties of `SliceReadingHolds`:
`G` is the weak gradient of `v` at every time, the trace of `G` vanishes, `v` is bounded in
`L⁶` and `G` in `L²` uniformly in time, and `H` is square integrable over a period. The
candidate is `W = profile + v` with the derivatives `∇profile + G` and `∇²profile + H`. The
profile is of class `C²` with `|∇ʲ profile| ≤ decay (1 + |y|)^(-1-j)`, so it is its own weak
derivative, and `|profile|⁶`, `|∇profile|²`, `|∇²profile|²` are integrable on `ℝ³`. The
inequality `|a + b|ⁿ ≤ 2ⁿ (|a|ⁿ + |b|ⁿ)` gives the bounds of the sums. The weak equation and
the fact that `W` is not zero are the two other hypotheses.

## Main results

* **all** `Breakdown.Cert.sigmaProfileOfHeldHolds_of`: from `SliceReadingHolds`,
  `HeldWeakEquationHolds` and `HeldNonzeroHolds`, the proposition `SigmaProfileOfHeldHolds`.
  For a certificate `d`, a parameter `p` of its box and a held solution `(f, κ)` with
  `d.multiplier p + κ = 0` there are `P`, `W`, `G`, `H`, `C` with `IsSigmaProfile P W G H C`.
  In the proof `P = d.period p` and `W` is the profile plus the velocity of the reading.
* **general lemma** `Breakdown.Cert.Internal.isWeakGradient_of_contDiff` (in
  `NavierStokes.Unforced.Space.Calculus`),
  `Breakdown.Cert.Internal.SigmaProfileOfHeld.isWeakGradient_column_of_contDiff`,
  `Breakdown.isWeakGradient_add` (in `NavierStokes.Unforced.Space.Coord`): the derivative of a `C¹`
  field is its weak gradient; the same for the columns of the derivative of a `C²` field; weak
  gradients add.
* **general lemma** `PDE.Analysis.norm_add_pow_le` (in `PDE.Analysis.LinearAlgebra.InnerProduct`),
  `Breakdown.Cert.Internal.SigmaProfileOfHeld.lintegral_norm_add_pow_le`: `‖a + b‖ⁿ ≤ 2ⁿ (‖a‖ⁿ +
  ‖b‖ⁿ)`, and its integrated form on `ℝ³` for a continuous `a`.
* **general lemma** `Breakdown.Cert.Internal.SigmaProfileOfHeld.lintegral_le_of_decay`: if
  `F(y) ≤ c (1 + |y|)^(-r)` with `c ≥ 0` and `r > 3`, then `∫ F ≤ ∫ c (1 + |y|)^(-r)`.
* **all** `Breakdown.Cert.Internal.SigmaProfileOfHeld.sixth_bound`,
  `Breakdown.Cert.Internal.SigmaProfileOfHeld.grad_bound`,
  `Breakdown.Cert.Internal.SigmaProfileOfHeld.secondDeriv_finite_of_period`: the bounds of
  `∫ |profile + v|⁶` and `∫ |∇profile + G|²` at every time, and the finiteness of
  `∫₀¹∫ |∇²profile + H|²`, from the same bounds for `v`, `G`, `H`.
* **all** `Breakdown.Cert.Internal.SigmaProfileOfHeld.weak_secondDeriv_sum`,
  `Breakdown.Cert.Internal.SigmaProfileOfHeld.divergence_sum`: the columns of `∇profile + G`
  have the weak gradients given by `∇²profile + H`, and the trace of `∇profile + G` vanishes
  almost everywhere.

Nine further lemmas are steps of these proofs.

## Relations

The propositions are stated in `NavierStokes.Unforced.Cert.Nodes` and `Breakdown.IsSigmaProfile`
in `NavierStokes.Unforced.Cert.StConclusion`. The hypotheses are proved by
`Breakdown.Cert.sliceReadingHolds_of`, `Breakdown.Cert.heldWeakEquationHolds_of` and
`Breakdown.Cert.heldNonzeroHolds_of`. `NavierStokes.Unforced.Cert.Main` passes the result to
`Breakdown.Cert.certificate_orbit_of_nodes`, which applies
`Breakdown.weakPeriodicSimilarityProfileExists_of_sigma` to it. `isWeakGradient_add` is used
by `NavierStokes.Unforced.CertCell.TailSquareModes`.

## What stays open

The three propositions are hypotheses here; other modules prove them. That a held solution
with `d.multiplier p + κ = 0` exists is `ExistsZeroHeldHolds`, which is proved from the
conditions of a certificate.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

namespace Internal.SigmaProfileOfHeld

theorem isWeakGradient_column_of_contDiff {f : Space → Space} (hf : ContDiff ℝ 2 f) (j : Fin 3) :
    IsWeakGradient (fun y => fderiv ℝ f y (unitVector j))
      (fun y => (fderiv ℝ (fderiv ℝ f) y).flip (unitVector j)) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hc : ContDiff ℝ 1 fun y => fderiv ℝ f y (unitVector j) := h1.clm_apply contDiff_const
  have h := isWeakGradient_of_contDiff hc
  have e : fderiv ℝ (fun y => fderiv ℝ f y (unitVector j)) =
      fun y => (fderiv ℝ (fderiv ℝ f) y).flip (unitVector j) := by
    funext y
    rw [fderiv_clm_apply ((h1.differentiable one_ne_zero) y) (differentiableAt_const _)]
    simp
  rwa [e] at h

theorem lintegral_norm_add_pow_le {E : Type*} [NormedAddCommGroup E] {a b : Space → E}
    (ha : Continuous a) (n : ℕ) :
    ∫⁻ y, ENNReal.ofReal (‖a y + b y‖ ^ n) ≤
      ENNReal.ofReal (2 ^ n) * (∫⁻ y, ENNReal.ofReal (‖a y‖ ^ n))
        + ENNReal.ofReal (2 ^ n) * ∫⁻ y, ENNReal.ofReal (‖b y‖ ^ n) := by
  calc ∫⁻ y, ENNReal.ofReal (‖a y + b y‖ ^ n)
      ≤ ∫⁻ y, (ENNReal.ofReal (2 ^ n) * ENNReal.ofReal (‖a y‖ ^ n)
          + ENNReal.ofReal (2 ^ n) * ENNReal.ofReal (‖b y‖ ^ n)) := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
        exact ENNReal.ofReal_le_ofReal (norm_add_pow_le _ _ n)
    _ = _ := by
        have hm : Measurable fun y => ENNReal.ofReal (2 ^ n) * ENNReal.ofReal (‖a y‖ ^ n) :=
          ((ha.norm.pow n).measurable.ennreal_ofReal).const_mul _
        rw [lintegral_add_left hm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem lintegral_le_of_decay {F : Space → ℝ} {c r : ℝ} (hc : 0 ≤ c) (hr : 3 < r)
    (hF : ∀ y, F y ≤ c * (1 + ‖y‖) ^ (-r)) :
    ∫⁻ y, ENNReal.ofReal (F y) ≤ ENNReal.ofReal (∫ y : Space, c * (1 + ‖y‖) ^ (-r)) := by
  have hi : Integrable (fun y : Space => c * (1 + ‖y‖) ^ (-r)) :=
    (integrable_one_add_norm (by simpa [finrank_euclideanSpace] using hr)).const_mul c
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => by positivity)]
  exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hF y)

variable {k : ℕ} {d : CertificateData k}

theorem decay_nonneg (hd : IsCertificate d) {p : Fin k → ℝ} (hp : p ∈ d.box) : 0 ≤ d.decay := by
  have h := hd.profile_decay p hp 0 0 0 (by norm_num)
  simp only [norm_zero, add_zero, one_pow, div_one] at h
  exact (norm_nonneg _).trans h

theorem profile_joint (hd : IsCertificate d) (p : Fin k → ℝ) :
    ContDiff ℝ 2 (fun z : ℝ × Space => d.profile p z.1 z.2) :=
  hd.profile_smooth.comp (contDiff_const.prodMk contDiff_id)

theorem profile_sixth (hd : IsCertificate d) {p : Fin k → ℝ} (hp : p ∈ d.box) (σ : ℝ) (y : Space) :
    ‖d.profile p σ y‖ ^ 6 ≤ d.decay ^ 6 * (1 + ‖y‖) ^ (-(6 : ℝ)) := by
  have h := hd.profile_decay p hp σ y 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero] at h
  exact pow_le_pow_mul_rpow_neg (0 + 1) 6 (norm_nonneg _) (norm_nonneg _) (by norm_num) h

theorem profile_secondDeriv_sq (hd : IsCertificate d) {p : Fin k → ℝ} (hp : p ∈ d.box) (σ : ℝ) (y : Space) :
    ‖fderiv ℝ (fderiv ℝ (d.profile p σ)) y‖ ^ 2 ≤ d.decay ^ 2 * (1 + ‖y‖) ^ (-(6 : ℝ)) := by
  have h := hd.profile_decay p hp σ y 2 le_rfl
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
  exact pow_le_pow_mul_rpow_neg (2 + 1) 2 (norm_nonneg _) (norm_nonneg _) (by norm_num) h

theorem sixth_bound (hd : IsCertificate d) {p : Fin k → ℝ} (hp : p ∈ d.box) {v : VelField}
    {B : ℝ} (hB : ∀ σ, ∫⁻ y, ENNReal.ofReal (‖v σ y‖ ^ 6) ≤ ENNReal.ofReal B) (σ : ℝ) :
    ∫⁻ y, ENNReal.ofReal (‖d.profile p σ y + v σ y‖ ^ 6) ≤
      ENNReal.ofReal (2 ^ 6 * (∫ y : Space, d.decay ^ 6 * (1 + ‖y‖) ^ (-(6 : ℝ))) + 2 ^ 6 * max B 0) := by
  have hD := decay_nonneg hd hp
  have hK : 0 ≤ ∫ y : Space, d.decay ^ 6 * (1 + ‖y‖) ^ (-(6 : ℝ)) :=
    integral_decay_nonneg _ _ (by positivity)
  refine (lintegral_norm_add_pow_le (b := v σ) (profile_contDiff hd p σ).continuous 6).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num)]
  gcongr
  · exact lintegral_le_of_decay (by positivity) (by norm_num) (profile_sixth hd hp σ)
  · exact (hB σ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

theorem grad_bound (hd : IsCertificate d) {p : Fin k → ℝ} (hp : p ∈ d.box) {G : GradField}
    {B : ℝ} (hB : ∀ σ, ∫⁻ y, ENNReal.ofReal (‖G σ y‖ ^ 2) ≤ ENNReal.ofReal B) (σ : ℝ) :
    ∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (d.profile p σ) y + G σ y‖ ^ 2) ≤
      ENNReal.ofReal (2 ^ 2 * (∫ y : Space, d.decay ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ))) + 2 ^ 2 * max B 0) := by
  have hD := decay_nonneg hd hp
  have hK : 0 ≤ ∫ y : Space, d.decay ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ)) :=
    integral_decay_nonneg _ _ (by positivity)
  refine (lintegral_norm_add_pow_le (b := G σ)
    ((profile_contDiff hd p σ).continuous_fderiv (by norm_num)) 2).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num)]
  gcongr
  · exact lintegral_le_of_decay (by positivity) (by norm_num) (profile_grad_sq hd hp σ)
  · exact (hB σ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

theorem secondDeriv_finite_of_period (hd : IsCertificate d) {p : Fin k → ℝ} (hp : p ∈ d.box) {H : SecondField}
    (hH : periodLIntegral (fun σ y => ‖H σ y‖ ^ 2) < ⊤) :
    (∫⁻ σ in Set.Icc 0 1, ∫⁻ y,
      ENNReal.ofReal (‖fderiv ℝ (fderiv ℝ (d.profile p σ)) y + H σ y‖ ^ 2)) < ⊤ := by
  have hD := decay_nonneg hd hp
  have hslice : ∀ σ, ∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (fderiv ℝ (d.profile p σ)) y + H σ y‖ ^ 2)
      ≤ ENNReal.ofReal (2 ^ 2) * ENNReal.ofReal (∫ y : Space, d.decay ^ 2 * (1 + ‖y‖) ^ (-(6 : ℝ)))
        + ENNReal.ofReal (2 ^ 2) * ∫⁻ y, ENNReal.ofReal (‖H σ y‖ ^ 2) := by
    intro σ
    have hc : Continuous (fderiv ℝ (fderiv ℝ (d.profile p σ))) :=
      ((profile_contDiff hd p σ).fderiv_right (m := 1) (by norm_num)).continuous_fderiv
        (by norm_num)
    refine (lintegral_norm_add_pow_le (b := H σ) hc 2).trans ?_
    gcongr
    exact lintegral_le_of_decay (by positivity) (by norm_num) (profile_secondDeriv_sq hd hp σ)
  refine (lintegral_mono hslice).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Real.volume_Icc]
  exact ENNReal.add_lt_top.2 ⟨by simp [ENNReal.mul_lt_top],
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH⟩

theorem weak_secondDeriv_sum (hd : IsCertificate d) (p : Fin k → ℝ) {G : GradField} {H : SecondField}
    (σ : ℝ) (hσ : ∀ j : Fin 3,
      IsWeakGradient (fun y => G σ y (unitVector j)) (fun y => (H σ y).flip (unitVector j)))
    (j : Fin 3) :
    IsWeakGradient (fun y => (fderiv ℝ (d.profile p σ) y + G σ y) (unitVector j))
      (fun y => (fderiv ℝ (fderiv ℝ (d.profile p σ)) y + H σ y).flip (unitVector j)) := by
  have e : (fun y => (fderiv ℝ (fderiv ℝ (d.profile p σ)) y + H σ y).flip (unitVector j)) =
      fun y => (fderiv ℝ (fderiv ℝ (d.profile p σ)) y).flip (unitVector j)
        + (H σ y).flip (unitVector j) := by
    funext y
    rw [ContinuousLinearMap.flip_add, add_apply]
  have e' : (fun y => (fderiv ℝ (d.profile p σ) y + G σ y) (unitVector j)) =
      fun y => fderiv ℝ (d.profile p σ) y (unitVector j) + G σ y (unitVector j) := by
    funext y
    rw [add_apply]
  rw [e, e']
  exact isWeakGradient_add (isWeakGradient_column_of_contDiff (profile_contDiff hd p σ) j) (hσ j)

theorem divergence_sum (hd : IsCertificate d) {p : Fin k → ℝ} (hp : p ∈ d.box) {G : GradField}
    (σ : ℝ) (hdiv : ∀ᵐ y, ∑ i : Fin 3, (G σ y (unitVector i)) i = 0) :
    ∀ᵐ y, ∑ i : Fin 3, ((fderiv ℝ (d.profile p σ) y + G σ y) (unitVector i)) i = 0 := by
  filter_upwards [hdiv] with y hy
  have h0 := hd.profile_divergence p hp σ y
  unfold divergenceAt at h0
  have e : ∀ i : Fin 3, ((fderiv ℝ (d.profile p σ) y + G σ y) (unitVector i)) i =
      (fderiv ℝ (d.profile p σ) y (unitVector i)) i + (G σ y (unitVector i)) i := fun i => by
    rw [add_apply, PiLp.add_apply]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, h0, hy, add_zero]

theorem measurable_secondDeriv_profile (hd : IsCertificate d) (p : Fin k → ℝ) :
    Measurable (fun z : ℝ × Space => fderiv ℝ (fderiv ℝ (d.profile p z.1)) z.2) := by
  have hjc : ContDiff ℝ 1 (fun z : ℝ × Space => fderiv ℝ (d.profile p z.1) z.2) :=
    ContDiff.fderiv (f := fun (z : ℝ × Space) (y : Space) => d.profile p z.1 y) (g := fun z => z.2)
      ((profile_joint hd p).comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd
      (by norm_num)
  have : CompleteSpace (Space →L[ℝ] Space) := FiniteDimensional.completeSpace ℝ _
  exact measurable_fderiv_with_param ℝ (f := fun σ y => fderiv ℝ (d.profile p σ) y) hjc.continuous

end Internal.SigmaProfileOfHeld

open Internal.SigmaProfileOfHeld in
theorem sigmaProfileOfHeldHolds_of (h1 : SliceReadingHolds) (h2 : HeldWeakEquationHolds)
    (h3 : HeldNonzeroHolds) : SigmaProfileOfHeldHolds := by
  intro k d hd p hp f κ hf hκ
  obtain ⟨v, G, H, hr, hgrad, hdiv, ⟨B, hB⟩, hH⟩ := h1 (d.period p) (hd.period_pos p hp) f
  refine ⟨d.period p, fun σ y => d.profile p σ y + v σ y,
    fun σ y => fderiv ℝ (d.profile p σ) y + G σ y,
    fun σ y => fderiv ℝ (fderiv ℝ (d.profile p σ)) y + H σ y,
    max (2 ^ 6 * (∫ y : Space, d.decay ^ 6 * (1 + ‖y‖) ^ (-(6 : ℝ))) + 2 ^ 6 * max B 0)
      (2 ^ 2 * (∫ y : Space, d.decay ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ))) + 2 ^ 2 * max B 0), ?_⟩
  exact
    { period_pos := hd.period_pos p hp
      measurable_velocity :=
        (profile_joint hd p).continuous.aestronglyMeasurable.add hr.measurable_velocity
      measurable_gradient := (measurable_fderiv_with_param ℝ (f := d.profile p)
        (profile_joint hd p).continuous).aestronglyMeasurable.add hr.measurable_gradient
      measurable_secondDeriv :=
        (measurable_secondDeriv_profile hd p).aestronglyMeasurable.add hr.measurable_second
      periodic := fun σ y => by
        rw [hd.profile_periodic p σ y, hr.periodic_velocity σ y]
      weak_gradient := fun σ => isWeakGradient_add
        (Internal.isWeakGradient_of_contDiff ((profile_contDiff hd p σ).of_le (by norm_num))) (hgrad σ)
      weak_secondDeriv := by
        filter_upwards [hr.weak_second] with σ hσ j
        exact weak_secondDeriv_sum hd p σ hσ j
      divergence_free := fun σ => divergence_sum hd hp σ (hdiv σ)
      sixth_power := fun σ =>
        (sixth_bound hd hp (fun σ => (hB σ).1) σ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      gradient_bound := fun σ =>
        (grad_bound hd hp (fun σ => (hB σ).2) σ).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      secondDeriv_finite := secondDeriv_finite_of_period hd hp hH
      weak_equation := fun φ hφ => h2 d hd p hp f κ hf hκ v G H hr φ hφ
      nonzero := h3 d hd p hp f κ hf v G H hr }

end Breakdown.Cert
