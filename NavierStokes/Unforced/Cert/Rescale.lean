/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.StConclusion
public import Mathlib
import PDE.Analysis.Fourier.HilbertTransform.Dilation
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# From the time of period one to the time of the profile

The fixed point of a certificate works in a time `σ` of period one, and a weak profile is stated in
the time `s = Pσ` of period `P`. The main result is
`Breakdown.weakPeriodicSimilarityProfileExists_of_sigma`: if `IsSigmaProfile P W G H C` holds, then
`WeakPeriodicSimilarityProfileExists` holds, with the fields `W(s/P, y)`, `G(s/P, y)`, `H(s/P, y)`
and the period `P`. `NavierStokes.Unforced.Cert.Assembly` and
`NavierStokes.Unforced.Cert.ExtendedAssembly` use it as the last step of their assembly theorems.

## Motivation

The fixed point of a certificate works in a time `σ` in which every field has period one;
the period `P` enters as the coefficient `1/P` of the time derivative. A weak profile is
stated in the time `s = Pσ`, with period `P`. This module makes the change of variable. It is
the last step of the chain certificate and of its extended form (question `unforced`).

## The idea

Put `W'(s, y) = W(s/P, y)`, and the same for `G` and `H`. The conditions of `IsSigmaProfile`
at a fixed time carry over at once. For a test field `φ` the integrand of the weak equation
of `W'` at `(s, y)` is the integrand of `IsSigmaProfile` for the test field `φ(Pσ, y)` at
`(s/P, y)`. The map `(s, y) ↦ (s/P, y)` multiplies the measure by a constant, so
integrability and the vanishing of the integral carry over. The isometry of the weak profile
is the identity.

## Main results

* **all** `Breakdown.weakPeriodicSimilarityProfileExists_of_sigma`: if
  `IsSigmaProfile P W G H C` holds, then `WeakPeriodicSimilarityProfileExists` holds. The
  witnesses are `W(s/P, y)`, `G(s/P, y)`, `H(s/P, y)`, the period `P`, the identity and `C`.
* **all** `Breakdown.Internal.Rescale.weakSimilarityIntegrand_eq`: the identity of the two
  integrands, for `P ≠ 0`.
* **all** `Breakdown.Internal.Rescale.isSpaceTimeTestField_comp`: if `φ` is a divergence-free
  test field on space-time and `P ≠ 0`, then so is `(σ, y) ↦ φ(Pσ, y)`.
* **general lemma** `Breakdown.Internal.Rescale.integral_timeScale`,
  `Breakdown.Internal.Rescale.integrable_timeScale_iff`: for `c ≠ 0`,
  `∫ f(cs, y) = |c⁻¹| ∫ f`, and `f(cs, y)` is integrable if and only if `f` is.

Five further declarations, the homeomorphism `timeScale` and four lemmas on the image of the
measure, are steps of these proofs.

## Relations

`Breakdown.IsSigmaProfile` and `Breakdown.sigmaSimilarityIntegrand` are defined in
`NavierStokes.Unforced.Cert.StConclusion`, and `Breakdown.WeakPeriodicSimilarityProfileExists`
and `Breakdown.weakSimilarityIntegrand` in `NavierStokes.Unforced.Defs`. The theorem is the
last step of `Breakdown.Cert.certificate_orbit_of_nodes` and of
`Breakdown.Cert.extended_certificate_orbit_of_nodes`.

The proofs use `PDE.Analysis.quasiMeasurePreserving_real_dilation` of PDEAtlas
(`PDE.Analysis.Fourier.HilbertTransform.Dilation`), which is imported for the proofs only, so that
no other module sees it.

The module uses the shared lemmas `PDE.Analysis.setLIntegral_Icc_inv_mul` of
`PDE.Analysis.MeasureTheory.Lintegral`.

## What stays open

Nothing: the implication holds for all data that satisfy `IsSigmaProfile`. That such data
exist is the content of the fixed point, and it rests on a certificate.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Internal.Rescale

def timeScale (c : ℝ) (hc : c ≠ 0) : ℝ × Space ≃ₜ ℝ × Space :=
  (Homeomorph.mulLeft₀ c hc).prodCongr (Homeomorph.refl Space)

theorem measurableEmbedding_timeScale (c : ℝ) (hc : c ≠ 0) :
    MeasurableEmbedding (fun z : ℝ × Space => (c * z.1, z.2)) :=
  (timeScale c hc).toMeasurableEquiv.measurableEmbedding

theorem map_timeScale (c : ℝ) (hc : c ≠ 0) :
    Measure.map (fun z : ℝ × Space => (c * z.1, z.2)) volume
      = ENNReal.ofReal |c⁻¹| • (volume : Measure (ℝ × Space)) := by
  rw [Measure.volume_eq_prod]
  have h : (fun z : ℝ × Space => (c * z.1, z.2)) = Prod.map (c * ·) id := rfl
  rw [h, ← Measure.map_prod_map _ _ (measurable_const_mul c) measurable_id,
    Real.map_volume_mul_left hc, Measure.map_id, Measure.prod_smul_left]

theorem quasiMeasurePreserving_timeScale (c : ℝ) (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun z : ℝ × Space => (c * z.1, z.2)) volume volume :=
  ⟨(measurableEmbedding_timeScale c hc).measurable.aemeasurable, by
    rw [map_timeScale c hc]; exact Measure.smul_absolutelyContinuous⟩

theorem integrable_timeScale_iff (c : ℝ) (hc : c ≠ 0) (f : ℝ × Space → ℝ) :
    Integrable (fun z : ℝ × Space => f (c * z.1, z.2)) ↔ Integrable f := by
  have h := (measurableEmbedding_timeScale c hc).integrable_map_iff (g := f) (μ := volume)
  rw [map_timeScale c hc, integrable_smul_measure (by simp [hc]) ENNReal.ofReal_ne_top] at h
  exact h.symm

theorem integral_timeScale (c : ℝ) (hc : c ≠ 0) (f : ℝ × Space → ℝ) :
    ∫ z : ℝ × Space, f (c * z.1, z.2) = |c⁻¹| * ∫ z, f z := by
  rw [← (measurableEmbedding_timeScale c hc).integral_map, map_timeScale c hc,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

/-- For `P ≠ 0`, the integrand of the weak equation in the time `s = Pσ` equals the integrand in the
time `σ` at the rescaled point. That is, `weakSimilarityIntegrand` of `W(s/P, y)`, `G(s/P, y)` and
`φ` at `(s, y)` equals `sigmaSimilarityIntegrand P W G` of the test field `φ(Pσ, y)` at `(s/P, y)`.
-/
theorem weakSimilarityIntegrand_eq {P : ℝ} (hP : P ≠ 0) (W : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (φ : ℝ → Space → Space) (z : ℝ × Space) :
    weakSimilarityIntegrand (fun s y => W (P⁻¹ * s) y) (fun s y => G (P⁻¹ * s) y) φ z
      = sigmaSimilarityIntegrand P W G (fun σ y => φ (P * σ) y) (P⁻¹ * z.1, z.2) := by
  have hs : P * (P⁻¹ * z.1) = z.1 := by field_simp
  have hd : deriv (fun σ => φ (P * σ) z.2) (P⁻¹ * z.1) = P • deriv (fun t => φ t z.2) z.1 := by
    have h := deriv_comp_mul_left P (fun t => φ t z.2) (P⁻¹ * z.1)
    rw [hs] at h
    exact h
  have hφ : (fun y => φ (P * (P⁻¹ * z.1)) y) = φ z.1 := by rw [hs]
  simp only [weakSimilarityIntegrand, sigmaSimilarityIntegrand, hd, hφ, inner_smul_right]
  field_simp

/-- If `φ` is a divergence-free test field on space-time and `P ≠ 0`, then so is
`(σ, y) ↦ φ(Pσ, y)`. -/
theorem isSpaceTimeTestField_comp {P : ℝ} (hP : P ≠ 0) {φ : ℝ → Space → Space}
    (hφ : IsSpaceTimeTestField φ) : IsSpaceTimeTestField (fun σ y => φ (P * σ) y) := by
  refine ⟨?_, ?_, fun s y => hφ.2.2 (P * s) y⟩
  · exact hφ.1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  · exact hφ.2.1.comp_homeomorph (timeScale P hP)

end Internal.Rescale

open Internal.Rescale in
/-- A profile in the time of period one gives a weak profile in the time of period `P`. If
`IsSigmaProfile P W G H C` holds, then `WeakPeriodicSimilarityProfileExists` holds, with the fields
`W(s/P, y)`, `G(s/P, y)`, `H(s/P, y)`, the period `P`, the identity as isometry and the constant
`C`. The proof carries the conditions at a fixed time over directly, and for the weak equation it
tests `IsSigmaProfile` with `φ(Pσ, y)` (`isSpaceTimeTestField_comp`), identifies the integrands by
`weakSimilarityIntegrand_eq`, and changes variables with `integrable_timeScale_iff` and
`integral_timeScale`. -/
theorem weakPeriodicSimilarityProfileExists_of_sigma {P C : ℝ} {W : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (h : IsSigmaProfile P W G H C) : WeakPeriodicSimilarityProfileExists := by
  have hP := h.period_pos
  have hP0 : P ≠ 0 := hP.ne'
  have hPi : P⁻¹ ≠ 0 := inv_ne_zero hP0
  refine ⟨fun s y => W (P⁻¹ * s) y, fun s y => G (P⁻¹ * s) y, fun s y => H (P⁻¹ * s) y, P,
    LinearIsometryEquiv.refl ℝ Space, C, hP, ?_, ?_, ?_, ?_, fun s => h.weak_gradient _,
    ?_, fun s => h.divergence_free _, fun s => h.sixth_power _, fun s => h.gradient_bound _,
    ?_, ?_, ?_⟩
  · exact h.measurable_velocity.comp_quasiMeasurePreserving (quasiMeasurePreserving_timeScale _ hPi)
  · exact h.measurable_gradient.comp_quasiMeasurePreserving (quasiMeasurePreserving_timeScale _ hPi)
  · exact h.measurable_secondDeriv.comp_quasiMeasurePreserving (quasiMeasurePreserving_timeScale _ hPi)
  · intro s y
    have hs : P⁻¹ * (s + P) = P⁻¹ * s + 1 := by rw [mul_add, inv_mul_cancel₀ hP0]
    simp only [hs, h.periodic]
    rfl
  · exact (PDE.Analysis.quasiMeasurePreserving_real_dilation hPi).ae h.weak_secondDeriv
  · rw [setLIntegral_Icc_inv_mul hP (fun σ => ∫⁻ y, ENNReal.ofReal (‖H σ y‖ ^ 2))]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.secondDeriv_finite
  · intro φ hφ
    have hψ := h.weak_equation _ (isSpaceTimeTestField_comp hP0 hφ)
    have hfun : weakSimilarityIntegrand (fun s y => W (P⁻¹ * s) y) (fun s y => G (P⁻¹ * s) y) φ
        = fun z => sigmaSimilarityIntegrand P W G (fun σ y => φ (P * σ) y) (P⁻¹ * z.1, z.2) :=
      funext (weakSimilarityIntegrand_eq hP0 W G φ)
    rw [hfun, integrable_timeScale_iff _ hPi, integral_timeScale _ hPi, hψ.2, mul_zero]
    exact ⟨hψ.1, rfl⟩
  · intro hW
    apply h.nonzero
    filter_upwards [(quasiMeasurePreserving_timeScale P hP0).ae hW] with z hz
    simpa [inv_mul_cancel_left₀ hP0] using hz

end Breakdown
