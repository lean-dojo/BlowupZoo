/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.RegularStatements
public import NavierStokes.Unforced.CertTorus.SymbolCurve
public import PDE.Analysis.Complex.Definitions

/-!
# The field of an orbit tends to zero at infinity, uniformly in time

For every orbit `w` and every `ε > 0` there is `R₀` with `‖orbitField w s y‖ ≤ ε` for all `s` and
all `‖y‖ ≥ R₀`: decay at infinity without a rate, uniform in the self-similar time.
`Breakdown.FarField.orbitTailOfSymbolCurve_holds` proves this proposition, `OrbitTail`, from
`OrbitHomSobolev`, `HomWiener` and `RotateSymbol`. At one time it is the lemma of Riemann and
Lebesgue, and the continuity of the symbol curve in `L¹` on one period `[0, P]` makes it uniform.
`Breakdown.FarField.smoothFieldOfOrbit_holds` of `NavierStokes.Unforced.CertTorus.SmoothFieldClosed`
uses it for the clause `tail` of `Breakdown.FarField.IsSmoothOrbitField`.

## Motivation

The first decay estimate for a profile needs a starting point without a rate: the field of
an orbit tends to zero as `|y| → ∞`, uniformly in the self-similar time. This is the
proposition `OrbitTail`. It serves the regularity of an orbit in the proof that a weak
profile gives a profile, on the way from a cell system to the statement on the torus
(question `unforced`).

## The idea

At a fixed time `t` the velocity symbol is integrable, so its inverse Fourier transform tends
to zero at infinity by the lemma of Riemann and Lebesgue: there is a radius beyond which the
field is at most `ε/2`. The difference of two fields is bounded by a constant times the `L¹`
distance of their symbols, and the symbol curve is continuous in `L¹`. Cover the compact
interval `[0, P]` by finitely many neighbourhoods on which the symbol moves by less than a
small amount, and take the sum of the corresponding radii. The relation
`orbitField w (s + P) y = R (orbitField w s (R⁻¹y))` and `|Ry| = |y|` extend the bound from
`[0, P]` to all times.

## Main results

* **all** `Breakdown.FarField.orbitTailOfSymbolCurve_holds`: the proposition
  `OrbitTailOfSymbolCurve`, that is `OrbitHomSobolev → HomWiener → RotateSymbol → OrbitTail`.
  The conclusion: for every orbit `w` and every `ε > 0` there is `R₀` with
  `‖orbitField w s y‖ ≤ ε` for all `s` and all `y` with `‖y‖ ≥ R₀`.
* **general lemma** `Breakdown.FarField.Internal.OrbitTail.exists_radius_physField`: for a function
  `f` on the frequency side and `δ > 0` there is `R₀` with `‖physField f y‖ ≤ δ` for
  `‖y‖ ≥ R₀`.
* **general lemma** `Breakdown.FarField.Internal.OrbitTail.norm_physField_sub_le`: for integrable
  `f` and `g`, `‖physField f y - physField g y‖ ≤ ‖realVec‖ ∫ ‖f - g‖`.
* **all** `Breakdown.FarField.Internal.OrbitTail.orbitField_add_period`: under `RotateSymbol`,
  for an orbit `w` of period `P` with the isometry `R`,
  `orbitField w (s + P) y = R (orbitField w s (R⁻¹y))`.
* **all** `Breakdown.FarField.Internal.OrbitTail.integrable_orbit_velSymbol`: under
  `HomWiener`, if `w` is a curve in every Sobolev class, `velSymbol (w s)` is integrable.

There are 2 further lemmas.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertTorus.RegularStatements`. The
continuity of the symbol curve in `L¹` comes from
`NavierStokes.Unforced.CertTorus.SymbolCurve`. The theorem is used in
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed`; its conclusion is the clause `tail` of
`Breakdown.FarField.IsSmoothOrbitField`, which `Breakdown.FarField.NeumannDecay` uses.

## What stays open

Nothing: the implication is proved as stated. The statement gives no rate of decay; the rate
is obtained later from the integral equation.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal Topology FourierTransform

noncomputable section

namespace Breakdown.FarField

open Freq SmoothFlow

namespace Internal.OrbitTail

open Internal.SymbolCurve

theorem weightL1Measure_zero : weightL1Measure 0 = volume := by
  have h : (fun ξ : Space => ENNReal.ofReal ((1 + ‖ξ‖) ^ 0)) = 1 := by
    funext ξ
    simp
  rw [weightL1Measure, h, withDensity_one]

/-- If `HomWiener` holds and `w` is a curve in every Sobolev class (`IsHomSobolevCurve k w univ` for
all `k`), then `velSymbol (w s)` is integrable for every `s`. `HomWiener` bounds
`∫ (1 + ‖ξ‖)^k ‖velSymbol x ξ‖ dξ` by `C (homSob 0 x + homSob (k + 1) x)^{1/2}`, with `C` depending
only on `k`. -/
theorem integrable_orbit_velSymbol (hW : HomWiener) {w : ℝ → X}
    (hc : ∀ k, IsHomSobolevCurve k w univ) (s : ℝ) : Integrable (velSymbol (w s)) volume := by
  have h := memLp_curve hW hc 0 (mem_univ s)
  rw [weightL1Measure_zero] at h
  exact memLp_one_iff_integrable.1 h

/-- For integrable `f` and `g`, `‖physField f y - physField g y‖ ≤ ‖realVec‖ ∫ ‖f - g‖`. -/
theorem norm_physField_sub_le {f g : Space → Coef} (hf : Integrable f volume)
    (hg : Integrable g volume) (y : Space) :
    ‖physField f y - physField g y‖ ≤
      ‖(realVec : Coef →L[ℝ] Space)‖ * (∫⁻ ξ, ‖f ξ - g ξ‖ₑ).toReal := by
  have h1 : 𝓕⁻ f y - 𝓕⁻ g y = ∫ v, 𝐞 (inner ℝ v y) • (f v - g v) := by
    rw [Real.fourierInv_eq, Real.fourierInv_eq,
      ← integral_sub (Freq.integrable_char_smul hf y) (Freq.integrable_char_smul hg y)]
    simp_rw [smul_sub]
  have h2 : ‖𝓕⁻ f y - 𝓕⁻ g y‖ ≤ (∫⁻ ξ, ‖f ξ - g ξ‖ₑ).toReal := by
    rw [h1]
    refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
    congr 1
    refine lintegral_congr fun v => ?_
    rw [Circle.norm_smul, ofReal_norm]
  unfold physField
  rw [← map_sub]
  exact (realVec.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

/-- For a function `f` on the frequency side and `δ > 0` there is `R₀` with `‖physField f y‖ ≤ δ`
for `‖y‖ ≥ R₀`. -/
theorem exists_radius_physField (f : Space → Coef) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R₀ : ℝ, ∀ y, R₀ ≤ ‖y‖ → ‖physField f y‖ ≤ δ := by
  have h : Tendsto (𝓕⁻ f) (cocompact Space) (𝓝 0) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact tendsto_integral_exp_inner_smul_cocompact (fun x => f (-x))
  have h' : Tendsto (fun y => ‖physField f y‖) (comap norm atTop) (𝓝 0) := by
    rw [comap_norm_atTop, Metric.cobounded_eq_cocompact]
    have := ((realVec.continuous.tendsto 0).comp h).norm
    simpa [physField, Function.comp_def] using this
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_comap.1 (h'.eventually (eventually_le_nhds hδ)))
  exact ⟨N, fun y hy => hN ‖y‖ hy y rfl⟩

/-- If `RotateSymbol` holds, then for an orbit `w` of period `P` with the isometry `R`,
`orbitField w (s + P) y = R (orbitField w s (R.symm y))`. One clause of `RotateSymbol` is `physField
(velSymbol (rotX R x)) y = R (physField (velSymbol x) (R.symm y))`. -/
theorem orbitField_add_period (hR : RotateSymbol) {w : ℝ → X} {P : ℝ} {R : Space ≃ₗᵢ[ℝ] Space}
    (hw : realization.F.IsOrbit (realization.rot R) w P) (s : ℝ) (y : Space) :
    orbitField w (s + P) y = R (orbitField w s (R.symm y)) := by
  unfold orbitField
  rw [hw.periodic s, realization_rot_eq]
  exact (hR R (w s)).2.2 y

end Internal.OrbitTail

open Internal.OrbitTail Internal.SymbolCurve

/-- The proposition `OrbitTailOfSymbolCurve`, that is
`OrbitHomSobolev → HomWiener → RotateSymbol → OrbitTail`. The conclusion: for every orbit `w` and
every `ε > 0` there is `R₀` with `‖orbitField w s y‖ ≤ ε` for all `s` and all `y` with `‖y‖ ≥ R₀`.
-/
theorem orbitTailOfSymbolCurve_holds : OrbitTailOfSymbolCurve := by
  intro hOH hW hR w P R hw ε hε
  have hc : ∀ k, IsHomSobolevCurve k w univ := hOH w P R hw
  set c : ℝ := ‖(realVec : Coef →L[ℝ] Space)‖ + 1 with hcdef
  have hc0 : 0 < c := by positivity
  set η : ℝ := ε / (2 * c) with hη
  have hη0 : 0 < η := by positivity
  let U : ℝ → Set ℝ := fun t => {s | ∫⁻ ξ, ‖velSymbol (w s) ξ - velSymbol (w t) ξ‖ₑ
    ∂weightL1Measure 0 < ENNReal.ofReal η}
  have hU : ∀ t ∈ Icc 0 P, U t ∈ 𝓝 t := by
    intro t _
    have h := tendsto_lintegral_vel_sub hW hc 0 (mem_univ t)
    rw [nhdsWithin_univ] at h
    exact h (Iio_mem_nhds (ENNReal.ofReal_pos.2 hη0))
  obtain ⟨T, -, hcover⟩ := isCompact_Icc.elim_nhds_subcover U hU
  choose Rt hRt using fun t : ℝ => exists_radius_physField (velSymbol (w t)) (half_pos hε)
  set R₀ : ℝ := ∑ t ∈ T, |Rt t| with hR₀
  have hbase : ∀ s ∈ Icc 0 P, ∀ y, R₀ ≤ ‖y‖ → ‖orbitField w s y‖ ≤ ε := by
    intro s hs y hy
    obtain ⟨t, htT, hst⟩ := mem_iUnion₂.1 (hcover hs)
    have hRy : Rt t ≤ ‖y‖ := (le_abs_self _).trans
      ((Finset.single_le_sum (fun i _ => abs_nonneg (Rt i)) htT).trans hy)
    have h1 := hRt t y hRy
    have h2 := norm_physField_sub_le (integrable_orbit_velSymbol hW hc s)
      (integrable_orbit_velSymbol hW hc t) y
    have h3 : ∫⁻ ξ, ‖velSymbol (w s) ξ - velSymbol (w t) ξ‖ₑ < ENNReal.ofReal η := by
      have h : ∫⁻ ξ, ‖velSymbol (w s) ξ - velSymbol (w t) ξ‖ₑ ∂weightL1Measure 0 <
          ENNReal.ofReal η := hst
      rwa [weightL1Measure_zero] at h
    have hlt : (∫⁻ ξ, ‖velSymbol (w s) ξ - velSymbol (w t) ξ‖ₑ).toReal < η := by
      have := (ENNReal.toReal_lt_toReal h3.ne_top ENNReal.ofReal_ne_top).2 h3
      rwa [ENNReal.toReal_ofReal hη0.le] at this
    have h4 : ‖(realVec : Coef →L[ℝ] Space)‖ *
        (∫⁻ ξ, ‖velSymbol (w s) ξ - velSymbol (w t) ξ‖ₑ).toReal ≤ ε / 2 := by
      calc _ ≤ c * η := mul_le_mul (by linarith) hlt.le ENNReal.toReal_nonneg hc0.le
        _ = ε / 2 := by
          rw [hη]
          field_simp
    calc ‖orbitField w s y‖
        = ‖(physField (velSymbol (w s)) y - physField (velSymbol (w t)) y) +
            physField (velSymbol (w t)) y‖ := by
          rw [sub_add_cancel]
          rfl
      _ ≤ ‖physField (velSymbol (w s)) y - physField (velSymbol (w t)) y‖ +
            ‖physField (velSymbol (w t)) y‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (h2.trans h4) h1
      _ = ε := add_halves ε
  have hper : Function.Periodic (fun s => ∀ y, R₀ ≤ ‖y‖ → ‖orbitField w s y‖ ≤ ε) P := by
    intro s
    refine propext ⟨fun h y hy => ?_, fun h y hy => ?_⟩
    · have := h (R y) (by rwa [LinearIsometryEquiv.norm_map])
      rwa [orbitField_add_period hR hw, LinearIsometryEquiv.symm_apply_apply,
        LinearIsometryEquiv.norm_map] at this
    · rw [orbitField_add_period hR hw, LinearIsometryEquiv.norm_map]
      exact h _ (by rwa [LinearIsometryEquiv.norm_map])
  refine ⟨R₀, fun s y hy => ?_⟩
  obtain ⟨s', hs', hss'⟩ := hper.exists_mem_Ico₀ hw.pos s
  have key : ∀ y, R₀ ≤ ‖y‖ → ‖orbitField w s' y‖ ≤ ε := hbase s' (Ico_subset_Icc_self hs')
  have key' : ∀ y, R₀ ≤ ‖y‖ → ‖orbitField w s y‖ ≤ ε := Eq.mpr hss' key
  exact key' y hy

end Breakdown.FarField
