/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperHierarchyLeadingEquation.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.LocalizedSeedRegularity

/-!
# Lemma 5.5, last sentence: the leading oscillation solves the transverse equation without source

## Motivation

Which equation does the leading oscillation solve before the switch is applied to it?
Lemma 5.5 of the paper (Subsection 5.5.2) bounds the divergence correction of an oscillation `V`
and the linear term that it leaves, under the transverse equation `Vₜ + MV + κ ∂ₛ𝗽 = f` with
`⟨f⟩ = ⟨𝗽⟩ = 0`. Its last sentence applies the lemma to the leading oscillation `A_1 = g a F_h`
on `[t₀, T]` with the source `f = 0`. This module proves what that sentence uses: `A_1` and its
pressure `𝗽[A_1] = -p_w g P_h` satisfy the equation (3.4), `A_1` is perpendicular to `κ`, and both
have phase average zero. The estimate itself gives the first term of `H_2` in (5.25).

## The idea

The seed `a` solves the amplitude equation `aₜ = -Ma + p_w κ` with `p_w = 2 κ·Ma / |κ|²` at each
label. The envelope `g` depends on the label only and the profile `F_h` on the phase only, so
multiplying the equation by `g F_h` gives `∂ₜA_1 + MA_1 = p_w g F_h κ`. Since `P_h' = F_h`, the
right side is `-κ ∂ₛ𝗽[A_1]`. The seed is perpendicular to `κ`, so `A_1` is. The profile `F_h` is
odd of period one and `P_h` is its primitive of mean zero, so both averages over a period
vanish.

## Main results

* **all** `TorusEuler.LocalizedAmplitude.SeedOn.paper_hierarchy_leading_homogeneous`: for every
  seed on an envelope (`TorusEuler.LocalizedAmplitude.SeedOn`), every width `0 < h ≤ 1`, every
  time of `[t₀, T]`, `t₀ < T`, every label and every phase:
  `∂ₜA_1 + MA_1 + (∂ₛ𝗽[A_1]) κ = 0`, `κ·A_1 = 0`, `⟨A_1⟩ = 0` and `⟨𝗽[A_1]⟩ = 0`. The time
  derivative is taken within `[t₀, T]`.
* **all** `TorusEuler.LocalizedAmplitude.SeedOn.hasDerivWithinAt_leading_homogeneous_momentum`:
  the first clause as a derivative: `t ↦ A_1(t, a, s)` has the derivative
  `-MA_1 - (∂ₛ𝗽[A_1]) κ` within `[t₀, T]` at every time of `[t₀, T]`, the end points included.

## Relations

The leading oscillation and its pressure are `TorusEuler.LocalizedAmplitude.SeedOn.leading` and
`TorusEuler.LocalizedAmplitude.SeedOn.leadingPressure`
(`Euler.Torus.Amplification.LocalizedSeedRegularity`); the amplitude equation and the
transversality are clauses of `SeedOn` (`Euler.Torus.Amplification.LocalizedSeed`). The profile
and its primitive are `TorusEuler.waveProfile` and `TorusEuler.wavePressurePrimitive`, with
`TorusEuler.phaseMean_waveProfile` (`Euler.Torus.Phase.WaveProfile`). The identity that turns
the amplitude operator into the form with the pressure is
`TorusEuler.affineWaveAmplitudeOperator_add_transverseProjection`
(`Euler.Torus.Hierarchy.OscillatoryHierarchySolve`). `Euler.Torus.Paper.HierarchyUnswitchedRelay`
uses both theorems for the estimate of Lemma 5.5 with `f = 0`, and
`Euler.Torus.Paper.GenericWaveSwitch` uses them for the leading wave with an arbitrary smooth
switch. Neither main theorem uses this module.

## What stays open

The module proves identities only. The estimate of Lemma 5.5 for `A_1` is
`TorusEuler.HierarchyTwistedProfile.ParentGeometry.paper_hierarchy_unswitched_relay`
(`Euler.Torus.Paper.HierarchyUnswitchedRelay`). The seed with its equation is an input. The
switched oscillation `V_1 = χ̃ A_1` has the source `χ̃' A_1` in the place of zero; that case is
not treated here.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.LocalizedAmplitude.SeedOn

variable {M : ℝ → Vec3 → Vec3 →L[ℝ] Vec3} {κ : ℝ → Vec3 → Vec3}
  {center : ℝ → Vec3} {t₀ T ell D C h : ℝ}

private theorem deriv_leadingPressure (w : SeedOn M κ center t₀ T ell D C)
    (hh : 0 < h) (hh₁ : h ≤ 1) (t : ℝ) (a : Vec3) (s : ℝ) :
    deriv (w.leadingPressure h t a) s =
      (radialEnvelope ell a * waveProfile h s) *
        oscillatoryPressureSlope (M t a) (κ t a) 0 (w.amplitude t a) := by
  have hd := ((hasDerivAt_wavePressurePrimitive hh hh₁ s).const_mul
    (-wavePressureCoefficient (radialEnvelope ell a) (κ t a) (w.amplitude t a) (M t a))).deriv
  change deriv (w.leadingPressure h t a) s = _ at hd
  rw [hd]
  simp only [wavePressureCoefficient, oscillatoryPressureSlope, inner_zero_right, zero_sub, div_eq_mul_inv]
  ring

/-- The unswitched leading wave satisfies the homogeneous transverse equation
throughout the closed active interval.

Statement: for a seed `w`, a width `0 < h ≤ 1`, a time `t ∈ [t₀, T]`, a label `a` and a phase `s`,
the function `u ↦ A_1(u, a, s)` has within `[t₀, T]` at `t` the derivative
`-M A_1 - (∂ₛ𝗽[A_1]) κ`, where `A_1 = g a F_h` and `𝗽[A_1] = -p_w g P_h`. This is (3.4).
`paper_hierarchy_leading_homogeneous` and the leading wave with a general switch use it. The
proof multiplies the amplitude equation of the seed by `g(a) F_h(s)`, which does not depend on
time, and uses `P_h' = F_h`. -/
theorem hasDerivWithinAt_leading_homogeneous_momentum (w : SeedOn M κ center t₀ T ell D C)
    (hh : 0 < h) (hh₁ : h ≤ 1) {t : ℝ} (ht : t ∈ Icc t₀ T) (a : Vec3) (s : ℝ) :
    HasDerivWithinAt (fun u => w.leading h u a s)
      (-M t a (w.leading h t a s) - deriv (w.leadingPressure h t a) s • κ t a)
      (Icc t₀ T) t := by
  let b := radialEnvelope ell a * waveProfile h s
  have hAmp := (w.equation a t ht).const_smul b
  have hOp := affineWaveAmplitudeOperator_add_transverseProjection (M t a) (κ t a) 0 (w.amplitude t a)
  simp only [map_zero, add_zero, zero_sub] at hOp
  apply hAmp.congr_deriv
  rw [hOp, deriv_leadingPressure w hh hh₁]
  simp only [b, SeedOn.leading, map_smul, smul_sub, smul_neg, smul_smul]

/-- The unswitched case of Lemma 5.5 has zero forcing and the required
transversality and phase normalizations.

Statement: for a seed `w` on `[t₀, T]`, `t₀ < T`, a width `0 < h ≤ 1`, a time `t ∈ [t₀, T]`, a label
`a` and a phase `s`, the leading oscillation `A_1 = g a F_h` and its pressure `𝗽[A_1]` satisfy
`∂ₜA_1 + MA_1 + (∂ₛ𝗽[A_1]) κ = 0` with the time derivative within `[t₀, T]`, `κ·A_1 = 0`, and the
phase averages of `A_1(t, a, ·)` and of `𝗽[A_1](t, a, ·)` vanish. These are the hypotheses of
Lemma 5.5 for `V = A_1` with the source `f = 0`, as in its last sentence; the estimate for `A_1`
in `Euler.Torus.Paper.HierarchyUnswitchedRelay` uses them. The equation is the derivative
above, transversality is that of the seed, and the two averages vanish because `F_h` and its
primitive `P_h` have mean zero over a period. -/
theorem paper_hierarchy_leading_homogeneous (w : SeedOn M κ center t₀ T ell D C)
    (hI : t₀ < T) (hh : 0 < h) (hh₁ : h ≤ 1)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (a : Vec3) (s : ℝ) :
    (derivWithin (fun u => w.leading h u a s) (Icc t₀ T) t +
      M t a (w.leading h t a s) + deriv (w.leadingPressure h t a) s • κ t a = 0) ∧
      ⟪κ t a, w.leading h t a s⟫_ℝ = 0 ∧
      phaseMean (w.leading h t a) = 0 ∧ phaseMean (w.leadingPressure h t a) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(w.hasDerivWithinAt_leading_homogeneous_momentum hh hh₁ ht a s).derivWithin
      (uniqueDiffOn_Icc hI t ht)]
    abel
  · simp only [SeedOn.leading, real_inner_smul_right, w.transverse a t ht, mul_zero]
  · let L := toSpanSingleton ℝ (radialEnvelope ell a • w.amplitude t a)
    have hL : w.leading h t a = fun s => L (waveProfile h s) := by
      funext s
      change (radialEnvelope ell a * waveProfile h s) • w.amplitude t a =
        waveProfile h s • (radialEnvelope ell a • w.amplitude t a)
      rw [smul_smul, mul_comm]
    rw [hL, phaseMean, L.intervalIntegral_comp_comm
      ((contDiff_waveProfile hh hh₁).continuous.intervalIntegrable 0 1), ← phaseMean,
      phaseMean_waveProfile hh hh₁, map_zero]
  · change phaseMean (fun s =>
      (-wavePressureCoefficient (radialEnvelope ell a) (κ t a) (w.amplitude t a) (M t a)) •
        wavePressurePrimitive h s) = 0
    rw [phaseMean_const_smul, phaseMean_wavePressurePrimitive hh hh₁, smul_zero]

end TorusEuler.LocalizedAmplitude.SeedOn
