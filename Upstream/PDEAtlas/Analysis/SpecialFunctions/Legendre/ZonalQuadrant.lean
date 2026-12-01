/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Legendre.ZonalCalculus
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.QuadrantIntegration
public import PDE.Analysis.SpecialFunctions.Legendre.Completeness

/-!
# The zonal harmonics on the upper half of the polar interval

## Motivation

A field with a parity under the reflection at the equator is integrated over the quadrant
`θ ∈ [0, π/2]` of the meridian. Are the zonal harmonics `S_l (θ) = P_l (cos θ)`, and their polar
derivatives, still orthogonal for the weight `sin θ` on `[0, π/2]`, and what are their norms
there?

## The idea

They are, for two degrees of one parity. `S_l` has the parity `(-1)^l` under `θ ↦ π - θ` and
`S_l'` has the parity `(-1)^(l+1)`. So a product of two harmonics whose degrees have one parity
is even about `π/2`, and so is a product of their derivatives. The integral of an even function
against `sin θ` over `[0, π]` is twice its integral over `[0, π/2]`. The integrals over `[0, π]`
are known: `2 δ_{lm} / (2l + 1)` for the harmonics and `2 l (l + 1) δ_{lm} / (2l + 1)` for the
derivatives. The integrals over `[0, π/2]` are half of these. Two degrees of different parity
are not orthogonal on `[0, π/2]`: `∫₀^{π/2} S_0 S_1 sin θ dθ = 1/2`.

## Main results

* `PDE.CoordinateSystems.Spherical.intervalIntegral_mul_mul_sin_eq_two_mul` (scope: all pairs of
  functions with one parity `ε`, `ε² = 1`, under `θ ↦ π - θ`): the fold of a product at the
  equator.
* `integral_zonalHarmonicDeriv_mul_zonalHarmonicDeriv` (all degrees `l`, `m`):
  `∫₀^π S_l' S_m' sin θ dθ = 2 l (l + 1) δ_{lm} / (2l + 1)`.
* `integral_zonalHarmonic_mul_zonalHarmonic_pi_div_two` (all degrees `l`, `m` of one parity):
  `∫₀^{π/2} S_l S_m sin θ dθ = δ_{lm} / (2l + 1)`.
* `integral_zonalHarmonicDeriv_mul_zonalHarmonicDeriv_pi_div_two` (all degrees `l`, `m` of one
  parity): `∫₀^{π/2} S_l' S_m' sin θ dθ = l (l + 1) δ_{lm} / (2l + 1)`.

## Relations

Uses `intervalIntegral_mul_sin_eq_two_mul_of_symm` of `QuadrantIntegration`, of which the fold of
a product is a case, `integral_zonalHarmonic_mul_zonalHarmonic` of `ZonalCalculus`,
`zonalHarmonic_pi_sub` and `zonalHarmonicDeriv_pi_sub` of `VectorHarmonics`, and
`integral_sin_mul_derivative_legendre_polarAngleMeasure` and `integral_polarAngleMeasure_eq` of
`Completeness`. `integral_zonalHarmonicDeriv_mul_zonalHarmonicDeriv` is the twin of
`integral_zonalHarmonic_mul_zonalHarmonic` and belongs next to it. PDEAtlas has its case
`l ≠ m`, `PDE.Fluid.Stokes.Ball.integral_zonalHarmonicDeriv_mul_zonalHarmonicDeriv_mul_sin`
(`PDE/Fluid/Stokes/Ball/Orthogonality.lean`), and the vector form
`integral_inner_vectorHarmonic_mul_sin` (`VectorHarmonics`), whose kinds `k = j = 1` give the
same numbers through `vectorHarmonicNormSq`. BlowupZoo's level 8 uses the two statements on
`[0, π/2]` for the odd degrees `2l + 1`, the angular bases of a stored odd field
(`NavierStokes/Nonuniqueness/Exact/OddFields/AngularGram.lean`,
`Exact/Candidates/OddGramSplit.lean`).

## What stays open

The integrals over `[0, π/2]` of two harmonics whose degrees have different parities are not
computed. The fold is stated for the weight `sin θ` only.
-/

@[expose] public noncomputable section

namespace PDE.CoordinateSystems.Spherical

/-! ### The fold of a product at the equator -/

/-- **Folding a product of two functions of one parity at the equator.** If
`g (π - θ) = ε g (θ)` and `h (π - θ) = ε h (θ)` for every `θ`, with `ε² = 1`, then
`∫₀^π g h sin θ dθ = 2 ∫₀^{π/2} g h sin θ dθ`: the product is even about `π/2`, and the fold is
`intervalIntegral_mul_sin_eq_two_mul_of_symm`. No integrability is assumed. -/
theorem intervalIntegral_mul_mul_sin_eq_two_mul (g h : ℝ → ℝ) {ε : ℝ} (hε : ε * ε = 1)
    (hg : ∀ θ, g (Real.pi - θ) = ε * g θ) (hh : ∀ θ, h (Real.pi - θ) = ε * h θ) :
    ∫ θ in (0 : ℝ)..Real.pi, g θ * h θ * Real.sin θ =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ * h θ * Real.sin θ :=
  intervalIntegral_mul_sin_eq_two_mul_of_symm (fun θ ↦ g θ * h θ) fun θ ↦ by
    rw [hg, hh]
    linear_combination g θ * h θ * hε

end PDE.CoordinateSystems.Spherical

namespace PDE.Analysis.SpecialFunctions

open PDE.CoordinateSystems.Spherical

/-! ### The polar derivatives on `[0, π]` -/

/-- **Orthogonality of the polar derivatives of the zonal harmonics, with the norms.** For all
degrees `l` and `m`, `∫₀^π S_l' S_m' sin θ dθ = 2 l (l + 1) / (2l + 1)` if `l = m` and `0`
otherwise. This is `integral_sin_mul_derivative_legendre_polarAngleMeasure` as an interval
integral, the twin of `integral_zonalHarmonic_mul_zonalHarmonic`. The case `l ≠ m` is
PDEAtlas's `PDE.Fluid.Stokes.Ball.integral_zonalHarmonicDeriv_mul_zonalHarmonicDeriv_mul_sin`,
and the vector form of both cases is `integral_inner_vectorHarmonic_mul_sin` for the kinds
`k = j = 1`. -/
theorem integral_zonalHarmonicDeriv_mul_zonalHarmonicDeriv (l m : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, zonalHarmonicDeriv l θ * zonalHarmonicDeriv m θ * Real.sin θ =
      if l = m then 2 * (l : ℝ) * (l + 1) / (2 * l + 1) else 0 := by
  rw [← integral_sin_mul_derivative_legendre_polarAngleMeasure l m, integral_polarAngleMeasure_eq]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [zonalHarmonicDeriv]
  ring

/-! ### Two degrees of one parity on `[0, π/2]` -/

/-- **The zonal harmonics of two degrees of one parity on `[0, π/2]`.** For all degrees `l`,
`m` with `l ≡ m` modulo `2`, `∫₀^{π/2} S_l S_m sin θ dθ = 1 / (2l + 1)` if `l = m` and `0`
otherwise: half the integral over `[0, π]`. Both harmonics have the parity `(-1)^l` about
`π/2`, so the product folds (`intervalIntegral_mul_mul_sin_eq_two_mul`), and the integral over
`[0, π]` is `integral_zonalHarmonic_mul_zonalHarmonic`. -/
theorem integral_zonalHarmonic_mul_zonalHarmonic_pi_div_two {l m : ℕ} (h : l % 2 = m % 2) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), zonalHarmonic l θ * zonalHarmonic m θ * Real.sin θ =
      if l = m then 1 / (2 * (l : ℝ) + 1) else 0 := by
  have hpow : (-1 : ℝ) ^ m = (-1) ^ l := by
    rw [neg_one_pow_eq_pow_mod_two m, neg_one_pow_eq_pow_mod_two l, h]
  have hfold := intervalIntegral_mul_mul_sin_eq_two_mul (zonalHarmonic l) (zonalHarmonic m)
    (ε := (-1) ^ l) (by rw [← pow_add]; exact Even.neg_one_pow ⟨l, rfl⟩)
    (zonalHarmonic_pi_sub l) (fun θ ↦ by rw [zonalHarmonic_pi_sub, hpow])
  rw [integral_zonalHarmonic_mul_zonalHarmonic] at hfold
  by_cases hlm : l = m
  · rw [ite_eq_left hlm] at hfold
    rw [ite_eq_left hlm]
    linear_combination (-1 / 2 : ℝ) * hfold
  · rw [ite_eq_right hlm] at hfold
    rw [ite_eq_right hlm]
    linear_combination (-1 / 2 : ℝ) * hfold

/-- **The polar derivatives of the zonal harmonics of two degrees of one parity on
`[0, π/2]`.** For all degrees `l`, `m` with `l ≡ m` modulo `2`,
`∫₀^{π/2} S_l' S_m' sin θ dθ = l (l + 1) / (2l + 1)` if `l = m` and `0` otherwise: half the
integral over `[0, π]`. Both derivatives have the parity `(-1)^(l+1)` about `π/2`, so the
product folds (`intervalIntegral_mul_mul_sin_eq_two_mul`), and the integral over `[0, π]` is
`integral_zonalHarmonicDeriv_mul_zonalHarmonicDeriv`. -/
theorem integral_zonalHarmonicDeriv_mul_zonalHarmonicDeriv_pi_div_two {l m : ℕ}
    (h : l % 2 = m % 2) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
        zonalHarmonicDeriv l θ * zonalHarmonicDeriv m θ * Real.sin θ =
      if l = m then (l : ℝ) * (l + 1) / (2 * l + 1) else 0 := by
  have hpar : (m + 1) % 2 = (l + 1) % 2 := by omega
  have hpow : (-1 : ℝ) ^ (m + 1) = (-1) ^ (l + 1) := by
    rw [neg_one_pow_eq_pow_mod_two (m + 1), neg_one_pow_eq_pow_mod_two (l + 1), hpar]
  have hfold := intervalIntegral_mul_mul_sin_eq_two_mul (zonalHarmonicDeriv l)
    (zonalHarmonicDeriv m) (ε := (-1) ^ (l + 1))
    (by rw [← pow_add]; exact Even.neg_one_pow ⟨l + 1, rfl⟩) (zonalHarmonicDeriv_pi_sub l)
    (fun θ ↦ by rw [zonalHarmonicDeriv_pi_sub, hpow])
  rw [integral_zonalHarmonicDeriv_mul_zonalHarmonicDeriv] at hfold
  by_cases hlm : l = m
  · rw [ite_eq_left hlm] at hfold
    rw [ite_eq_left hlm]
    linear_combination (-1 / 2 : ℝ) * hfold
  · rw [ite_eq_right hlm] at hfold
    rw [ite_eq_right hlm]
    linear_combination (-1 / 2 : ℝ) * hfold

end PDE.Analysis.SpecialFunctions
