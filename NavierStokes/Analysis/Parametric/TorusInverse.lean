/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Core.Integration.ParameterIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod

public import NavierStokes.Analysis.Smooth.FourierData

/-!
# The torus inverse with one real parameter

Inverting a directional derivative on the unit torus for functions that also depend smoothly on one
real parameter is the one-parameter case of the torus inverses of the paper, (8.10) in Step 3 of the
proof of Lemma 8.2 and (8.19) in Lemma 8.6, applied slice by slice.

The inverse acts mode by mode: the Fourier coefficients of each slice are the double integrals of
the given function against the characters, and the inverse multiplies them by the reciprocal of
the symbol.

Derivatives of the coefficients in the parameter are computed under the integral sign. A
polynomially growing multiplier applied to rapidly decaying coefficients gives a uniformly summable
series on compact parameter intervals, so the inverse is smooth in the parameter and the torus
variables together.

The inverse itself and its jet bounds are assembled in
`NavierStokes.Analysis.Smooth.Families.FamilyTorusInverse`.

## Main definitions

* `coefficient`: the Fourier coefficient of a slice.
* `PolynomialGrowth`: multipliers of polynomial growth.

## Main results

* `coefficient_hasDerivAt`: the coefficients are differentiated in the parameter under the
  integral sign.
* `inverseMultiplier_growth`: the multiplier of the directional inverse grows polynomially.
* `PolynomialGrowth.rapid_mul`: polynomially growing multipliers keep rapid decay.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 8.6 and the multiplier bound (8.10) in the proof of Lemma 8.2, for a source with one real
  parameter.
-/

public section

noncomputable section

namespace NavierStokes.ParametricTorusInverse

open Set Filter MeasureTheory
open TorusInverse
open scoped Topology ContDiff BigOperators

/-- Points of the parameter-torus space: a real parameter and a point of the plane. -/
abbrev Point := ℝ × Plane
/-- Complex functions on the parameter-torus space. -/
abbrev Source := Point → ℂ

/-- The slice of `f` at the parameter value `p`, as a function on the plane. -/
@[expose] noncomputable def slice (f : Source) (p : ℝ) : Plane → ℂ := fun Y ↦ f (p, Y)

/-- The derivative of `f` in the parameter direction. -/
noncomputable def parameterPartial (f : Source) (z : Point) : ℂ :=
  fderiv ℝ f z (1, 0)

/-- The Fourier coefficient of the slice at `p` with frequency `k`. -/
@[expose] noncomputable def coefficient (f : Source) (p : ℝ) (k : Frequency) : ℂ :=
  SmoothFourierData.coefficient (slice f p) k

/-- At a fixed torus point, the parameter derivative is the derivative of the one-variable
restriction. -/
theorem parameter_slice_hasDerivAt {f : Source} (hf : ContDiff ℝ ∞ f)
    (p : ℝ) (Y : Plane) :
    HasDerivAt (fun q ↦ f (q, Y)) (parameterPartial f (p, Y)) p :=
  ((hf.differentiable (by simp)) (p, Y)).hasFDerivAt.comp_hasDerivAt p
    ((hasDerivAt_id p).prodMk (hasDerivAt_const p Y))

/-- The Fourier kernel of frequency `k` is the mode of frequency `-k`. -/
private theorem kernel_eq_mode (k : Frequency) (Y : Plane) :
    SmoothFourierData.kernel k Y = mode (-k) Y := by
  rw [mode_eq_torusMode]
  rfl

/-- Every Fourier mode is smooth. -/
private theorem mode_smooth (k : Frequency) : ContDiff ℝ ∞ (mode k) :=
  Complex.contDiff_exp.comp (phase k).contDiff

/-- Every Fourier kernel is smooth. -/
theorem kernel_smooth (k : Frequency) : ContDiff ℝ ∞ (SmoothFourierData.kernel k) := by
  simpa only [funext (kernel_eq_mode k)] using mode_smooth (-k)

/-- Differentiation of a fixed-interval integral. -/
private theorem integral_hasDerivAt {g g' : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hd : ∀ p u, HasDerivAt (fun q ↦ g (q, u)) (g' (p, u)) p)
    (a b p : ℝ) :
    HasDerivAt (fun q ↦ ∫ u in a..b, g (q, u)) (∫ u in a..b, g' (p, u)) p := by
  have hh := (Core.ParameterIntegral.hasFDerivAt hg a b p).hasDerivAt
  have hi : IntervalIntegrable (fun u ↦ Core.ParameterIntegral.parameterDerivative g (p, u))
      volume a b :=
    ((Core.ParameterIntegral.parameterDerivative_contDiff hg).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  rw [ContinuousLinearMap.intervalIntegral_apply hi (1 : ℝ)] at hh
  convert! hh using 1
  exact intervalIntegral.integral_congr fun u _ ↦
    ((Core.ParameterIntegral.parameter_hasFDerivAt hg p u).hasDerivAt.unique (hd p u)).symm

/-- The integrand of the coefficient at frequency `k`, written on (parameter, second coordinate,
first coordinate) for differentiation under the integral sign. -/
noncomputable def weightedSource (k : Frequency) (f : Source) (q : (ℝ × ℝ) × ℝ) : ℂ :=
  SmoothFourierData.kernel k (q.2, q.1.2) * f (q.1.1, (q.2, q.1.2))

/-- The coefficient integrand of a smooth function is smooth. -/
theorem weightedSource_smooth {f : Source} (hf : ContDiff ℝ ∞ f) (k : Frequency) :
    ContDiff ℝ ∞ (weightedSource k f) :=
  ((kernel_smooth k).comp (contDiff_snd.prodMk contDiff_fst.snd)).mul
    (hf.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd)))

/-- Differentiation under the integral sign: the parameter derivative of a coefficient is the
coefficient of the parameter derivative. -/
theorem coefficient_hasDerivAt {f : Source} (hf : ContDiff ℝ ∞ f)
    (k : Frequency) (p : ℝ) :
    HasDerivAt (fun q ↦ coefficient f q k) (coefficient (parameterPartial f) p k) p := by
  let inner : ℝ × ℝ → ℂ := fun q ↦ ∫ x in (0 : ℝ)..1, weightedSource k f (q, x)
  let innerD : ℝ × ℝ → ℂ := fun q ↦ ∫ x in (0 : ℝ)..1,
    weightedSource k (parameterPartial f) (q, x)
  have hi : ContDiff ℝ ∞ inner :=
    PDE.Analysis.contDiff_intervalIntegral (weightedSource_smooth hf k) 0 1
  have hd : ∀ q y, HasDerivAt (fun u ↦ inner (u, y)) (innerD (q, y)) q := by
    intro q y
    have hy : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ weightedSource k f ((z.1, y), z.2)) :=
      ((weightedSource_smooth hf k).comp
        ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
    exact integral_hasDerivAt
      (g' := fun z : ℝ × ℝ ↦ weightedSource k (parameterPartial f) ((z.1, y), z.2))
      hy (fun u x ↦ by
        simpa only [weightedSource] using
          (parameter_slice_hasDerivAt hf u (x, y)).const_mul
            (SmoothFourierData.kernel k (x, y))) 0 1 q
  have ho := integral_hasDerivAt hi hd 0 1 p
  simpa only [coefficient, SmoothFourierData.coefficient_eq_doubleIntegral, slice,
    inner, innerD, weightedSource] using ho

/-- A Fourier multiplier bounded by a constant times a power of the frequency weight. -/
@[expose] def PolynomialGrowth (m : Frequency → ℂ) : Prop :=
  ∃ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖m k‖ ≤ C * weight k ^ s

/-- Multiplying by a factor of linear growth `‖c k‖ ≤ ‖ω‖ weight k` keeps polynomial growth. -/
private theorem PolynomialGrowth.mul_linear {m c : Frequency → ℂ} (hm : PolynomialGrowth m)
    (hc : ∀ k, ‖c k‖ ≤ ‖omega‖ * weight k) : PolynomialGrowth fun k ↦ c k * m k := by
  obtain ⟨s, C, hC, hm⟩ := hm
  refine ⟨s + 1, ‖omega‖ * C, mul_nonneg (norm_nonneg _) hC, fun k ↦ ?_⟩
  have hw := (weight_pos k).le
  calc
    ‖c k * m k‖ = ‖c k‖ * ‖m k‖ := norm_mul _ _
    _ ≤ (‖omega‖ * weight k) * (C * weight k ^ s) :=
      mul_le_mul (hc k) (hm k) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- Multiplying by the first frequency coordinate keeps polynomial growth. -/
theorem PolynomialGrowth.mulX {m : Frequency → ℂ} (hm : PolynomialGrowth m) :
    PolynomialGrowth (derivX m) :=
  hm.mul_linear norm_freqX_le

/-- Multiplying by the second frequency coordinate keeps polynomial growth. -/
theorem PolynomialGrowth.mulY {m : Frequency → ℂ} (hm : PolynomialGrowth m) :
    PolynomialGrowth (derivY m) :=
  hm.mul_linear norm_freqY_le

/-- The multiplier of the directional torus inverse grows polynomially. -/
theorem inverseMultiplier_growth (d : Direction) : PolynomialGrowth (multiplier d) :=
  ⟨1, 6 * ‖omega⁻¹‖, by positivity, fun k ↦ by simpa using norm_multiplier_le d k⟩

/-- A polynomially growing multiplier maps rapidly decaying sequences to rapidly decaying
sequences. -/
theorem PolynomialGrowth.rapid_mul {m a : Frequency → ℂ} (hm : PolynomialGrowth m)
    (ha : Rapid a) : Rapid (fun k ↦ m k * a k) := by
  obtain ⟨s, C, _, hm⟩ := hm
  intro n
  apply Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg (weight_pos k).le n) (norm_nonneg _))
    _ ((ha (n + s)).mul_left C)
  intro k
  have hw := (weight_pos k).le
  calc
    weight k ^ n * ‖m k * a k‖ = weight k ^ n * (‖m k‖ * ‖a k‖) := by rw [norm_mul]
    _ ≤ weight k ^ n * ((C * weight k ^ s) * ‖a k‖) := by
      gcongr
      exact hm k
    _ = _ := by rw [pow_add]; ring

/-- A multiplier of order `s` times a sequence decaying at order `s + 4` decays like the inverse
fourth power of the weight. -/
theorem multiplied_coeff_bound {m a : Frequency → ℂ} {s : ℕ} {C B : ℝ}
    (hC : 0 ≤ C) (hm : ∀ k, ‖m k‖ ≤ C * weight k ^ s)
    (ha : ∀ k, weight k ^ (s + 4) * ‖a k‖ ≤ B) (k : Frequency) :
    ‖m k * a k‖ ≤ (C * B) * (weight k ^ 4)⁻¹ := by
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (weight_pos k) 4)).mpr
  calc
    ‖m k * a k‖ * weight k ^ 4 ≤
        ((C * weight k ^ s) * ‖a k‖) * weight k ^ 4 := by
      rw [norm_mul]
      gcongr
      exact hm k
    _ = C * (weight k ^ (s + 4) * ‖a k‖) := by rw [pow_add]; ring
    _ ≤ C * B := mul_le_mul_of_nonneg_left (ha k) hC

end NavierStokes.ParametricTorusInverse
