/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Smooth.Families.LoopMoments
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Smooth periodic tilt functions and their integral moments

The finite moment identities of `LoopMoments` carry over to smooth `2π`-periodic functions and
interval integrals, for the loop construction of Lemma C.1. The average `angularMean` is the
auxiliary-angle average `⟨f⟩_{θ'}` of the proof.

Two tilt families are treated. The cosine tilt `m + A cos θ` has mean `m` and variance `A² / 2`. The
exponential tilt (C.5), with normalizer (C.4) written with cosine in place of sine, has mean `m`,
variance `(d / p)² (M(2μp) / M(μp)² - 1)`, and keeps the projection `P_c(t)` above `P_c(m) - d`. At
`p = 0` it is replaced by the cosine tilt with amplitude `d μ`, the value of the removable
singularity.

The last part performs the change of parameter around the loop. A positive periodic density of total
mass one defines a phase map `θ ↦ ∫₀^θ rate`, which is a smooth homeomorphism of the line shifting
by one over each full turn. Rephasing by its inverse turns the density-weighted angular average into
the plain average over `[0, 1]`, and `densityOfTilt` builds the density from a tilt with prescribed
mean and variance.

## Main definitions

* `angularMean`: the average over one full turn.
* `cosineTilt`, `expTilt`, `extendedExpTilt`: the two tilt families.
* `CircleDensity`, `phaseMap`, `phaseHomeomorph`, `rephase`: the change of parameter.
* `densityOfTilt`: the circle density of a tilt.

## Main results

* `cosineTilt_mean`, `cosineTilt_variance`, `expTilt_mean`, `expTilt_variance`: the moments of the
  tilts.
* `extendedExpTilt_projection_positive`: the projection of the extended tilt stays above `2`.
* `integral_rephase`: rephasing turns the density-weighted average into the plain average.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma C.1: the tilted family (C.5) with normalizer (C.4), its mean and variance, and
  the change of parameter around the loop.
-/

public section

namespace NavierStokes.SmoothLoop

noncomputable section

open MeasureTheory
open scoped Interval ContDiff

/-- Angular average over one full turn. -/
@[expose] def angularMean (f : ℝ → ℝ) : ℝ := (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) / (2 * Real.pi)

/-- The period `2π` is nonzero. -/
theorem period_ne_zero : (2 : ℝ) * Real.pi ≠ 0 := Real.two_pi_pos.ne'

/-- The angular mean of a constant is the constant. -/
private theorem angularMean_const (c : ℝ) : angularMean (fun _ ↦ c) = c := by cas

/-- The angular mean is additive on continuous functions. -/
theorem angularMean_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    angularMean (fun θ ↦ f θ + g θ) = angularMean f + angularMean g := by
  unfold angularMean
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

/-- The angular mean commutes with subtraction of continuous functions. -/
theorem angularMean_sub (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    angularMean (fun θ ↦ f θ - g θ) = angularMean f - angularMean g := by
  unfold angularMean
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

/-- The angular mean commutes with multiplication by a constant. -/
theorem angularMean_const_mul (c : ℝ) (f : ℝ → ℝ) :
    angularMean (fun θ ↦ c * f θ) = c * angularMean f := by cas

/-- The angular mean commutes with division by a constant. -/
private theorem angularMean_div_const (f : ℝ → ℝ) (c : ℝ) :
    angularMean (fun θ ↦ f θ / c) = angularMean f / c := by cas

/-- The angular mean of a positive continuous function is positive. -/
private theorem angularMean_pos (f : ℝ → ℝ) (hf : Continuous f) (hpos : ∀ θ, 0 < f θ) :
    0 < angularMean f :=
  div_pos (intervalIntegral.intervalIntegral_pos_of_pos
    (hf.intervalIntegrable _ _) hpos Real.two_pi_pos) Real.two_pi_pos

/-- The angular mean of `cos` is zero. -/
theorem angularMean_cos : angularMean Real.cos = 0 := by cas

/-- The angular mean of `cos²` is `1 / 2`. -/
theorem angularMean_cos_sq : angularMean (fun θ ↦ Real.cos θ ^ 2) = 1 / 2 := by cas

/-- A smooth tilt parametrized by its mean and its (signed) amplitude. -/
@[expose] def cosineTilt (m amplitude θ : ℝ) : ℝ := m + amplitude * Real.cos θ

/-- The cosine tilt has period `2π`. -/
private theorem cosineTilt_periodic (m amplitude : ℝ) :
    Function.Periodic (cosineTilt m amplitude) (2 * Real.pi) := by
  intro θ
  simp only [cosineTilt, Real.cos_periodic θ]

/-- The cosine tilt is smooth. -/
private theorem cosineTilt_contDiff (m amplitude : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (cosineTilt m amplitude) :=
  contDiff_const.add (contDiff_const.mul Real.contDiff_cos)

/-- The cosine tilt has mean `m`. -/
private theorem cosineTilt_mean (m amplitude : ℝ) :
    angularMean (cosineTilt m amplitude) = m := by cas

/-- The cosine tilt has variance `amplitude² / 2`. -/
private theorem cosineTilt_variance (m amplitude : ℝ) :
    angularMean (fun θ ↦ (cosineTilt m amplitude θ - m) ^ 2) = amplitude ^ 2 / 2 := by
  simp only [cosineTilt, add_sub_cancel_left, mul_pow, angularMean_const_mul, angularMean_cos_sq]
  ring

/-- Variance expansion for angular integrals. -/
private theorem angular_variance_identity (t : ℝ → ℝ) (m : ℝ)
    (ht : Continuous t) (hmean : angularMean t = m) :
    angularMean (fun θ ↦ (t θ - m) ^ 2) = angularMean (fun θ ↦ t θ ^ 2) - m ^ 2 := by
  have heq : (fun θ ↦ (t θ - m) ^ 2) =
      (fun θ ↦ (t θ ^ 2 - (2 * m) * t θ) + m ^ 2) := by grind
  rw [heq,
    angularMean_add _ _ ((ht.fun_pow 2).fun_sub (continuous_const.fun_mul ht)) continuous_const,
    angularMean_sub _ _ (ht.fun_pow 2) (continuous_const.fun_mul ht), angularMean_const_mul,
    angularMean_const, hmean]
  ring

/-- The mean of `a (1 + t²)` is `a (1 + m²) + ρ` when `t` has mean `m` and variance `ρ / a`. -/
private theorem angular_energy_moment (t : ℝ → ℝ) (a m ρ : ℝ) (ha : a ≠ 0)
    (ht : Continuous t) (hmean : angularMean t = m)
    (hvar : angularMean (fun θ ↦ (t θ - m) ^ 2) = ρ / a) :
    a * angularMean (fun θ ↦ 1 + t θ ^ 2) = a * (1 + m ^ 2) + ρ := by
  have hv := angular_variance_identity t m ht hmean
  have hsecond : angularMean (fun θ ↦ t θ ^ 2) = m ^ 2 + ρ / a := by linarith
  rw [angularMean_add _ _ continuous_const (ht.fun_pow 2), angularMean_const, hsecond]
  field_simp; ring

open LoopMoments in
/-- With `v = a (1 + m²) + ρ`, the weight `a (1 + t²) / v` has mean one, and the weighted loop
shears have means `a` and `a m`. -/
theorem angular_rephasing_moments (t : ℝ → ℝ) (a m ρ v : ℝ)
    (ha : a ≠ 0) (hv : v ≠ 0) (ht : Continuous t) (hmean : angularMean t = m)
    (hvar : angularMean (fun θ ↦ (t θ - m) ^ 2) = ρ / a)
    (hspeed : v = a * (1 + m ^ 2) + ρ) :
    angularMean (fun θ ↦ phaseDensity a v (t θ)) = 1 ∧
      angularMean (fun θ ↦ phaseDensity a v (t θ) * loopA v (t θ)) = a ∧
      angularMean (fun θ ↦ phaseDensity a v (t θ) * loopC v (t θ)) = a * m := by
  constructor
  · have he := angular_energy_moment t a m ρ ha ht hmean hvar
    rw [← hspeed] at he
    simp only [phaseDensity, angularMean_div_const, angularMean_const_mul, he, div_self hv]
  constructor
  · simp_rw [density_times_loopA a v _ hv]
    exact angularMean_const a
  · simp_rw [density_times_loopC a v _ hv]
    rw [angularMean_const_mul, hmean]

open LoopMoments in
/-- The loop shear components `v / (1 + t²)` and `v t / (1 + t²)` of a smooth tilt are smooth. -/
theorem contDiff_loopA_and_loopC (t : ℝ → ℝ) (v : ℝ)
    (ht : ContDiff ℝ (∞ : WithTop ℕ∞) t) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun θ ↦ loopA v (t θ)) ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun θ ↦ loopC v (t θ)) := by
  have hden : ContDiff ℝ (∞ : WithTop ℕ∞) (fun θ ↦ 1 + t θ ^ 2) :=
    contDiff_const.add (ht.pow 2)
  have hnz : ∀ θ, 1 + t θ ^ 2 ≠ 0 := fun θ ↦ ne_of_gt (one_add_sq_pos (t θ))
  exact ⟨contDiff_const.div hden hnz, (contDiff_const.mul ht).div hden hnz⟩

open LoopMoments in
/-- The loop shear components of a periodic tilt are periodic. -/
theorem periodic_loop_shears (t : ℝ → ℝ) (v : ℝ)
    (ht : Function.Periodic t (2 * Real.pi)) :
    Function.Periodic (fun θ ↦ loopA v (t θ)) (2 * Real.pi) ∧
      Function.Periodic (fun θ ↦ loopC v (t θ)) (2 * Real.pi) := by
  constructor <;> intro θ <;> dsimp only <;> rw [ht θ]

/-- The normalizer `M(s)`, the angular mean of `exp (s cos θ)`, in (C.4) with cosine in place of
sine. -/
@[expose] def expNormalizer (s : ℝ) : ℝ := angularMean (fun θ ↦ Real.exp (s * Real.cos θ))

/-- The exponential normalizer is positive. -/
theorem expNormalizer_pos (s : ℝ) : 0 < expNormalizer s :=
  angularMean_pos _ (Real.continuous_exp.comp (continuous_const.fun_mul Real.continuous_cos))
    fun _ ↦ Real.exp_pos _

/-- The exponential normalizer at zero is one. -/
theorem expNormalizer_zero : expNormalizer 0 = 1 := by cas

/-- The tilted probability density `exp (s cos θ) / M(s)`. -/
@[expose] def normalizedExp (s θ : ℝ) : ℝ := Real.exp (s * Real.cos θ) / expNormalizer s

/-- The tilted density is positive. -/
private theorem normalizedExp_pos (s θ : ℝ) : 0 < normalizedExp s θ :=
  div_pos (Real.exp_pos _) (expNormalizer_pos s)

/-- The tilted density is smooth in the angle. -/
private theorem normalizedExp_contDiff (s : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (normalizedExp s) :=
  (Real.contDiff_exp.comp (contDiff_const.mul Real.contDiff_cos)).div_const _

/-- The tilted density has period `2π`. -/
private theorem normalizedExp_periodic (s : ℝ) :
    Function.Periodic (normalizedExp s) (2 * Real.pi) := by
  intro θ
  simp only [normalizedExp, Real.cos_periodic θ]

/-- The tilted density has mean one. -/
private theorem normalizedExp_mean (s : ℝ) : angularMean (normalizedExp s) = 1 :=
  (angularMean_div_const _ _).trans (div_self (expNormalizer_pos s).ne')

/-- The mean square of the tilted density is `M(2s) / M(s)²`. -/
private theorem normalizedExp_second_moment (s : ℝ) :
    angularMean (fun θ ↦ normalizedExp s θ ^ 2) =
      expNormalizer (2 * s) / expNormalizer s ^ 2 := by
  have heq : (fun θ ↦ normalizedExp s θ ^ 2) =
      (fun θ ↦ Real.exp ((2 * s) * Real.cos θ) / expNormalizer s ^ 2) := by
    funext θ
    dsimp [normalizedExp]
    rw [div_pow, show (2 * s) * Real.cos θ = s * Real.cos θ + s * Real.cos θ by ring,
      Real.exp_add, pow_two]
  rw [heq, angularMean_div_const]
  rfl

/-- The variance of the tilted density is `M(2s) / M(s)² - 1`. -/
private theorem normalizedExp_variance (s : ℝ) :
    angularMean (fun θ ↦ (normalizedExp s θ - 1) ^ 2) =
      expNormalizer (2 * s) / expNormalizer s ^ 2 - 1 := by
  rw [angular_variance_identity _ 1 (normalizedExp_contDiff s).continuous (normalizedExp_mean s),
    normalizedExp_second_moment]
  norm_num

/-- The exponential tilt (C.5) for `p ≠ 0`, `m + (d / p) (exp (μ p cos θ) / M(μ p) - 1)`. -/
@[expose] def expTilt (m d μ p θ : ℝ) : ℝ := m + (d / p) * (normalizedExp (μ * p) θ - 1)

/-- The exponential tilt is smooth in the angle. -/
private theorem expTilt_contDiff (m d μ p : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (expTilt m d μ p) :=
  contDiff_const.add (contDiff_const.mul ((normalizedExp_contDiff _).sub contDiff_const))

/-- The exponential tilt has period `2π`. -/
private theorem expTilt_periodic (m d μ p : ℝ) :
    Function.Periodic (expTilt m d μ p) (2 * Real.pi) := by
  intro θ
  simp only [expTilt, normalizedExp_periodic (μ * p) θ]

/-- The exponential tilt has mean `m`. -/
private theorem expTilt_mean (m d μ p : ℝ) : angularMean (expTilt m d μ p) = m := by
  unfold expTilt
  rw [angularMean_add _ _ continuous_const
      (continuous_const.fun_mul ((normalizedExp_contDiff _).continuous.fun_sub continuous_const)),
    angularMean_const, angularMean_const_mul,
    angularMean_sub _ _ (normalizedExp_contDiff _).continuous continuous_const,
    normalizedExp_mean, angularMean_const]
  ring

/-- The variance of the exponential tilt, the quantity `V(μ, p)` of the proof of Lemma C.1. -/
theorem expTilt_variance (m d μ p : ℝ) :
    angularMean (fun θ ↦ (expTilt m d μ p θ - m) ^ 2) =
      (d / p) ^ 2 * (expNormalizer (2 * (μ * p)) / expNormalizer (μ * p) ^ 2 - 1) := by
  simp only [expTilt, add_sub_cancel_left, mul_pow, angularMean_const_mul, normalizedExp_variance]

/-- The projection `p₁ + p₂ t` of the exponential tilt, with the singular factor cancelled. -/
private theorem expTilt_projection (p₁ p₂ m d μ θ : ℝ) (hp : p₂ ≠ 0) :
    p₁ + p₂ * expTilt m d μ p₂ θ =
      (p₁ + p₂ * m - d) + d * normalizedExp (μ * p₂) θ := by cas

/-- For `d > 0` the projection of the exponential tilt stays above `p₁ + p₂ m - d`. -/
private theorem expTilt_projection_lower (p₁ p₂ m d μ : ℝ) (hp : p₂ ≠ 0) (hd : 0 < d) :
    ∀ θ, p₁ + p₂ * m - d < p₁ + p₂ * expTilt m d μ p₂ θ := by
  intro θ
  rw [expTilt_projection p₁ p₂ m d μ θ hp]
  exact lt_add_of_pos_right _ (mul_pos hd (normalizedExp_pos _ _))

/-- The exponential tilt with its value at `p = 0`, the cosine tilt of amplitude `d μ`. Only
smoothness in the angle is proved here. -/
@[expose] def extendedExpTilt (m d μ p : ℝ) : ℝ → ℝ :=
  if p = 0 then cosineTilt m (d * μ) else expTilt m d μ p

/-- The extended tilt is smooth in the angle for each `p`. -/
theorem extendedExpTilt_contDiff (m d μ p : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (extendedExpTilt m d μ p) := by
  by_cases hp : p = 0
  · simpa only [extendedExpTilt, ite_eq_left hp] using cosineTilt_contDiff m (d * μ)
  · simpa only [extendedExpTilt, ite_eq_right hp] using expTilt_contDiff m d μ p

/-- The extended tilt has period `2π`. -/
theorem extendedExpTilt_periodic (m d μ p : ℝ) :
    Function.Periodic (extendedExpTilt m d μ p) (2 * Real.pi) := by
  by_cases hp : p = 0
  · simpa only [extendedExpTilt, ite_eq_left hp] using cosineTilt_periodic m (d * μ)
  · simpa only [extendedExpTilt, ite_eq_right hp] using expTilt_periodic m d μ p

/-- The extended tilt has mean `m`. -/
theorem extendedExpTilt_mean (m d μ p : ℝ) :
    angularMean (extendedExpTilt m d μ p) = m := by
  by_cases hp : p = 0
  · simpa only [extendedExpTilt, ite_eq_left hp] using cosineTilt_mean m (d * μ)
  · simpa only [extendedExpTilt, ite_eq_right hp] using expTilt_mean m d μ p

/-- At `p = 0` the extended tilt has variance `d² μ² / 2`. -/
theorem extendedExpTilt_variance_zero (m d μ : ℝ) :
    angularMean (fun θ ↦ (extendedExpTilt m d μ 0 θ - m) ^ 2) = d ^ 2 * μ ^ 2 / 2 := by
  simp [extendedExpTilt, cosineTilt_variance, mul_pow]

/-- If `p₁ + p₂ m - d ≥ 2` then the projection of the extended tilt is greater than `2`. -/
theorem extendedExpTilt_projection_positive (p₁ p₂ m d μ : ℝ)
    (hd : 0 < d) (hmargin : 2 ≤ p₁ + p₂ * m - d) :
    ∀ θ, 2 < p₁ + p₂ * extendedExpTilt m d μ p₂ θ := by
  intro θ
  by_cases hp : p₂ = 0
  · simp only [hp, zero_mul, add_zero] at hmargin ⊢
    linarith
  · simp only [extendedExpTilt, ite_eq_right hp]
    exact lt_of_le_of_lt hmargin (expTilt_projection_lower p₁ p₂ m d μ hp hd θ)

/-- A positive smooth `2π`-periodic density of total mass one on the line. -/
structure CircleDensity where
  /-- The density. -/
  rate : ℝ → ℝ
  /-- The angular density is smooth on the real line. -/
  smooth : ContDiff ℝ (∞ : WithTop ℕ∞) rate
  /-- The angular density is pointwise positive. -/
  positive : ∀ θ, 0 < rate θ
  /-- The angular density has period `2π`. -/
  periodic : Function.Periodic rate (2 * Real.pi)
  /-- The integral of the density over one full circle is one. -/
  integral_one : (∫ θ in (0 : ℝ)..(2 * Real.pi), rate θ) = 1

/-- The phase map `θ ↦ ∫₀^θ rate`. -/
@[expose] def phaseMap (d : CircleDensity) (θ : ℝ) : ℝ := ∫ x in (0 : ℝ)..θ, d.rate x

/-- The phase map has derivative `rate`. -/
theorem phaseMap_hasDerivAt (d : CircleDensity) (θ : ℝ) :
    HasDerivAt (phaseMap d) (d.rate θ) θ := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact d.smooth.continuous.intervalIntegrable _ _
  · exact d.smooth.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
  · exact d.smooth.continuous.continuousAt

/-- The phase map is smooth. -/
private theorem phaseMap_contDiff (d : CircleDensity) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (phaseMap d) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun θ ↦ (phaseMap_hasDerivAt d θ).differentiableAt, ?_⟩
  rw [funext fun θ ↦ (phaseMap_hasDerivAt d θ).deriv]
  exact d.smooth

/-- The phase map is strictly increasing. -/
theorem phaseMap_strictMono (d : CircleDensity) : StrictMono (phaseMap d) :=
  strictMono_of_hasDerivAt_pos (phaseMap_hasDerivAt d) d.positive

/-- The phase map vanishes at zero. -/
private theorem phaseMap_zero (d : CircleDensity) : phaseMap d 0 = 0 := by simp [phaseMap]

/-- The phase map sends `2π` to one. -/
private theorem phaseMap_fullTurn (d : CircleDensity) :
    phaseMap d (2 * Real.pi) = 1 := d.integral_one

/-- A full turn in the angle adds one to the phase. -/
private theorem phaseMap_add_fullTurn (d : CircleDensity) (θ : ℝ) :
    phaseMap d (θ + 2 * Real.pi) = phaseMap d θ + 1 := by
  have h := d.periodic.intervalIntegral_add_eq_add 0 θ
    (fun a b ↦ d.smooth.continuous.intervalIntegrable a b)
  simpa only [phaseMap, zero_add, d.integral_one] using h

/-- The phase map sends `n · 2π` to `n`. -/
private theorem phaseMap_int_fullTurn (d : CircleDensity) (n : ℤ) :
    phaseMap d ((n : ℝ) * (2 * Real.pi)) = (n : ℝ) := by
  have h := d.periodic.intervalIntegral_add_zsmul_eq n 0
    (fun a b ↦ d.smooth.continuous.intervalIntegrable a b)
  simpa only [phaseMap, zero_add, d.integral_one, zsmul_eq_mul, mul_one] using h

/-- The phase map is surjective. -/
theorem phaseMap_surjective (d : CircleDensity) : Function.Surjective (phaseMap d) := by
  intro y
  obtain ⟨n, hn⟩ := exists_nat_gt |y|
  have hy := abs_le.mp hn.le
  have hlo : phaseMap d (-(n : ℝ) * (2 * Real.pi)) = -(n : ℝ) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using phaseMap_int_fullTurn d (-(n : ℤ))
  have hhi : phaseMap d ((n : ℝ) * (2 * Real.pi)) = (n : ℝ) := by
    simpa only [Int.cast_natCast] using phaseMap_int_fullTurn d (n : ℤ)
  have hab : -(n : ℝ) * (2 * Real.pi) ≤ (n : ℝ) * (2 * Real.pi) :=
    mul_le_mul_of_nonneg_right (by linarith) Real.two_pi_pos.le
  have hmem : y ∈ Set.Icc (phaseMap d (-(n : ℝ) * (2 * Real.pi)))
      (phaseMap d ((n : ℝ) * (2 * Real.pi))) := by grind
  obtain ⟨θ, _, heq⟩ :=
    intermediate_value_Icc hab (phaseMap_contDiff d).continuous.continuousOn hmem
  exact ⟨θ, heq⟩

/-- The phase map as a homeomorphism of the line. -/
@[expose] def phaseHomeomorph (d : CircleDensity) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (phaseMap d) (phaseMap_strictMono d)
    (phaseMap_surjective d)).toHomeomorph

/-- The phase homeomorphism evaluates as the phase map. -/
private theorem phaseHomeomorph_apply (d : CircleDensity) (θ : ℝ) :
    phaseHomeomorph d θ = phaseMap d θ := rfl

/-- Adding one to the phase adds `2π` to the inverse phase. -/
private theorem phaseInverse_add_one (d : CircleDensity) (φ : ℝ) :
    (phaseHomeomorph d).symm (φ + 1) = (phaseHomeomorph d).symm φ + 2 * Real.pi := by
  apply (phaseHomeomorph d).injective
  rw [(phaseHomeomorph d).apply_symm_apply, phaseHomeomorph_apply, phaseMap_add_fullTurn,
    ← phaseHomeomorph_apply, (phaseHomeomorph d).apply_symm_apply]

/-- A function of the angle reparametrized by the phase. -/
@[expose] def rephase (d : CircleDensity) (f : ℝ → ℝ) (φ : ℝ) : ℝ :=
  f ((phaseHomeomorph d).symm φ)

/-- Rephasing turns period `2π` into period one. -/
theorem rephase_periodic (d : CircleDensity) (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) : Function.Periodic (rephase d f) 1 := by
  intro φ
  dsimp [rephase]
  rw [phaseInverse_add_one]
  exact hf _

/-- Rephasing undoes the phase map. -/
private theorem rephase_phaseMap (d : CircleDensity) (f : ℝ → ℝ) (θ : ℝ) :
    rephase d f (phaseMap d θ) = f θ :=
  congrArg f ((phaseHomeomorph d).symm_apply_apply θ)

/-- The change of variables for the constructed smooth inverse. -/
theorem integral_rephase (d : CircleDensity) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ φ in (0 : ℝ)..1, rephase d f φ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * d.rate θ := by
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := 2 * Real.pi) (f := phaseMap d) (f' := d.rate)
    (g := rephase d f) (fun θ _ ↦ phaseMap_hasDerivAt d θ)
    d.smooth.continuous.continuousOn (hf.comp (phaseHomeomorph d).symm.continuous)
  simpa only [Function.comp_apply, rephase_phaseMap, phaseMap_zero, phaseMap_fullTurn] using
    hsub.symm

open LoopMoments in
/-- The circle density `a (1 + t²) / (2π v)` of a tilt with mean `m` and variance `ρ / a`. -/
@[expose] def densityOfTilt (t : ℝ → ℝ) (a m ρ v : ℝ)
    (ha : 0 < a) (hv : 0 < v) (ht : ContDiff ℝ (∞ : WithTop ℕ∞) t)
    (hperiodic : Function.Periodic t (2 * Real.pi))
    (hmean : angularMean t = m)
    (hvar : angularMean (fun θ ↦ (t θ - m) ^ 2) = ρ / a)
    (hspeed : v = a * (1 + m ^ 2) + ρ) : CircleDensity where
  rate θ := phaseDensity a v (t θ) / (2 * Real.pi)
  smooth := ((contDiff_const.mul (contDiff_const.add (ht.pow 2))).div_const v).div_const _
  positive θ := div_pos (phaseDensity_pos a v (t θ) ha hv) Real.two_pi_pos
  periodic := by intro θ; dsimp only; rw [hperiodic θ]
  integral_one := by
    rw [intervalIntegral.integral_div]
    exact (angular_rephasing_moments t a m ρ v (ne_of_gt ha) (ne_of_gt hv)
      ht.continuous hmean hvar hspeed).1

end

end NavierStokes.SmoothLoop
