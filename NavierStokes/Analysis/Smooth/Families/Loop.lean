/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Smooth.Families.LoopMoments
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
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

The tilt of the shear ratio is built from the Poisson kernel
`K_q(θ) = (1 - q²) / (1 - 2 q cos θ + q²)`, which takes the place of the exponential tilt (C.5).
For a margin `d`, a coefficient `p` and a signed root `r` of the variance, put
`L = √(2 d² + p² r²)` and `q = p r / L`. The tilt `poissonTilt m d p r` is
`m + (2 d r / L) (cos θ - q) / (1 - 2 q cos θ + q²)`, which for `p ≠ 0` equals
`m + (d / p) (K_q - 1)`; the first form is defined for every `p` and `r`, so `p = 0` and `r = 0`
need no separate case. For `d ≠ 0` it has mean `m` and variance `r²` and is
jointly smooth in all its arguments, and for `d > 0` it keeps the projection `P_c(t)` above
`P_c(m) - d`. The two moments are instances of the mean value property on the unit disc: the
profile `(cos θ - q) / (1 - 2 q cos θ + q²)` is the real part of `z / (1 - q z)` at `z = e^{iθ}`,
and its square is the real part of a second function that is complex differentiable on the closed
disc.

The last part performs the change of parameter around the loop. A positive periodic density of total
mass one defines a phase map `θ ↦ ∫₀^θ rate`, which is a smooth homeomorphism of the line shifting
by one over each full turn. Rephasing by its inverse turns the density-weighted angular average into
the plain average over `[0, 1]`, and `densityOfTilt` builds the density from a tilt with prescribed
mean and variance.

## Main definitions

* `angularMean`: the average over one full turn.
* `poissonTilt`: the tilt with prescribed mean, variance and one-sided projection bound.
* `CircleDensity`, `phaseMap`, `phaseHomeomorph`, `rephase`: the change of parameter.
* `densityOfTilt`: the circle density of a tilt.

## Main results

* `poissonTilt_mean`, `poissonTilt_variance`: the tilt has mean `m` and variance `r²`.
* `poissonTilt_projection`: the projection of the tilt stays above `2`.
* `poissonTilt_smooth_family`: the tilt is jointly smooth in smooth families of its arguments.
* `integral_rephase`: rephasing turns the density-weighted average into the plain average.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma C.1: the properties of the tilted family stated after (C.5), the variance
  requirement (C.10), and the change of parameter around the loop.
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

/-- The mean value property on the unit circle: if `f` is continuous on the closed unit disc and
complex differentiable inside it, the angular mean of the real part of `f (e^{iθ})` is the real
part of `f 0`. -/
private theorem angularMean_re_circleMap {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (Metric.ball 0 1)) :
    angularMean (fun θ ↦ (f (circleMap 0 1 θ)).re) = (f 0).re := by
  have hint : CircleIntegrable f 0 1 := ContinuousOn.circleIntegrable zero_le_one
    (hf.continuousOn.mono
      (Metric.sphere_subset_closedBall.trans_eq (closure_ball 0 one_ne_zero).symm))
  have hmean : Real.circleAverage f 0 1 = f 0 := DiffContOnCl.circleAverage (by simpa using hf)
  have h := Complex.reCLM.circleAverage_comp_comm hint
  rw [hmean] at h
  simpa only [angularMean, div_eq_inv_mul, Real.circleAverage_def, smul_eq_mul,
    Function.comp_apply, Complex.reCLM_apply] using h

/-- The denominator `1 - 2 q cos θ + q²` of the Poisson kernel of radius `q`. -/
private def poissonDenom (q θ : ℝ) : ℝ := 1 - 2 * q * Real.cos θ + q ^ 2

/-- The profile `(cos θ - q) / (1 - 2 q cos θ + q²)`, the real part of `z / (1 - q z)` at
`z = e^{iθ}`. The Poisson kernel of radius `q` is one plus `2 q` times the profile. -/
private def poissonProfile (q θ : ℝ) : ℝ := (Real.cos θ - q) / poissonDenom q θ

/-- For `|q| < 1` the Poisson denominator is positive. -/
private theorem poissonDenom_pos {q : ℝ} (hq : |q| < 1) (θ : ℝ) : 0 < poissonDenom q θ := by
  have hc : q * Real.cos θ ≤ |q| := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg q) (Real.abs_cos_le_one θ)
  have hsq : 0 < (1 - |q|) ^ 2 := pow_pos (sub_pos.mpr hq) 2
  unfold poissonDenom
  nlinarith [sq_abs q]

/-- The Poisson profile is continuous in the angle. -/
private theorem continuous_poissonProfile {q : ℝ} (hq : |q| < 1) :
    Continuous (poissonProfile q) :=
  (Real.continuous_cos.sub continuous_const).div
    ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add continuous_const)
    fun θ ↦ (poissonDenom_pos hq θ).ne'

/-- The Poisson kernel `(1 - q²) / (1 - 2 q cos θ + q²)` is one plus `2 q` times the profile. -/
private theorem one_add_two_mul_poissonProfile {q : ℝ} (hq : |q| < 1) (θ : ℝ) :
    1 + 2 * q * poissonProfile q θ = (1 - q ^ 2) / poissonDenom q θ := by
  have hD := (poissonDenom_pos hq θ).ne'
  have hdef : poissonDenom q θ = 1 - 2 * q * Real.cos θ + q ^ 2 := rfl
  unfold poissonProfile
  field_simp
  linear_combination hdef

/-- The squares of the profile and of `sin θ / (1 - 2 q cos θ + q²)` add up to
`1 / (1 - 2 q cos θ + q²)`, the squared modulus of `z / (1 - q z)` at `z = e^{iθ}`. -/
private theorem poissonProfile_sq_add {q : ℝ} (hq : |q| < 1) (θ : ℝ) :
    poissonProfile q θ ^ 2 + (Real.sin θ / poissonDenom q θ) ^ 2 = 1 / poissonDenom q θ := by
  have hD := (poissonDenom_pos hq θ).ne'
  have hdef : poissonDenom q θ = 1 - 2 * q * Real.cos θ + q ^ 2 := rfl
  unfold poissonProfile
  field_simp
  linear_combination Real.sin_sq_add_cos_sq θ - hdef

/-- For `|q| < 1` and `‖z‖ ≤ 1` the denominator `1 - q z` does not vanish. -/
private theorem one_sub_mul_ne_zero {q : ℝ} (hq : |q| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (1 : ℂ) - q * z ≠ 0 := by
  intro h
  have h1 : |q| * ‖z‖ = 1 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, ← sub_eq_zero.mp h, norm_one]
  nlinarith [abs_nonneg q, norm_nonneg z]

/-- For `|q| < 1` the function `z / (1 - q z)` is complex differentiable on the closed unit disc. -/
private theorem differentiableOn_div_one_sub {q : ℝ} (hq : |q| < 1) :
    DifferentiableOn ℂ (fun z : ℂ ↦ z / (1 - q * z)) (Metric.closedBall 0 1) :=
  differentiableOn_id.div
    ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id))
    fun _ hz ↦ one_sub_mul_ne_zero hq (mem_closedBall_zero_iff.mp hz)

/-- At `z = e^{iθ}` the number `z / (1 - q z)` has real part the Poisson profile and imaginary part
`sin θ / (1 - 2 q cos θ + q²)`. -/
private theorem div_one_sub_circleMap {q : ℝ} (hq : |q| < 1) (θ : ℝ) :
    circleMap 0 1 θ / (1 - q * circleMap 0 1 θ) =
      ⟨poissonProfile q θ, Real.sin θ / poissonDenom q θ⟩ := by
  have hD := (poissonDenom_pos hq θ).ne'
  have hdef : poissonDenom q θ = 1 - 2 * q * Real.cos θ + q ^ 2 := rfl
  rw [div_eq_iff (one_sub_mul_ne_zero hq (by simp))]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, circleMap_zero_re, circleMap_zero_im,
      one_mul, poissonProfile]
    field_simp
    linear_combination (-q) * Real.sin_sq_add_cos_sq θ + Real.cos θ * hdef
  · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, circleMap_zero_re, circleMap_zero_im,
      one_mul, poissonProfile]
    field_simp
    linear_combination Real.sin θ * hdef

/-- The Poisson profile has angular mean zero. -/
private theorem poissonProfile_mean {q : ℝ} (hq : |q| < 1) :
    angularMean (poissonProfile q) = 0 := by
  have h := angularMean_re_circleMap
    ((differentiableOn_div_one_sub hq).diffContOnCl_ball subset_rfl)
  simpa only [div_one_sub_circleMap hq, zero_div, Complex.zero_re] using h

/-- The square of the Poisson profile has angular mean `1 / (2 (1 - q²))`. -/
private theorem poissonProfile_sq_mean {q : ℝ} (hq : |q| < 1) :
    angularMean (fun θ ↦ poissonProfile q θ ^ 2) = 1 / (2 * (1 - q ^ 2)) := by
  have hne : 1 - q ^ 2 ≠ 0 := (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one q).mpr hq)).ne'
  have hk : 1 / (2 * (1 - q ^ 2)) * (1 - q ^ 2) = 1 / 2 := by field_simp
  have hdiff := differentiableOn_div_one_sub hq
  let F : ℂ → ℂ := fun z ↦ ((1 / 2 : ℝ) : ℂ) * (z / (1 - q * z) * (z / (1 - q * z))) +
    ((1 / (2 * (1 - q ^ 2)) : ℝ) : ℂ) * (1 + ((2 * q : ℝ) : ℂ) * (z / (1 - q * z)))
  have hF : DiffContOnCl ℂ F (Metric.ball 0 1) :=
    (((hdiff.mul hdiff).const_mul _).add
      (((hdiff.const_mul _).const_add _).const_mul _)).diffContOnCl_ball subset_rfl
  have hpoint (θ : ℝ) : (F (circleMap 0 1 θ)).re = poissonProfile q θ ^ 2 := by
    simp only [F, div_one_sub_circleMap hq, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    linear_combination (1 / (2 * (1 - q ^ 2))) * one_add_two_mul_poissonProfile hq θ -
      1 / 2 * poissonProfile_sq_add hq θ + (1 / poissonDenom q θ) * hk
  have h := angularMean_re_circleMap hF
  simp only [hpoint] at h
  rw [h]
  simp only [F, zero_div, mul_zero, add_zero, zero_add, mul_one, Complex.ofReal_re]

/-- The scale `L = √(2 d² + (p r)²)` of the Poisson tilt. -/
private def poissonScale (d p r : ℝ) : ℝ := Real.sqrt (2 * d ^ 2 + (p * r) ^ 2)

/-- For `d ≠ 0` the scale of the Poisson tilt is positive. -/
private theorem poissonScale_pos {d : ℝ} (hd : d ≠ 0) (p r : ℝ) : 0 < poissonScale d p r :=
  Real.sqrt_pos.mpr (by positivity)

/-- For `d ≠ 0` the radius `p r / L` of the Poisson tilt is less than one in absolute value. -/
private theorem abs_radius_lt_one {d : ℝ} (hd : d ≠ 0) (p r : ℝ) :
    |p * r / poissonScale d p r| < 1 := by
  have h2 : 0 < 2 * d ^ 2 := by positivity
  rw [abs_div, abs_of_pos (poissonScale_pos hd p r), div_lt_one (poissonScale_pos hd p r),
    poissonScale, Real.lt_sqrt (abs_nonneg _), sq_abs]
  linarith

/-- For `d ≠ 0` the radius `q = p r / L` of the Poisson tilt has `1 - q² = 2 d² / L²`. -/
private theorem one_sub_radius_sq {d : ℝ} (hd : d ≠ 0) (p r : ℝ) :
    1 - (p * r / poissonScale d p r) ^ 2 = 2 * d ^ 2 / poissonScale d p r ^ 2 := by
  have hL := pow_ne_zero 2 (poissonScale_pos hd p r).ne'
  have hsq : poissonScale d p r ^ 2 = 2 * d ^ 2 + (p * r) ^ 2 := Real.sq_sqrt (by positivity)
  rw [div_pow, eq_div_iff hL, sub_mul, one_mul, div_mul_cancel₀ _ hL, hsq]
  ring

/-- The Poisson tilt `m + (2 d r / L) (cos θ - q) / (1 - 2 q cos θ + q²)` with
`L = √(2 d² + (p r)²)` and `q = p r / L`. For `d ≠ 0`, `p` times its deviation from `m` is
`d (K_q(θ) - 1)` with the Poisson kernel `K_q`. -/
def poissonTilt (m d p r θ : ℝ) : ℝ :=
  m + 2 * d * r / poissonScale d p r * poissonProfile (p * r / poissonScale d p r) θ

/-- The Poisson tilt has period `2π`. -/
theorem poissonTilt_periodic (m d p r : ℝ) :
    Function.Periodic (poissonTilt m d p r) (2 * Real.pi) := by
  intro θ
  simp only [poissonTilt, poissonProfile, poissonDenom, Real.cos_periodic θ]

/-- For the target `r = 0` the Poisson tilt is the constant `m`. -/
theorem poissonTilt_zero_target (m d p θ : ℝ) : poissonTilt m d p 0 θ = m := by
  simp [poissonTilt]

/-- With margin `d = 0` the Poisson tilt is the constant `m`. -/
private theorem poissonTilt_zero_margin (m p r : ℝ) : poissonTilt m 0 p r = fun _ ↦ m := by
  funext θ
  simp [poissonTilt]

/-- The Poisson tilt is jointly smooth in smooth families of its mean, margin, coefficient, signed
root of the variance and angle, where the margin does not vanish. This includes `p = 0` and
`r = 0`. -/
theorem poissonTilt_smooth_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m d p r θ : E → ℝ)
    (hm : ContDiff ℝ (∞ : WithTop ℕ∞) m) (hd : ContDiff ℝ (∞ : WithTop ℕ∞) d)
    (hp : ContDiff ℝ (∞ : WithTop ℕ∞) p) (hr : ContDiff ℝ (∞ : WithTop ℕ∞) r)
    (hθ : ContDiff ℝ (∞ : WithTop ℕ∞) θ) (hdne : ∀ x, d x ≠ 0) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x ↦ poissonTilt (m x) (d x) (p x) (r x) (θ x)) := by
  have hLne (x : E) : poissonScale (d x) (p x) (r x) ≠ 0 := (poissonScale_pos (hdne x) _ _).ne'
  have hL : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x ↦ poissonScale (d x) (p x) (r x)) :=
    ((contDiff_const.mul (hd.pow 2)).add ((hp.mul hr).pow 2)).sqrt fun x ↦ by
      have := hdne x
      positivity
  have hq : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x ↦ p x * r x / poissonScale (d x) (p x) (r x)) :=
    (hp.mul hr).div hL hLne
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x ↦ Real.cos (θ x)) := Real.contDiff_cos.comp hθ
  exact hm.add ((((contDiff_const.mul hd).mul hr).div hL hLne).mul
    ((hc.sub hq).div ((contDiff_const.sub ((contDiff_const.mul hq).mul hc)).add (hq.pow 2))
      fun x ↦ (poissonDenom_pos (abs_radius_lt_one (hdne x) _ _) (θ x)).ne'))

/-- The Poisson tilt is smooth in the angle. -/
theorem poissonTilt_contDiff (m d p r : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (poissonTilt m d p r) := by
  by_cases hd : d = 0
  · rw [hd, poissonTilt_zero_margin]
    exact contDiff_const
  · exact poissonTilt_smooth_family (fun _ ↦ m) (fun _ ↦ d) (fun _ ↦ p) (fun _ ↦ r) id
      contDiff_const contDiff_const contDiff_const contDiff_const contDiff_id fun _ ↦ hd

/-- The Poisson tilt has angular mean `m`. -/
theorem poissonTilt_mean (m d p r : ℝ) : angularMean (poissonTilt m d p r) = m := by
  by_cases hd : d = 0
  · rw [hd, poissonTilt_zero_margin, angularMean_const]
  · have hq := abs_radius_lt_one hd p r
    change angularMean (fun θ ↦ m + 2 * d * r / poissonScale d p r *
      poissonProfile (p * r / poissonScale d p r) θ) = m
    rw [angularMean_add _ _ continuous_const
        (continuous_const.fun_mul (continuous_poissonProfile hq)),
      angularMean_const, angularMean_const_mul, poissonProfile_mean hq, mul_zero, add_zero]

/-- For `d ≠ 0` the Poisson tilt has variance `r²` about `m`. -/
theorem poissonTilt_variance (m d p r : ℝ) (hd : d ≠ 0) :
    angularMean (fun θ ↦ (poissonTilt m d p r θ - m) ^ 2) = r ^ 2 := by
  have hL := (poissonScale_pos hd p r).ne'
  simp only [poissonTilt, add_sub_cancel_left, mul_pow, angularMean_const_mul,
    poissonProfile_sq_mean (abs_radius_lt_one hd p r), one_sub_radius_sq hd]
  field_simp

/-- If `0 < d` and `2 ≤ p₁ + p * m - d`, then `2 < p₁ + p * poissonTilt m d p r θ` at every angle
`θ`: the projection `P_c(t) = p₁ + p t` of the tilt stays above `P_c(m) - d`. -/
theorem poissonTilt_projection (p₁ m d p r : ℝ) (hd : 0 < d)
    (hmargin : 2 ≤ p₁ + p * m - d) :
    ∀ θ, 2 < p₁ + p * poissonTilt m d p r θ := by
  intro θ
  have hq := abs_radius_lt_one hd.ne' p r
  have hK : 0 < 1 + 2 * (p * r / poissonScale d p r) *
      poissonProfile (p * r / poissonScale d p r) θ := by
    rw [one_add_two_mul_poissonProfile hq]
    exact div_pos (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hq)) (poissonDenom_pos hq θ)
  have hid : p * poissonTilt m d p r θ = p * m + d * (2 * (p * r / poissonScale d p r) *
      poissonProfile (p * r / poissonScale d p r) θ) := by
    unfold poissonTilt
    ring
  rw [hid]
  linarith [mul_pos hd hK]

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
