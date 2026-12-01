/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.SphericalBessel.IntegralRepresentation
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Legendre.ZonalBernstein
public import PDE.Analysis.SpecialFunctions.Legendre.Completeness
public import PDE.Analysis.SpecialFunctions.SphericalBessel.Bounds
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The plane-wave expansion

## Motivation

Section 7.5 of Hou, Wang and Yang starts from the expansion
`e^{izt} = ∑ₙ (2n + 1) iⁿ j_n(z) P_n(t)` for `t ∈ [-1, 1]`. Does this series converge to the
plane wave at every point?

## The idea

The coefficients are small: `(2n + 1) |j_n(z)| ≤ |z|ⁿ / n!`, and `|P_n| ≤ 1` on `[-1, 1]`. So the
series converges uniformly in `t = cos θ` and its sum `G` is continuous. The Legendre integral
`∫ cos (z t + ψ) P_l(t) dt = 2 cos (ψ + lπ/2) j_l(z)` says that `cos (z t + ψ)` and `G` have the
same integrals against every `P_l`: on the side of `G` one integrates term by term and uses the
orthogonality of the Legendre polynomials. The difference is continuous and orthogonal to every
Legendre polynomial, so it vanishes almost everywhere by the completeness of the Legendre
functions, and then everywhere by continuity. The phases `ψ = 0` and `ψ = -π/2` give the real
and the imaginary part of `e^{izt}`.

## Main results

* `two_mul_add_one_mul_abs_sphericalBesselJ_le`, `summable_two_mul_add_one_mul_abs_sphericalBesselJ`
  (all `n`, all real `z`): `(2n + 1) |j_n(z)| ≤ |z|ⁿ / n!`, and the sum over `n` converges.
* `hasSum_cos_add_legendre` (all real `z`, `ψ`, all `t ∈ [-1, 1]`):
  `cos (z t + ψ) = ∑ₙ (2n + 1) cos (ψ + nπ/2) j_n(z) P_n(t)`.
* `hasSum_exp_legendre` (all real `z`, all `t ∈ [-1, 1]`):
  `e^{izt} = ∑ₙ (2n + 1) iⁿ j_n(z) P_n(t)`, the display of p. 68 of arXiv:2509.25116v3.

## Relations

The order of the argument is the reverse of the paper's. The paper takes the expansion as known
and reads the Legendre integral off it by orthogonality. Here the integral is
`integral_cos_mul_legendre` of `IntegralRepresentation`, proved through the spherical Bessel
equation, and the expansion follows from it with
`ae_eq_zero_of_forall_integral_legendre_mul_eq_zero` of `Legendre.Completeness`. The decay of the
coefficients is `abs_sphericalBesselJ_le_abs_pow` of `SphericalBessel.Bounds`, and `|P_n| ≤ 1` is
`abs_zonalHarmonic_le_one`.

## What stays open

Complex `z`, and `t` outside `[-1, 1]`, where the series still converges, are not treated.
-/

@[expose] public section

open Real Set Polynomial MeasureTheory
open scoped Nat

namespace PDE.Analysis.SpecialFunctions

open CAS.Analysis.SpecialFunctions

/-- `n! (2n + 1) ≤ (2n + 1)‼` for every `n`. -/
private theorem factorial_mul_le_doubleFactorial (n : ℕ) : n ! * (2 * n + 1) ≤ (2 * n + 1)‼ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, Nat.doubleFactorial_add_two,
      Nat.factorial_succ]
    calc (n + 1) * n ! * (2 * n + 1 + 2) = (2 * n + 1 + 2) * ((n + 1) * n !) := by ring
      _ ≤ (2 * n + 1 + 2) * (n ! * (2 * n + 1)) := by
          apply Nat.mul_le_mul_left
          rw [mul_comm (n !)]
          exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 * n + 1 + 2) * (2 * n + 1)‼ := Nat.mul_le_mul_left _ ih

/-- The coefficients of the plane-wave expansion decay like the exponential series:
`(2n + 1) |j_n(z)| ≤ |z|ⁿ / n!` for every `n` and every real `z`. -/
theorem two_mul_add_one_mul_abs_sphericalBesselJ_le (n : ℕ) (z : ℝ) :
    (2 * (n : ℝ) + 1) * |sphericalBesselJ n z| ≤ |z| ^ n / n ! := by
  have h := abs_sphericalBesselJ_le_abs_pow n z
  have hf : ((n ! : ℕ) : ℝ) * (2 * n + 1) ≤ ((2 * n + 1)‼ : ℕ) := by
    exact_mod_cast factorial_mul_le_doubleFactorial n
  have hd : (0 : ℝ) < ((2 * n + 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hn : (0 : ℝ) < (n ! : ℕ) := by exact_mod_cast Nat.factorial_pos n
  have hz : 0 ≤ |z| ^ n := by positivity
  calc (2 * (n : ℝ) + 1) * |sphericalBesselJ n z|
      ≤ (2 * n + 1) * (|z| ^ n / (2 * n + 1)‼) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ |z| ^ n / n ! := by
        rw [mul_div_assoc', div_le_div_iff₀ hd hn]
        nlinarith [mul_le_mul_of_nonneg_left hf hz]

/-- For every real `z` the series `∑ₙ (2n + 1) |j_n(z)|` converges. -/
theorem summable_two_mul_add_one_mul_abs_sphericalBesselJ (z : ℝ) :
    Summable fun n : ℕ ↦ (2 * (n : ℝ) + 1) * |sphericalBesselJ n z| :=
  Summable.of_nonneg_of_le (fun n ↦ by positivity)
    (fun n ↦ two_mul_add_one_mul_abs_sphericalBesselJ_le n z) (Real.summable_pow_div_factorial |z|)

/-- **The plane-wave expansion in the polar angle.** For all real `z`, `ψ` and every
`θ ∈ [0, π]`, `cos (z cos θ + ψ) = ∑ₙ (2n + 1) cos (ψ + nπ/2) j_n(z) S_n(θ)` with the zonal
harmonics `S_n(θ) = P_n(cos θ)`. The difference of the two sides is continuous and orthogonal to
every `S_l` for the weight `sin θ`, by the Legendre integral and by term-by-term integration, so
it vanishes by completeness. -/
theorem hasSum_cos_add_zonalHarmonic (z ψ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    HasSum (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * cos (ψ + n * (π / 2)) * sphericalBesselJ n z *
      zonalHarmonic n θ) (cos (z * cos θ + ψ)) := by
  set a : ℕ → ℝ := fun n ↦ (2 * (n : ℝ) + 1) * cos (ψ + n * (π / 2)) * sphericalBesselJ n z
    with ha
  set A : ℕ → ℝ := fun n ↦ (2 * (n : ℝ) + 1) * |sphericalBesselJ n z| with hA
  have hAsum : Summable A := summable_two_mul_add_one_mul_abs_sphericalBesselJ z
  have hA0 : ∀ n, 0 ≤ A n := fun n ↦ by positivity
  have haA : ∀ n, |a n| ≤ A n := fun n ↦ by
    simp only [ha, hA]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n + 1)]
    calc (2 * (n : ℝ) + 1) * |cos (ψ + n * (π / 2))| * |sphericalBesselJ n z|
        ≤ (2 * (n : ℝ) + 1) * 1 * |sphericalBesselJ n z| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity)) (abs_nonneg _)
      _ = (2 * (n : ℝ) + 1) * |sphericalBesselJ n z| := by ring
  have hterm : ∀ n x, |a n * zonalHarmonic n x| ≤ A n := fun n x ↦ by
    rw [abs_mul]
    exact (mul_le_mul (haA n) (abs_zonalHarmonic_le_one n x) (abs_nonneg _) (hA0 n)).trans
      (mul_one _).le
  have hcz : ∀ n, Continuous (zonalHarmonic n) := fun n ↦
    (legendre n).continuous.comp Real.continuous_cos
  -- The sum of the series is a continuous function.
  set G : ℝ → ℝ := fun x ↦ ∑' n, a n * zonalHarmonic n x with hG
  have hGsum : ∀ x, Summable fun n ↦ a n * zonalHarmonic n x := fun x ↦
    Summable.of_norm_bounded hAsum fun n ↦ by rw [Real.norm_eq_abs]; exact hterm n x
  have hGc : Continuous G :=
    continuous_tsum (fun n ↦ continuous_const.mul (hcz n)) hAsum fun n x ↦ by
      rw [Real.norm_eq_abs]
      exact hterm n x
  have hwave : Continuous fun x : ℝ ↦ cos (z * cos x + ψ) := by fun_prop
  set h : ℝ → ℝ := fun x ↦ cos (z * cos x + ψ) - G x with hh
  have hhc : Continuous h := hwave.sub hGc
  -- The difference is orthogonal to every zonal harmonic.
  have hmom : ∀ l, ∫ x in (0 : ℝ)..π, (legendre l).eval (Real.cos x) * h x * Real.sin x = 0 := by
    intro l
    have h1 : ∫ x in (0 : ℝ)..π, zonalHarmonic l x * cos (z * cos x + ψ) * sin x =
        2 * cos (ψ + l * (π / 2)) * sphericalBesselJ l z := by
      rw [← integral_cos_mul_legendre l ψ z, ← integral_comp_cos_mul_sin
        (g := fun t ↦ cos (z * t + ψ) * (legendre l).eval t)
        ((by fun_prop : Continuous fun t : ℝ ↦ cos (z * t + ψ)).mul (legendre l).continuous)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [zonalHarmonic]
      ring
    have h3 : ∀ n, ∫ x in (0 : ℝ)..π, zonalHarmonic l x * (a n * zonalHarmonic n x) * sin x =
        if n = l then a l * (2 / (2 * (l : ℝ) + 1)) else 0 := by
      intro n
      have e : ∫ x in (0 : ℝ)..π, zonalHarmonic l x * (a n * zonalHarmonic n x) * sin x =
          ∫ t in (-1 : ℝ)..1, a n * ((legendre l).eval t * (legendre n).eval t) := by
        rw [← integral_comp_cos_mul_sin
          (g := fun t ↦ a n * ((legendre l).eval t * (legendre n).eval t))
          (continuous_const.mul ((legendre l).continuous.mul (legendre n).continuous))]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp only [zonalHarmonic]
        ring
      rw [e, intervalIntegral.integral_const_mul, integral_legendre_mul_legendre]
      by_cases hnl : n = l
      · subst hnl
        simp
      · have hln : ¬l = n := fun h ↦ hnl h.symm
        simp [hnl, hln]
    have h2 : HasSum
        (fun n ↦ ∫ x in (0 : ℝ)..π, zonalHarmonic l x * (a n * zonalHarmonic n x) * sin x)
        (∫ x in (0 : ℝ)..π, zonalHarmonic l x * G x * sin x) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ A n)
        (fun n ↦ ?_) (fun n ↦ ?_) ?_ ?_ ?_
      · exact (((hcz l).mul (continuous_const.mul (hcz n))).mul
          Real.continuous_sin).aestronglyMeasurable
      · refine ae_of_all _ fun x _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |zonalHarmonic l x| * |a n * zonalHarmonic n x| * |sin x| ≤ 1 * A n * 1 :=
              mul_le_mul (mul_le_mul (abs_zonalHarmonic_le_one l x) (hterm n x) (abs_nonneg _)
                zero_le_one) (abs_sin_le_one x) (abs_nonneg _) (by simpa using hA0 n)
          _ = A n := by ring
      · exact ae_of_all _ fun _ _ ↦ hAsum
      · exact intervalIntegrable_const
      · exact ae_of_all _ fun x _ ↦ ((hGsum x).hasSum.mul_left _).mul_right _
    have h4 : ∫ x in (0 : ℝ)..π, zonalHarmonic l x * G x * sin x =
        a l * (2 / (2 * (l : ℝ) + 1)) := by
      refine h2.unique ?_
      simp only [h3]
      exact hasSum_ite_eq l _
    have e : ∀ x, (legendre l).eval (Real.cos x) * h x * Real.sin x =
        zonalHarmonic l x * cos (z * cos x + ψ) * sin x - zonalHarmonic l x * G x * sin x :=
      fun x ↦ by
        simp only [hh, zonalHarmonic]
        ring
    have hi1 : IntervalIntegrable (fun x ↦ zonalHarmonic l x * cos (z * cos x + ψ) * sin x)
        volume 0 π := (((hcz l).mul hwave).mul Real.continuous_sin).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x ↦ zonalHarmonic l x * G x * sin x) volume 0 π :=
      (((hcz l).mul hGc).mul Real.continuous_sin).intervalIntegrable _ _
    simp only [e]
    rw [intervalIntegral.integral_sub hi1 hi2, h1, h4]
    simp only [ha]
    have hl : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  -- Completeness, then continuity.
  have hae : h =ᵐ[volume.restrict (Ioo 0 π)] 0 :=
    ae_eq_zero_of_forall_integral_legendre_mul_eq_zero (memLp_polarAngleMeasure hhc 2) hmom
  have hIoo : EqOn h 0 (Ioo 0 π) :=
    Measure.eqOn_Ioo_of_ae_eq volume hae hhc.continuousOn continuousOn_const
  have hIcc : EqOn h 0 (Icc 0 π) := by
    have hcl := hIoo.closure hhc continuous_const
    rwa [closure_Ioo Real.pi_pos.ne] at hcl
  have hzero : cos (z * cos θ + ψ) - G θ = 0 := hIcc hθ
  rw [sub_eq_zero.mp hzero]
  exact (hGsum θ).hasSum

/-- **The plane-wave expansion, real form.** For all real `z`, `ψ` and every `t ∈ [-1, 1]`,
`cos (z t + ψ) = ∑ₙ (2n + 1) cos (ψ + nπ/2) j_n(z) P_n(t)`. This is
`hasSum_cos_add_zonalHarmonic` at `θ = arccos t`. -/
theorem hasSum_cos_add_legendre (z ψ : ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * cos (ψ + n * (π / 2)) * sphericalBesselJ n z *
      (legendre n).eval t) (cos (z * t + ψ)) := by
  have h := hasSum_cos_add_zonalHarmonic z ψ
    (θ := Real.arccos t) ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩
  simp only [zonalHarmonic, Real.cos_arccos ht.1 ht.2] at h
  exact h

/-- **The plane-wave expansion** (Hou, Wang and Yang, arXiv:2509.25116v3, p. 68). For every real
`z` and every `t ∈ [-1, 1]`, `e^{izt} = ∑ₙ (2n + 1) iⁿ j_n(z) P_n(t)`. The real part is
`hasSum_cos_add_legendre` at the phase `0` and the imaginary part at the phase `-π/2`, because
`iⁿ = cos (nπ/2) + i sin (nπ/2)`. -/
theorem hasSum_exp_legendre (z : ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (2 * (n : ℂ) + 1) * Complex.I ^ n * (sphericalBesselJ n z : ℂ) *
      (((legendre n).eval t : ℝ) : ℂ)) (Complex.exp (Complex.I * z * t)) := by
  have hc := Complex.hasSum_ofReal.mpr (hasSum_cos_add_legendre z 0 ht)
  have hs := (Complex.hasSum_ofReal.mpr (hasSum_cos_add_legendre z (-(π / 2)) ht)).mul_left
    Complex.I
  have hsum := hc.add hs
  have hval : ((cos (z * t + 0) : ℝ) : ℂ) + Complex.I * ((cos (z * t + -(π / 2)) : ℝ) : ℂ) =
      Complex.exp (Complex.I * z * t) := by
    rw [show Complex.I * (z : ℂ) * (t : ℂ) = ((z * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, add_zero, ← sub_eq_add_neg, cos_sub_pi_div_two]
    ring
  rw [hval] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [I_pow_eq_cos_add_sin, zero_add,
    show -(π / 2) + (n : ℝ) * (π / 2) = n * (π / 2) - π / 2 by ring, cos_sub_pi_div_two]
  push_cast
  ring

end PDE.Analysis.SpecialFunctions
