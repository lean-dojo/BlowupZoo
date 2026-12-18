/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Integral.Prod
public import NavierStokes.Torus.Inverse
public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.PSeries

/-!
# Fourier coefficients of smooth periodic functions

The torus inverses of Lemmas 8.2 and 8.6 need Fourier data. Coefficients of a unit-periodic function
on the plane are iterated unit-interval integrals, first in `x` and then in `y`, and they agree with
the torus coefficients of the descended function.

Decay comes from integration by parts. On a frequency whose first coordinate dominates, each
integration in `x` gains a factor of the frequency, and swapping the coordinates handles the other
case. A `p`-th weighted moment therefore uses only the values and the `p`-th pure derivatives on the
unit square, and summability of `weight⁻⁴` over the lattice turns this into a finite-loss bound for
the seminorm of `TorusInverse`.

The last part descends an arbitrary continuous unit-periodic function to the torus, proves pointwise
Fourier reconstruction for smooth ones, and shows that the directional inverse solves `∂_d u = f`
for zero-mean smooth periodic data.

## Main definitions

* `UnitPeriodic`: unit periodicity on the plane.
* `coefficient`: the two-dimensional Fourier coefficient.
* `descend`: a unit-periodic function descended to the torus.

## Main results

* `coefficient_polynomial_bound`, `rapid_coefficient`: the finite-loss moment bounds and rapid
  decay of the coefficients.
* `coefficient_seminorm_bound`: the finite-loss estimate for the seminorm of `TorusInverse`.
* `series_coefficient`: pointwise Fourier reconstruction.
* `inverse_solves_smooth_periodic`: the directional inverse solves `∂_d u = f`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 8.2, Step 3: the bound (8.10) by torus derivatives of the source; Lemma 8.6.
-/

public section

noncomputable section

namespace NavierStokes.SmoothFourierData

open Set Function MeasureTheory TorusInverse
open scoped BigOperators ContDiff Interval Topology

/-- The unit-period Fourier coefficient of a function on the line. -/
@[expose] def unitCoeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  AddCircle.fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f n

/-- The unit-period coefficient as the integral of `e(-n x) f x` over `[0, 1]`. -/
theorem unitCoeff_eq_integral (f : ℝ → ℂ) (n : ℤ) :
    unitCoeff f n = ∫ x in (0 : ℝ)..1, AddCircle.fourier (-n) (x : UnitAddCircle) * f x := by
  have h := AddCircle.fourierCoeffOn_eq_integral f n (show (0 : ℝ) < 1 by norm_num)
  simpa [unitCoeff, AddCircle.fourier_coe_apply, smul_eq_mul] using h

/-- Unit-period coefficients are linear in scalar multiples. -/
theorem unitCoeff_const_mul (f : ℝ → ℂ) (c : ℂ) (n : ℤ) :
    unitCoeff (fun x ↦ c * f x) n = c * unitCoeff f n :=
  AddCircle.fourierCoeffOn_const_mul f c n (show (0 : ℝ) < 1 by norm_num)

/-- A pointwise bound on `[0, 1]` bounds every unit-period coefficient. -/
private theorem unitCoeff_norm_le {f : ℝ → ℂ} {C : ℝ} (n : ℤ)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ C) : ‖unitCoeff f n‖ ≤ C := by
  rw [unitCoeff_eq_integral]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := C) (f := fun x ↦ AddCircle.fourier (-n) (x : UnitAddCircle) * f x)
    (fun x hx ↦ by
      have hx' : x ∈ Icc (0 : ℝ) 1 := by grind
      simpa only [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul] using hb x hx')
  simpa only [sub_zero, abs_one, mul_one] using h

/-- The boundary term cancels because the endpoint values agree. -/
private theorem unitCoeff_of_hasDerivAt {f f' : ℝ → ℂ} {n : ℤ} (hn : n ≠ 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') (hp : f 1 = f 0) :
    unitCoeff f n = (omega * (n : ℂ))⁻¹ * unitCoeff f' n := by
  have h := AddCircle.fourierCoeffOn_of_hasDerivAt (show (0 : ℝ) < 1 by norm_num) hn
    (fun x _ ↦ hd x) (hc.intervalIntegrable 0 1)
  have hden : -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = -(omega * (n : ℂ)) := by
    unfold omega
    ring
  simpa only [unitCoeff, hp, sub_self, mul_zero, sub_zero, Complex.ofReal_one,
    Complex.ofReal_zero, one_mul, zero_sub, hden, one_div, inv_neg, neg_mul_neg] using h

/-- Unit-periodicity in both coordinates, expressed on the universal cover. -/
@[expose] def UnitPeriodic (f : Plane → ℂ) : Prop :=
  ∀ z : Plane, ∀ k : Frequency, f (z + ((k.1 : ℝ), (k.2 : ℝ))) = f z

/-- The first coordinate derivative. -/
@[expose] noncomputable def partialX (f : Plane → ℂ) (z : Plane) : ℂ := fderiv ℝ f z (1, 0)

/-- The `p`-th pure derivative in the first coordinate. -/
@[expose] noncomputable def xJet (p : ℕ) (f : Plane → ℂ) : Plane → ℂ := partialX^[p] f

/-- The zeroth first-coordinate jet is the function. -/
@[simp] theorem xJet_zero (f : Plane → ℂ) : xJet 0 f = f := by rfl

/-- The next first-coordinate jet differentiates the previous one. -/
theorem xJet_succ (p : ℕ) (f : Plane → ℂ) : xJet (p + 1) f = partialX (xJet p f) :=
  Function.iterate_succ_apply' partialX p f

/-- The first-coordinate derivative of a smooth function is smooth. -/
theorem partialX_smooth {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialX f) :=
  (ContinuousLinearMap.apply ℝ ℂ (1, 0)).contDiff.comp
    (hf.fderiv_right (by simp))

/-- Every first-coordinate jet of a smooth function is smooth. -/
private theorem xJet_smooth {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (p : ℕ) :
    ContDiff ℝ ∞ (xJet p f) :=
  Function.Iterate.rec (ContDiff ℝ ∞) hf (fun _ ↦ partialX_smooth) p

/-- The first-coordinate derivative of a unit-periodic function is unit-periodic. -/
private theorem partialX_periodic {f : Plane → ℂ} (hf : UnitPeriodic f) :
    UnitPeriodic (partialX f) := by
  intro z k
  have hfun : (fun w : Plane ↦ f (w + ((k.1 : ℝ), (k.2 : ℝ)))) = f := funext fun w ↦ hf w k
  have h := congrArg (fun g : Plane → ℂ ↦ fderiv ℝ g z) hfun
  rw [fderiv_comp_add_right] at h
  exact congrArg (fun L : Plane →L[ℝ] ℂ ↦ L (1, 0)) h

/-- Every first-coordinate jet of a unit-periodic function is unit-periodic. -/
private theorem xJet_periodic {f : Plane → ℂ} (hf : UnitPeriodic f) (p : ℕ) :
    UnitPeriodic (xJet p f) :=
  Function.Iterate.rec UnitPeriodic hf (fun _ ↦ partialX_periodic) p

/-- The derivative of a horizontal slice is the first-coordinate derivative. -/
theorem hasDerivAt_slice {f : Plane → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (x, y)) :
    HasDerivAt (fun t ↦ f (t, y)) (partialX f (x, y)) x :=
  hf.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

/-- The two-dimensional Fourier coefficient, with the first coordinate integrated first. -/
@[expose] def coefficient (f : Plane → ℂ) (k : Frequency) : ℂ :=
  unitCoeff (fun y ↦ unitCoeff (fun x ↦ f (x, y)) k.1) k.2

/-- A pointwise bound on the unit square bounds every coefficient. -/
private theorem coefficient_norm_le {f : Plane → ℂ} {C : ℝ} (k : Frequency)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖f (x, y)‖ ≤ C) :
    ‖coefficient f k‖ ≤ C :=
  unitCoeff_norm_le k.2 fun y hy ↦ unitCoeff_norm_le k.1 fun x hx ↦ hb x hx y hy

/-- One integration by parts in `x`: for `k.1 ≠ 0` the coefficient is `(2π i k.1)⁻¹` times the
coefficient of `∂_x f`. -/
theorem coefficient_partialX {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : UnitPeriodic f) {k : Frequency} (hk : k.1 ≠ 0) :
    coefficient f k = (omega * (k.1 : ℂ))⁻¹ * coefficient (partialX f) k := by
  have heq : (fun y ↦ unitCoeff (fun x ↦ f (x, y)) k.1) =
      (fun y ↦ (omega * (k.1 : ℂ))⁻¹ * unitCoeff (fun x ↦ partialX f (x, y)) k.1) := by
    funext y
    apply unitCoeff_of_hasDerivAt hk
    · intro x
      exact hasDerivAt_slice ((hf.differentiable (by simp)) (x, y))
    · exact (partialX_smooth hf).continuous.comp (continuous_id.prodMk continuous_const)
    · simpa using hp (0, y) (1, 0)
  unfold coefficient
  rw [heq, unitCoeff_const_mul]

/-- Repeated Fourier integration by parts in the first coordinate. -/
private theorem coefficient_xJet {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : UnitPeriodic f) {k : Frequency} (hk : k.1 ≠ 0) (p : ℕ) :
    coefficient f k = (omega * (k.1 : ℂ))⁻¹ ^ p * coefficient (xJet p f) k := by
  induction p with
  | zero => simp only [pow_zero, one_mul, xJet_zero]
  | succ p ih =>
      rw [ih, coefficient_partialX (xJet_smooth hf p) (xJet_periodic hp p) hk,
        xJet_succ, pow_succ, mul_assoc]

/-- The negative Fourier character on the unit square. -/
@[expose] def kernel (k : Frequency) (z : Plane) : ℂ :=
  AddCircle.fourier (-k.1) (z.1 : UnitAddCircle) * AddCircle.fourier (-k.2) (z.2 : UnitAddCircle)

/-- The character kernel is continuous. -/
private theorem kernel_continuous (k : Frequency) : Continuous (kernel k) :=
  (((AddCircle.fourier (-k.1)).continuous.comp (AddCircle.continuous_mk' 1)).comp
    continuous_fst).mul
    (((AddCircle.fourier (-k.2)).continuous.comp (AddCircle.continuous_mk' 1)).comp continuous_snd)

/-- The coefficient as the double integral of the kernel against the function. -/
theorem coefficient_eq_doubleIntegral (f : Plane → ℂ) (k : Frequency) :
    coefficient f k = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, kernel k (x, y) * f (x, y) := by
  unfold coefficient
  rw [unitCoeff_eq_integral]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [unitCoeff_eq_integral, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  unfold kernel
  ring

/-- Fubini on the unit square for a continuous function. -/
private theorem integral_square_swap {f : Plane → ℂ} (hf : Continuous f) :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f (x, y)) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (x, y) := by
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply (integral_integral_swap ?_).symm
  change Integrable f ((volume.restrict (Ioc (0 : ℝ) 1)).prod
    (volume.restrict (Ioc (0 : ℝ) 1)))
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- The function with its two coordinates exchanged. -/
@[expose] noncomputable def swapFunction (f : Plane → ℂ) : Plane → ℂ := fun z ↦ f (z.2, z.1)

/-- Swapping the coordinates preserves smoothness. -/
theorem swapFunction_smooth {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (swapFunction f) := hf.comp (contDiff_snd.prodMk contDiff_fst)

/-- Swapping the coordinates preserves unit-periodicity. -/
theorem swapFunction_periodic {f : Plane → ℂ} (hp : UnitPeriodic f) :
    UnitPeriodic (swapFunction f) := by
  intro z k
  exact hp (z.2, z.1) (k.2, k.1)

/-- The coefficient at `k` equals the coefficient of the swapped function at the swapped
frequency. -/
theorem coefficient_swap {f : Plane → ℂ} (hf : Continuous f) (k : Frequency) :
    coefficient f k = coefficient (swapFunction f) (k.2, k.1) := by
  rw [coefficient_eq_doubleIntegral, coefficient_eq_doubleIntegral,
    integral_square_swap ((kernel_continuous k).fun_mul hf)]
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  unfold kernel swapFunction
  ring

/-- The factor `2π i` has norm at least one. -/
private theorem norm_omega_ge_one : 1 ≤ ‖omega‖ := by
  have hnorm : ‖omega‖ = 2 * Real.pi := by
    simp [omega, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hnorm]
  linarith [Real.two_le_pi]

/-- Multiplying by the first frequency power is controlled by the derivative norm. -/
private theorem coefficient_first_moment {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : UnitPeriodic f) {k : Frequency} (hk : k.1 ≠ 0) (p : ℕ) {C : ℝ}
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖xJet p f (x, y)‖ ≤ C) :
    |(k.1 : ℝ)| ^ p * ‖coefficient f k‖ ≤ C := by
  have hsymbol : omega * (k.1 : ℂ) ≠ 0 :=
    mul_ne_zero omega_ne_zero (by exact_mod_cast hk)
  have hident : (omega * (k.1 : ℂ)) ^ p * coefficient f k = coefficient (xJet p f) k := by
    rw [coefficient_xJet hf hp hk p, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hsymbol, one_pow, one_mul]
  have hn := congrArg norm hident
  simp only [norm_mul, norm_pow, Complex.norm_intCast] at hn
  have hfreq : |(k.1 : ℝ)| ≤ ‖omega‖ * |(k.1 : ℝ)| :=
    le_mul_of_one_le_left (abs_nonneg _) norm_omega_ge_one
  calc
    |(k.1 : ℝ)| ^ p * ‖coefficient f k‖ ≤
        (‖omega‖ * |(k.1 : ℝ)|) ^ p * ‖coefficient f k‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hfreq p) (norm_nonneg _)
    _ = ‖coefficient (xJet p f) k‖ := hn
    _ ≤ C := coefficient_norm_le k hb

/-- A nonzero frequency with dominant first coordinate has nonzero first coordinate. -/
private theorem dominant_coordinate_ne_zero {k : Frequency} (hk : k ≠ 0)
    (hdom : |(k.2 : ℝ)| ≤ |(k.1 : ℝ)|) : k.1 ≠ 0 := fun hzero ↦
  hk (Prod.ext hzero (by exact_mod_cast abs_nonpos_iff.mp (by simpa [hzero] using hdom)))

/-- The weight of a nonzero frequency is at most three times its dominant coordinate. -/
private theorem weight_le_dominant {k : Frequency} (hk : k.1 ≠ 0)
    (hdom : |(k.2 : ℝ)| ≤ |(k.1 : ℝ)|) : weight k ≤ 3 * |(k.1 : ℝ)| := by
  have hi : (1 : ℤ) ≤ |k.1| := Int.add_one_le_iff.mpr (abs_pos.mpr hk)
  have hr : (1 : ℝ) ≤ |(k.1 : ℝ)| := by exact_mod_cast hi
  unfold weight
  linarith

/-- A moment in the dominant coordinate controls the weight moment, at the cost of `3^p`. -/
private theorem weight_moment_of_dominant {k : Frequency} {p : ℕ} {A C : ℝ}
    (hk : k.1 ≠ 0) (hdom : |(k.2 : ℝ)| ≤ |(k.1 : ℝ)|) (hA : 0 ≤ A)
    (hb : |(k.1 : ℝ)| ^ p * A ≤ C) : weight k ^ p * A ≤ 3 ^ p * C := by
  calc
    weight k ^ p * A ≤ (3 * |(k.1 : ℝ)|) ^ p * A :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (weight_pos k).le (weight_le_dominant hk hdom) p) hA
    _ = 3 ^ p * (|(k.1 : ℝ)| ^ p * A) := by rw [mul_pow]; ring
    _ ≤ 3 ^ p * C := mul_le_mul_of_nonneg_left hb (by positivity)

/-- Finite derivative loss: a p-th frequency moment uses only the values and
the p-th pure derivative in each coordinate on the unit square. -/
theorem coefficient_polynomial_bound {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : UnitPeriodic f) (p : ℕ) {C : ℝ}
    (hzero : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖f (x, y)‖ ≤ C)
    (hfirst : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖xJet p f (x, y)‖ ≤ C)
    (hsecond : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖xJet p (swapFunction f) (x, y)‖ ≤ C) (k : Frequency) :
    weight k ^ p * ‖coefficient f k‖ ≤ 3 ^ p * C := by
  by_cases hk : k = 0
  · subst k
    have hC : 0 ≤ C := (norm_nonneg _).trans (hzero 0 (by norm_num) 0 (by norm_num))
    simp only [weight, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, abs_zero, add_zero,
      one_pow, one_mul]
    exact (coefficient_norm_le 0 hzero).trans
      (le_mul_of_one_le_left hC (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)))
  rcases le_total |(k.2 : ℝ)| |(k.1 : ℝ)| with hdom | hdom
  · have hne := dominant_coordinate_ne_zero hk hdom
    exact weight_moment_of_dominant hne hdom (norm_nonneg _)
      (coefficient_first_moment hf hp hne p hfirst)
  · have hswap : (k.2, k.1) ≠ (0 : Frequency) := fun h ↦
      hk (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    have hne := dominant_coordinate_ne_zero hswap hdom
    have h := weight_moment_of_dominant hne hdom
      (norm_nonneg (coefficient (swapFunction f) (k.2, k.1)))
      (coefficient_first_moment (swapFunction_smooth hf) (swapFunction_periodic hp) hne p hsecond)
    rw [← coefficient_swap hf.continuous k] at h
    have hw : weight (k.2, k.1) = weight k := by unfold weight; dsimp; ring
    simpa only [hw] using h

/-- Smoothness on the compact unit square supplies the derivative bounds in
`coefficient_polynomial_bound`. -/
private theorem exists_coefficient_polynomial_bound {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : UnitPeriodic f) (p : ℕ) :
    ∃ C : ℝ, ∀ k : Frequency, weight k ^ p * ‖coefficient f k‖ ≤ C := by
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (xJet_smooth hf p).continuous.continuousOn
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn
    (xJet_smooth (swapFunction_smooth hf) p).continuous.continuousOn
  let C := max A (max B D)
  refine ⟨3 ^ p * C, coefficient_polynomial_bound hf hp p (fun x hx y hy ↦ ?_)
    (fun x hx y hy ↦ ?_) (fun x hx y hy ↦ ?_)⟩
  · exact (hA (x, y) ⟨hx, hy⟩).trans (by simp [C])
  · exact (hB (x, y) ⟨hx, hy⟩).trans (by simp [C])
  · exact (hD (x, y) ⟨hx, hy⟩).trans (by simp [C])

/-- `(1 + |n|)⁻²` is summable over the integers. -/
private theorem summable_integer_weight_inv_two :
    Summable (fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ 2)⁻¹) := by
  have hbase : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hNat : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
    have h : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr hbase
    simpa only [Nat.cast_add, Nat.cast_one] using h
  apply Summable.of_nat_of_neg
  · simpa only [Int.cast_natCast, Nat.abs_cast, add_comm, one_div] using hNat
  · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg,
      Nat.abs_cast, add_comm, one_div] using hNat

/-- `weight⁻⁴` is dominated by the product of the one-dimensional `(1 + |n|)⁻²` factors. -/
private theorem weight_inv_four_le_product (k : Frequency) :
    (weight k ^ 4)⁻¹ ≤ ((1 + |(k.1 : ℝ)|) ^ 2)⁻¹ * ((1 + |(k.2 : ℝ)|) ^ 2)⁻¹ := by
  have hfirst : 1 + |(k.1 : ℝ)| ≤ weight k := by
    unfold weight
    linarith [abs_nonneg (k.2 : ℝ)]
  have hsecond : 1 + |(k.2 : ℝ)| ≤ weight k := by
    unfold weight
    linarith [abs_nonneg (k.1 : ℝ)]
  rw [← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  calc
    _ ≤ weight k ^ 2 * weight k ^ 2 := by gcongr
    _ = weight k ^ 4 := by ring

/-- `weight⁻⁴` is summable over the lattice. -/
theorem summable_weight_inv_four : Summable (fun k : Frequency ↦ (weight k ^ 4)⁻¹) := by
  have hprod := summable_integer_weight_inv_two.mul_of_nonneg
    summable_integer_weight_inv_two (fun n ↦ by positivity) (fun n ↦ by positivity)
  exact Summable.of_nonneg_of_le (fun k ↦ inv_nonneg.mpr (pow_nonneg (weight_pos k).le _))
    weight_inv_four_le_product hprod

/-- Four extra powers of the weight turn a moment bound into the summable majorant `weight⁻⁴`. -/
private theorem weight_pow_mul_le_inv_four {k : Frequency} {p : ℕ} {a C : ℝ}
    (h : weight k ^ (p + 4) * a ≤ C) : weight k ^ p * a ≤ C * (weight k ^ 4)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (weight_pos k) 4)]
  calc
    weight k ^ p * a * weight k ^ 4 = weight k ^ (p + 4) * a := by rw [pow_add]; ring
    _ ≤ C := h

/-- Every smooth unit-periodic function has all weighted absolute Fourier moments.
For the p-th moment the proof uses p+4 derivatives and a summable lattice majorant. -/
theorem rapid_coefficient {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (hp : UnitPeriodic f) :
    Rapid (coefficient f) := by
  intro p
  obtain ⟨C, hC⟩ := exists_coefficient_polynomial_bound hf hp (p + 4)
  apply Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg (weight_pos k).le _) (norm_nonneg _)) _
    (summable_weight_inv_four.mul_left C)
  exact fun k ↦ weight_pow_mul_le_inv_four (hC k)

/-- A quantitative finite-loss estimate for the exact seminorm used by
`TorusInverse`. The lattice constant is finite by `summable_weight_inv_four`. -/
theorem coefficient_seminorm_bound {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : UnitPeriodic f) (p : ℕ) {C : ℝ}
    (hzero : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖f (x, y)‖ ≤ C)
    (hfirst : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖xJet (p + 4) f (x, y)‖ ≤ C)
    (hsecond : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖xJet (p + 4) (swapFunction f) (x, y)‖ ≤ C) :
    coeffSeminorm p (coefficient f) ≤
      (3 ^ (p + 4) * C) * ∑' k : Frequency, (weight k ^ 4)⁻¹ := by
  have h := (rapid_coefficient hf hp p).tsum_le_tsum (fun k ↦ weight_pow_mul_le_inv_four
    (coefficient_polynomial_bound hf hp (p + 4) hzero hfirst hsecond k))
    (summable_weight_inv_four.mul_left (3 ^ (p + 4) * C))
  simpa only [coeffSeminorm, tsum_mul_left] using h

/-! ## Identification with the torus Fourier coefficients -/

/-- A function on the torus read on the plane. -/
@[expose] noncomputable def torusLift (f : Torus → ℂ) (x : Plane) : ℂ :=
  f ((x.1 : UnitAddCircle), (x.2 : UnitAddCircle))

/-- A lifted torus function is unit-periodic. -/
private theorem torusLift_periodic (f : Torus → ℂ) : UnitPeriodic (torusLift f) := by
  intro z k
  simp [torusLift]

/-- The Fourier coefficient on the torus against Haar measure. -/
def torusCoefficient (f : Torus → ℂ) (k : Frequency) : ℂ :=
  ∫ z, torusMode (-k) z * f z ∂torusMeasure

/-- The unit-period coefficient of a lifted circle function is its circle coefficient. -/
private theorem unitCoeff_torusLift (f : UnitAddCircle → ℂ) (n : ℤ) :
    unitCoeff (fun x : ℝ ↦ f (x : UnitAddCircle)) n = AddCircle.fourierCoeff f n := by
  rw [unitCoeff_eq_integral, AddCircle.fourierCoeff_eq_intervalIntegral f n 0]
  simp only [one_div_one, zero_add, one_smul, smul_eq_mul]

/-- The integrand of a torus coefficient of a continuous function is integrable. -/
private theorem torusCoefficient_integrable (f : C(Torus, ℂ)) (k : Frequency) :
    Integrable (fun z ↦ torusMode (-k) z * f z) torusMeasure := by
  apply (integrable_const (‖f‖ : ℝ)).mono'
    ((torusMode (-k)).continuous.fun_mul f.continuous).aestronglyMeasurable
  filter_upwards with z
  simpa only [norm_mul, norm_torusMode, one_mul] using f.norm_coe_le_norm z

/-- The plane coefficient of a lifted torus function is its torus coefficient. -/
private theorem coefficient_lift_eq_torus (f : C(Torus, ℂ)) (k : Frequency) :
    coefficient (torusLift f) k = torusCoefficient f k := by
  change unitCoeff (fun y ↦ unitCoeff
    (fun x ↦ f ((x : UnitAddCircle), (y : UnitAddCircle))) k.1) k.2 = _
  have hinner : (fun y : ℝ ↦ unitCoeff
      (fun x ↦ f ((x : UnitAddCircle), (y : UnitAddCircle))) k.1) =
      (fun y : ℝ ↦
        AddCircle.fourierCoeff (fun x : UnitAddCircle ↦ f (x, (y : UnitAddCircle))) k.1) := by
    funext y
    exact unitCoeff_torusLift (fun x : UnitAddCircle ↦ f (x, (y : UnitAddCircle))) k.1
  rw [hinner, unitCoeff_torusLift
    (fun y : UnitAddCircle ↦ AddCircle.fourierCoeff (fun x : UnitAddCircle ↦ f (x, y)) k.1) k.2]
  unfold AddCircle.fourierCoeff torusCoefficient
  rw [show torusMeasure = (AddCircle.haarAddCircle : Measure UnitAddCircle).prod
    AddCircle.haarAddCircle from rfl,
    integral_prod_symm _ (torusCoefficient_integrable f k)]
  simp only [smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [torusMode, ContinuousMap.coe_mk, Prod.fst_neg, Prod.snd_neg]
  ring

/-- The same continuous function on Mathlib's native finite-product torus. -/
noncomputable def nativeFunction (f : C(Torus, ℂ)) : C(UnitAddTorus (Fin 2), ℂ) where
  toFun z := f (z 0, z 1)
  continuous_toFun := f.continuous.comp ((continuous_apply 0).prodMk (continuous_apply 1))

/-- The characters of `UnitAddTorus (Fin 2)` agree with `torusMode`. -/
private theorem native_mode_eq (k : Fin 2 → ℤ) (z : UnitAddTorus (Fin 2)) :
    UnitAddTorus.mFourier k z = torusMode (k 0, k 1) (z 0, z 1) := by
  simp [UnitAddTorus.mFourier, torusMode, Fin.prod_univ_two]

/-- The coefficients on `UnitAddTorus (Fin 2)` agree with `torusCoefficient`. -/
private theorem native_coefficient_eq (f : C(Torus, ℂ)) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (nativeFunction f) k = torusCoefficient f (k 0, k 1) := by
  have h := (measurePreserving_finTwoArrow
    (AddCircle.haarAddCircle : Measure UnitAddCircle)).integral_comp'
      (fun z : Torus ↦ torusMode (-(k 0, k 1)) z * f z)
  simp only [UnitAddTorus.mFourierCoeff, UnitAddTorus.mFourier, torusMode, torusCoefficient,
    torusMeasure, nativeFunction, Fin.prod_univ_two, smul_eq_mul,
    MeasureTheory.volume_pi,
    MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo_apply] at h ⊢
  exact h

/-- Fourier reconstruction: summability is derived from smoothness. -/
private theorem torusSeries_coefficient (f : C(Torus, ℂ))
    (hf : ContDiff ℝ ∞ (torusLift f)) (z : Torus) :
    torusSeries (coefficient (torusLift f)) z = f z := by
  have ha := rapid_coefficient hf (torusLift_periodic f)
  have hc (k : Fin 2 → ℤ) : UnitAddTorus.mFourierCoeff (nativeFunction f) k =
      coefficient (torusLift f) (k 0, k 1) := by
    rw [native_coefficient_eq, coefficient_lift_eq_torus]
  have hsum : Summable (UnitAddTorus.mFourierCoeff (nativeFunction f)) := by
    rw [funext hc]
    exact (Summable.of_norm ha.summable_norm).comp_injective (finTwoArrowEquiv ℤ).injective
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum ![z.1, z.2]
  simp_rw [hc] at h
  have hnative : HasSum (fun k : Fin 2 → ℤ ↦
      coefficient (torusLift f) (k 0, k 1) * torusMode (k 0, k 1) z) (f z) := by
    simpa [hc, native_mode_eq, nativeFunction, smul_eq_mul] using h
  have hpairs : HasSum (fun k : Frequency ↦
      coefficient (torusLift f) k * torusMode k z) (f z) :=
    (finTwoArrowEquiv ℤ).hasSum_iff.mp hnative
  exact hpairs.tsum_eq

/-- The zero coefficient of a lifted torus function is its mean. -/
theorem coefficient_zero_eq_mean (f : C(Torus, ℂ)) :
    coefficient (torusLift f) 0 = ∫ z, f z ∂torusMeasure := by
  rw [coefficient_lift_eq_torus]
  simp [torusCoefficient, torusMode]

/-! ## Descent of an arbitrary periodic function on the plane -/

/-- A unit-periodic function is `1`-periodic in the first coordinate. -/
theorem unitPeriodic_first {f : Plane → ℂ} (hp : UnitPeriodic f) (y : ℝ) :
    Periodic (fun x ↦ f (x, y)) 1 := by
  intro x
  simpa using hp (x, y) (1, 0)

/-- A unit-periodic function is `1`-periodic in the second coordinate. -/
private theorem unitPeriodic_second {f : Plane → ℂ} (hp : UnitPeriodic f) (x : ℝ) :
    Periodic (fun y ↦ f (x, y)) 1 := by
  intro y
  simpa using hp (x, y) (0, 1)

/-- The function descended to the circle in the first coordinate. -/
@[expose] noncomputable def firstLift (f : Plane → ℂ) (hp : UnitPeriodic f)
    (z : UnitAddCircle) (y : ℝ) : ℂ :=
  (unitPeriodic_first hp y).lift z

/-- The first descent is `1`-periodic in the second coordinate. -/
private theorem firstLift_periodic (f : Plane → ℂ) (hp : UnitPeriodic f) (z : UnitAddCircle) :
    Periodic (firstLift f hp z) 1 := by
  intro y
  refine Quotient.inductionOn z (fun x ↦ ?_)
  change f (x, y + 1) = f (x, y)
  exact unitPeriodic_second hp x y

/-- A unit-periodic function on the plane descended to the torus. -/
@[expose] noncomputable def descend (f : Plane → ℂ) (hp : UnitPeriodic f) (z : Torus) : ℂ :=
  (show Periodic (firstLift f hp z.1) 1 from by
    exact firstLift_periodic f hp z.1).lift z.2

/-- The descent of a continuous unit-periodic function is continuous. -/
theorem descend_continuous {f : Plane → ℂ} (hf : Continuous f) (hp : UnitPeriodic f) :
    Continuous (descend f hp) := by
  have hq : IsOpenQuotientMap (fun x : ℝ ↦ (x : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  apply (hq.prodMap hq).isQuotientMap.continuous_iff.mpr
  exact hf

/-- The descent as a continuous function on the torus. -/
@[expose] noncomputable def descendContinuous (f : Plane → ℂ) (hf : Continuous f)
    (hp : UnitPeriodic f) : C(Torus, ℂ) where
  toFun := descend f hp
  continuous_toFun := descend_continuous hf hp

/-- Pointwise Fourier reconstruction for a smooth unit-periodic function on the plane. -/
theorem series_coefficient {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : UnitPeriodic f) (x : Plane) : series (coefficient f) x = f x := by
  rw [series_eq_torusSeries]
  exact torusSeries_coefficient (descendContinuous f hf.continuous hp) hf _

/-- The zero coefficient is the integral over the unit square. -/
theorem coefficient_zero_eq_integral (f : Plane → ℂ) :
    coefficient f 0 = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f (x, y) := by
  rw [coefficient_eq_doubleIntegral]
  simp [kernel]

/-- The directional inverse solves `∂_d u = f` for smooth unit-periodic `f` with zero mean. -/
theorem inverse_solves_smooth_periodic (d : Direction) {f : Plane → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : UnitPeriodic f)
    (hmean : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f (x, y)) = 0) (x : Plane) :
    fderiv ℝ (directionalInverse d (coefficient f)) x (vector d) = f x := by
  have hz : coefficient f 0 = 0 := by rw [coefficient_zero_eq_integral, hmean]
  rw [directionalInverse_solves d (rapid_coefficient hf hp) hz, series_coefficient hf hp]

end NavierStokes.SmoothFourierData
