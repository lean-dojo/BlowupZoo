/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/
module

public import Burgers.Blowup
public import FloatLib.Floats.ExecFloat.Packed
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Runtime
import CAS.ExactTactic
import FloatLib.Numerics.Automation.Interval

/-!
# Certified shock times for Burgers' equation

Two data for `Burgers.gradient_blowup`, the level-1 theorem of the blowup ladder. For each one we
find the minimum slope of the datum, and the theorem gives the shock time `-1 / min u₀'` and the
blowup of the slope there. The next level is `Heat.Blowup`.

The datum `(1 + x²)⁻¹` has slope `-2 x / (1 + x²)²`, which `cas` finds. Its minimum is
`-3 √3 / 8`, at `x = √3 / 3`, by the identity
`3 √3 (1 + x²)² - 16 x = (√3 x - 1)² (√3 x² + 2 x + 3 √3)`, whose last factor is positive. So the
shock time is `8 √3 / 9`, and FloatLib's `interval` encloses it in `(1.5396, 1.5397)`.

The second datum comes out of a computation: the sine polynomial `∑ b_k sin (k x)`, `k < 17`, whose
coefficients are the binary64 numbers nearest to the sine coefficients `2 k I_k (1)` of
`sin x exp (cos x)`, with `I_k` the modified Bessel functions. Its slope `∑ k b_k cos (k x)` is
a cosine polynomial close to `(cos x - sin² x) exp (cos x)`, whose minimum `-1` is attained where
`cos x = 0`. The minimum of the rounded polynomial has no closed form, and it is bounded from both
sides:
* below, on the whole circle, by `interval` with a sum-of-squares certificate. The kernel checks
  that `∑ k b_k cos (k x) + 1.000000000001` is a sum of squares of trigonometric polynomials up to
  a remainder it bounds, reading the binary64 values exactly;
* above, exactly at `π / 2`: there `cos (k x)` is `1`, `0` or `-1`, and the kernel finds that the
  rational number `∑ k b_k cos (k π / 2)` is below `-1`.
The polynomial is periodic, so it attains its minimum, and the shock time lies in
`(0.999999999999, 1)`. The same coefficient route of `interval` bounds `|u₀|`, and so the
solution, by `1.8313`, from the sum of the `|b_k|`.

The bit patterns and the certificate `SineExpCosLower.txt` are made by

```
python3 -I Burgers/sine_exp_cos.py slopes.txt
python3 <FloatLib>/scripts/coeff_cert.py slopes.txt --lower -1.000000000001 \
    -o Burgers/SineExpCosLower.txt
```

where the second script needs `python-flint` or `mpmath` for a bound this tight. Neither is
trusted: the kernel checks the certificate.

## Main results

* `Burgers.shockTime_inv_one_add_sq`: the shock time `8 √3 / 9` of `(1 + x²)⁻¹`, its enclosure
  and the blowup of the slope.
* `Burgers.shockTime_sineExpCos`: the shock time of the binary64 datum `sineExpCos` lies in
  `(0.999999999999, 1)`; the solution is bounded by `1.8313` and its slope blows up there.
-/

@[expose] public noncomputable section

open Filter Set Topology Finset PDE.Common
open PDE.Hyperbolic.ConservationLaw.Scalar
open FloatLib.Floats.ExecFloat.Packed FloatLib.Floats.Formats.BinaryInterchange

namespace Burgers

/-! ### The datum `(1 + x²)⁻¹` -/

/-- The slope of `(1 + x²)⁻¹` is `-2 x / (1 + x²)²`. -/
theorem hasDerivAt_inv_one_add_sq (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (-2 * x / (1 + x ^ 2) ^ 2) x := by
  have h : 1 + x ^ 2 ≠ 0 := by positivity
  refine (((hasDerivAt_pow 2 x).const_add 1).inv h).congr_deriv ?_
  cas using [h]

/-- The slope of `(1 + x²)⁻¹` is at least `-3 √3 / 8`. -/
theorem neg_three_mul_sqrt_three_div_eight_le (x : ℝ) :
    -3 * √3 / 8 ≤ -2 * x / (1 + x ^ 2) ^ 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √3 := by positivity
  have key : 3 * √3 * (1 + x ^ 2) ^ 2 - 16 * x =
      (√3 * x - 1) ^ 2 * (√3 * x ^ 2 + 2 * x + 3 * √3) := by
    linear_combination (-(√3 * x ^ 4 + 3 * √3 * x ^ 2 - 6 * x)) * h3
  have hq : 0 < √3 * x ^ 2 + 2 * x + 3 * √3 := by
    have : √3 * (√3 * x ^ 2 + 2 * x + 3 * √3) = (√3 * x + 1) ^ 2 + 8 := by
      linear_combination 3 * h3
    nlinarith [sq_nonneg (√3 * x + 1)]
  have := mul_nonneg (sq_nonneg (√3 * x - 1)) hq.le
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- At `x = √3 / 3` the slope of `(1 + x²)⁻¹` is `-3 √3 / 8`. -/
theorem slope_inv_one_add_sq_sqrt_three_div_three :
    -2 * (√3 / 3) / (1 + (√3 / 3) ^ 2) ^ 2 = -3 * √3 / 8 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_pow, h3]
  norm_num
  ring

/-- **The shock time of `(1 + x²)⁻¹`.** The Burgers solution from `(1 + x²)⁻¹` has shock time
`8 √3 / 9`, which lies in `(1.5396, 1.5397)`, and its slope on the line from `√3 / 3` blows up
there. -/
theorem shockTime_inv_one_add_sq :
    conservationShockTime id (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) = ((8 * √3 / 9 : ℝ) : WithTop ℝ) ∧
      (1.5396 < 8 * √3 / 9 ∧ 8 * √3 / 9 < 1.5397) ∧
      Tendsto (fun t ↦ ‖(∂[(1 : Fin 2)]
          (conservationClassicalSolution id fun x : ℝ ↦ (1 + x ^ 2)⁻¹))
        !₂[t, √3 / 3 + t * (1 + (√3 / 3) ^ 2)⁻¹]‖) (𝓝[<] (8 * √3 / 9)) atTop := by
  have hd : ∀ x, deriv (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) x = -2 * x / (1 + x ^ 2) ^ 2 :=
    fun x ↦ (hasDerivAt_inv_one_add_sq x).deriv
  have hsmooth : ContDiff ℝ 1 fun x : ℝ ↦ (1 + x ^ 2)⁻¹ :=
    (contDiff_const.add (contDiff_id.pow 2)).inv fun x ↦ by positivity
  have hM : ∀ x : ℝ, |(1 + x ^ 2)⁻¹| ≤ 1 := fun x ↦ by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg x))
  have hmin : ∀ x, deriv (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (√3 / 3) ≤
      deriv (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) x := fun x ↦ by
    rw [hd, hd, slope_inv_one_add_sq_sqrt_three_div_three]
    exact neg_three_mul_sqrt_three_div_eight_le x
  have hneg : deriv (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (√3 / 3) < 0 := by
    rw [hd, slope_inv_one_add_sq_sqrt_three_div_three]
    have : 0 < √3 := by positivity
    linarith
  have hT : -1 / deriv (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (√3 / 3) = 8 * √3 / 9 := by
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs : √3 ≠ 0 := by positivity
    rw [hd, slope_inv_one_add_sq_sqrt_three_div_three]
    field_simp
    linear_combination -3 * h3
  obtain ⟨hshock, -, -, -, -, -, htend, -⟩ := gradient_blowup hsmooth hM hmin hneg
  rw [hT] at hshock htend
  exact ⟨hshock, by constructor <;> interval, htend⟩

/-! ### A binary64 datum -/

/-- The binary64 numbers nearest to `2 k I_k (1)`, `k < 17`, the sine coefficients of
`sin x exp (cos x)`, as bit patterns made by `Burgers/sine_exp_cos.py`. -/
def sineExpCosCoefficients : List (Model FloatFormat.binary64) :=
  [0x0000000000000000, 0x3FF215C88B95E67E, 0x3FE1602DFD142D76, 0x3FC1067D5C2958BF,
    0x3F966C283AB52DD5, 0x3F663CFEB89BFCBF, 0x3F31AF90C9726843, 0x3EF77A042915B154,
    0x3EBABCE382D9B0F2, 0x3E7AA9F879461266, 0x3E37A5CBF8862EAF, 0x3DF2E1E59D2485B3,
    0x3DAB6BE36E12230D, 0x3D62418378DA54A5, 0x3D16712F2E298972, 0x3CC99F194A120381,
    0x3C7B4DF3E38ADF41].map Model.ofNatBits

/-- The exact rational values `b_k` of `sineExpCosCoefficients`. -/
def sineExpCosValues : List ℚ :=
  (values sineExpCosCoefficients).map (·.getD 0)

/-- The binary64 datum `∑ b_k sin (k x)`, close to `sin x exp (cos x)`. -/
def sineExpCos (x : ℝ) : ℝ :=
  ∑ k ∈ range 17, (sineExpCosValues.getD k 0 : ℝ) * Real.sin (k * x)

/-- The slope coefficients `k b_k`. -/
def sineExpCosSlopes : List ℚ :=
  (List.range 17).map fun k : ℕ ↦ k * sineExpCosValues.getD k 0

/-- The slope `∑ k b_k cos (k x)` of `sineExpCos`. -/
def sineExpCosSlope (x : ℝ) : ℝ :=
  ∑ k ∈ range 17, (sineExpCosSlopes.getD k 0 : ℝ) * Real.cos (k * x)

/-- Differentiating the sine polynomial multiplies `b_k` by `k`, by FloatLib's
`Coeff.hasDerivAt_sin_sum`. -/
theorem hasDerivAt_sineExpCos (x : ℝ) : HasDerivAt sineExpCos (sineExpCosSlope x) x := by
  refine (FloatLib.Numerics.Coeff.hasDerivAt_sin_sum (fun k ↦ (sineExpCosValues.getD k 0 : ℝ)) 17
    x).congr_deriv (sum_congr rfl fun k hk ↦ ?_)
  have hsl : sineExpCosSlopes.getD k 0 = k * sineExpCosValues.getD k 0 := by
    simp only [sineExpCosSlopes, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (mem_range.mp hk), Option.map_some, Option.getD_some]
  rw [hsl]
  push_cast
  ring

/-- The datum is smooth, in particular `C¹`. -/
theorem contDiff_sineExpCos : ContDiff ℝ 1 sineExpCos := by
  unfold sineExpCos
  fun_prop

/-- The slope is periodic, so it attains its minimum. -/
theorem exists_forall_sineExpCosSlope_le : ∃ ξ₀, ∀ x, sineExpCosSlope ξ₀ ≤ sineExpCosSlope x := by
  have hc : Continuous sineExpCosSlope := by
    unfold sineExpCosSlope
    fun_prop
  have hp : Function.Periodic sineExpCosSlope (2 * Real.pi) := fun x ↦ by
    unfold sineExpCosSlope
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_add, Real.cos_periodic.nat_mul k (k * x)]
  obtain ⟨ξ₀, -, hξ₀⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr Real.two_pi_pos.le) hc.continuousOn
  refine ⟨ξ₀, fun x ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos x
  rw [hxy]
  exact hξ₀ (Ico_subset_Icc_self hy)

/-- `sineExpCos` is bounded by `1.8313`, by the sum of the `|b_k|`. -/
theorem abs_sineExpCos_le (x : ℝ) : |sineExpCos x| ≤ 1.8313 := by
  revert x
  unfold sineExpCos
  interval

/-- The slope is at least `-1.000000000001` everywhere, from the certificate
`SineExpCosLower.txt`. -/
theorem sineExpCosSlope_ge (x : ℝ) : -1.000000000001 ≤ sineExpCosSlope x := by
  revert x
  unfold sineExpCosSlope
  interval (lower := "SineExpCosLower.txt")

/-- `cos (n π / 2)` is `1`, `0`, `-1` or `0` as `n` is `0`, `1`, `2` or `3` modulo `4`. -/
theorem cos_nat_mul_pi_div_two (n : ℕ) :
    Real.cos (n * (Real.pi / 2)) =
      ((if n % 4 = 0 then 1 else if n % 4 = 2 then -1 else 0 : ℚ) : ℝ) := by
  have hn : (n : ℝ) * (Real.pi / 2) =
      (n % 4 : ℕ) * (Real.pi / 2) + (n / 4 : ℕ) * (2 * Real.pi) := by
    conv_lhs => rw [← Nat.mod_add_div n 4]
    push_cast
    ring
  rw [hn, Real.cos_periodic.nat_mul (n / 4)]
  have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize n % 4 = r at hr ⊢
  interval_cases r
  · simp
  · simp
  · norm_num [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
  · norm_num [show (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi]

/-- At `π / 2` the slope is the rational number `∑ k b_k cos (k π / 2)`, which is below `-1`. -/
theorem sineExpCosSlope_pi_div_two_lt : sineExpCosSlope (Real.pi / 2) < -1 := by
  have h : sineExpCosSlope (Real.pi / 2) = ((∑ k ∈ range 17, sineExpCosSlopes.getD k 0 *
      (if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0 : ℚ) : ℚ) : ℝ) := by
    rw [Rat.cast_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [cos_nat_mul_pi_div_two, Rat.cast_mul]
  have hq : (∑ k ∈ range 17, sineExpCosSlopes.getD k 0 *
      (if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0 : ℚ) : ℚ) < -1 := by
    decide +kernel
  rw [h]
  exact_mod_cast hq

/-- **The shock time of the binary64 datum.** The Burgers solution from `sineExpCos` has a shock
time `T` in `(0.999999999999, 1)`. It is bounded by `1.8313`, and its slope blows up at `T` on the
line from a minimum point `ξ₀` of the slope of the datum. -/
theorem shockTime_sineExpCos :
    ∃ ξ₀ T : ℝ, 0.999999999999 < T ∧ T < 1 ∧
      conservationShockTime id sineExpCos = (T : WithTop ℝ) ∧
      (∀ p, |conservationClassicalSolution id sineExpCos p| ≤ 1.8313) ∧
      Tendsto (fun t ↦ ‖(∂[(1 : Fin 2)] (conservationClassicalSolution id sineExpCos))
        !₂[t, ξ₀ + t * sineExpCos ξ₀]‖) (𝓝[<] T) atTop := by
  have hd : ∀ x, deriv sineExpCos x = sineExpCosSlope x := fun x ↦ (hasDerivAt_sineExpCos x).deriv
  obtain ⟨ξ₀, hξ₀⟩ := exists_forall_sineExpCosSlope_le
  have hhi : sineExpCosSlope ξ₀ < -1 := (hξ₀ _).trans_lt sineExpCosSlope_pi_div_two_lt
  have hlo := sineExpCosSlope_ge ξ₀
  obtain ⟨hshock, -, -, -, hM, -, htend, -⟩ := gradient_blowup contDiff_sineExpCos
    abs_sineExpCos_le (ξ₀ := ξ₀) (fun x ↦ by rw [hd, hd]; exact hξ₀ x) (by rw [hd]; linarith)
  rw [hd] at hshock htend
  refine ⟨ξ₀, _, ?_, ?_, hshock, hM, htend⟩
  · rw [lt_div_iff_of_neg (by linarith)]
    linarith
  · rw [div_lt_iff_of_neg (by linarith)]
    linarith

end Burgers
