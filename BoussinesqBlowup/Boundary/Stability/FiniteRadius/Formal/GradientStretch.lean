module

public import BoussinesqBlowup.Boundary.Analysis.WeightPowerBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The common upper radius in the stretching weight quotient

## Motivation
Can the radius in the denominator be raised along with the radius in the numerator?

## The idea
After removing the horizontal singularity the weighted stretching ratio splits into two
radial quotients. For the first, taking a sixth root turns the derivative into a polynomial.
Two exact changes of variable give positive coefficients on both sides of one cut. In the
second quotient every numerator power already exceeds every denominator power.

## Main results
* `gradientStretch_le_corner` (family): the same upper corner bounds both physical gradients.

## Relations
Uses `decayWeight`, `holderWeight_zero_eq` and `decayCoeff` for the weighted gradient factor
in the finite-rank nonlinear price and the frozen local forcing comparison.

## What stays open
The binary upper numerator, arithmetic endpoints and total forcing reserve are not certified here.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

private def stretchCross (index : Fin 3) (z scale : ℝ) : ℝ :=
  let coeff := fun j ↦ (decayCoeff index j : ℝ)
  6 * coeff 1 * scale^19 - 9/2 * coeff 0 * z^3 * scale^16 -
    11/5 * coeff 0 * z^5 * scale^14 + 14 * coeff 2 * z^8 * scale^11 -
    3/2 * coeff 1 * z^9 * scale^10 - coeff 1 * z^11 * scale^8 +
    5/2 * coeff 2 * z^17 * scale^2 + 3/5 * coeff 2 * z^19

private theorem stretchCross_pos (index : Fin 3) (hi : index = 1 ∨ index = 2)
    {z : ℝ} (hz : 0 < z) : 0 < stretchCross index z 1 := by
  let cut : ℝ := 21/25
  have hc : 0 < cut := by norm_num [cut]
  have upper (v : ℝ) (hv : 0 ≤ v) : 0 < stretchCross index (cut + v) 1 := by
    rcases hi with rfl | rfl <;> norm_num [stretchCross, cut, decayCoeff] <;> ring_nf <;> positivity
  have lower (v : ℝ) (hv : 0 ≤ v) : 0 < stretchCross index cut (1 + v) := by
    rcases hi with rfl | rfl <;> norm_num [stretchCross, cut, decayCoeff] <;> ring_nf <;> positivity
  rcases le_total cut z with above | below
  · simpa using upper (z - cut) (sub_nonneg.mpr above)
  · have h := lower (cut/z - 1) (sub_nonneg.mpr ((one_le_div hz).2 below))
    rw [add_sub_cancel] at h
    have ident : stretchCross index cut (cut / z) * z^19 = cut^19 * stretchCross index z 1 := by
      unfold stretchCross
      field_simp [hz.ne']
    exact (mul_pos_iff_of_pos_left (pow_pos hc 19)).mp (ident ▸ mul_pos h (pow_pos hz 19))

private theorem stretchCore_mono (index : Fin 3) (hi : index = 1 ∨ index = 2) :
    StrictMonoOn (fun z : ℝ ↦ ((decayCoeff index 0 : ℝ) + (decayCoeff index 1 : ℝ) * z^6 +
      (decayCoeff index 2 : ℝ) * z^14) / (1 + (1/2 : ℝ) * z^9 + (1/5 : ℝ) * z^11))
        (Set.Ioi 0) := by
  let coeff := fun j ↦ (decayCoeff index j : ℝ)
  let num := fun z : ℝ ↦ coeff 0 + coeff 1 * z^6 + coeff 2 * z^14
  let den := fun z : ℝ ↦ 1 + (1/2 : ℝ) * z^9 + (1/5 : ℝ) * z^11
  have den_pos (z : ℝ) (hz : 0 < z) : 0 < den z := by dsimp [den]; positivity
  change StrictMonoOn (fun z ↦ num z / den z) _
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · have hn : Continuous num := by unfold num; fun_prop
    have hd : Continuous den := by unfold den; fun_prop
    exact hn.continuousOn.div hd.continuousOn (fun z hz ↦ (den_pos z hz).ne')
  intro z hz
  rw [isOpen_Ioi.interior_eq] at hz
  have dn := ((hasDerivAt_const z (coeff 0)).add ((hasDerivAt_pow 6 z).const_mul (coeff 1))).add
    ((hasDerivAt_pow 14 z).const_mul (coeff 2))
  have dd := ((hasDerivAt_const z (1:ℝ)).add ((hasDerivAt_pow 9 z).const_mul (1/2))).add
    ((hasDerivAt_pow 11 z).const_mul (1/5))
  have hd := (dn.div dd (den_pos z hz).ne').deriv
  change 0 < deriv (fun z ↦ num z / den z) z
  rw [show deriv (fun z ↦ num z / den z) z = _ from hd]
  apply div_pos _ (sq_pos_of_pos (den_pos z hz))
  convert mul_pos (pow_pos hz 5) (stretchCross_pos index hi hz) using 1
  dsimp only [coeff, stretchCross]; norm_num; ring

private def stretchDen (r : ℝ) : ℝ := 1 + (1/2 : ℝ)*r^(3/2 : ℝ) + (1/5 : ℝ)*r^(11/6 : ℝ)

private theorem stretchTail_mono {expo : ℝ} (he : 11 / 6 ≤ expo) :
    MonotoneOn (fun r : ℝ ↦ r^expo / stretchDen r) (Set.Ioi 0) := by
  intro r hr t ht hrt
  have swap (k : ℝ) (hk : k ≤ expo) : r^expo*t^k ≤ t^expo*r^k := by
    have h := Real.rpow_le_rpow (le_of_lt hr) hrt (sub_nonneg.mpr hk)
    have hh := mul_le_mul_of_nonneg_right h (mul_nonneg (Real.rpow_nonneg (le_of_lt hr) k)
      (Real.rpow_nonneg (le_of_lt ht) k))
    have a := Real.rpow_add hr (expo-k) k
    have b := Real.rpow_add ht (expo-k) k
    rw [sub_add_cancel] at a b
    rw [a, b]; linarith only [hh]
  have h0 := swap 0 (by linarith)
  simp only [Real.rpow_zero, mul_one] at h0
  have hp {u : ℝ} (hu : 0 < u) : 0 < stretchDen u := by unfold stretchDen; positivity
  apply (div_le_div_iff₀ (hp hr) (hp ht)).2
  unfold stretchDen
  linarith only [h0, swap (3/2) (by linarith), swap (11/6) he]

private def core (index : Fin 3) (r : ℝ) : ℝ :=
  (decayCoeff index 0 : ℝ) + (decayCoeff index 1 : ℝ) * r +
    (decayCoeff index 2 : ℝ) * r ^ (7/3 : ℝ)

private def tail (index : Fin 3) (r : ℝ) : ℝ :=
  (decayCoeff index 3 : ℝ) * r ^ (9/4 : ℝ) + (decayCoeff index 4 : ℝ) * r ^ (37/14 : ℝ)

private theorem core_div_mono (index : Fin 3) (hi : index = 1 ∨ index = 2) :
    MonotoneOn (fun r ↦ core index r / stretchDen r) (Set.Ioi 0) := by
  intro r hr t ht hrt
  have convertPower (u : ℝ) (hu : 0 < u) (n : ℕ) :
      (u ^ (1/6 : ℝ)) ^ n = u ^ ((1/6 : ℝ) * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
  have h := (stretchCore_mono index hi).monotoneOn
    (Real.rpow_pos_of_pos hr (1/6 : ℝ)) (Real.rpow_pos_of_pos ht (1/6 : ℝ))
    (Real.rpow_le_rpow (le_of_lt hr) hrt (by norm_num))
  let price := fun z : ℝ ↦ ((decayCoeff index 0 : ℝ) + (decayCoeff index 1 : ℝ) * z^6 +
    (decayCoeff index 2 : ℝ) * z^14) / (1 + (1/2 : ℝ) * z^9 + (1/5 : ℝ) * z^11)
  have re (u : ℝ) (hu : 0 < u) : price (u^(1/6 : ℝ)) = core index u / stretchDen u := by
    simp only [price, convertPower u hu]
    norm_num [core, stretchDen]
  calc core index r / stretchDen r = price (r^(1/6 : ℝ)) := (re r hr).symm
       _ ≤ price (t^(1/6 : ℝ)) := h
       _ = _ := re t ht

private theorem combined_corner (index : Fin 3) (hi : index = 1 ∨ index = 2)
    {r upper x xmax angle : ℝ} (hr : 0 < r) (hrc : r ≤ upper) (hxc : x ≤ xmax)
    (hangle : x / r ≤ angle) :
    Real.sqrt (x/r) * ((core index r + Real.sqrt x * tail index r) / stretchDen r) ≤
    Real.sqrt angle * ((core index upper + Real.sqrt xmax * tail index upper) /
      stretchDen upper) := by
  have hu := lt_of_lt_of_le hr hrc
  have coeff_nonneg (j : Fin 5) : 0 ≤ (decayCoeff index j : ℝ) := by
    rcases hi with rfl | rfl <;> fin_cases j <;> norm_num [decayCoeff]
  have den_pos {t : ℝ} (ht : 0 < t) : 0 < stretchDen t := by unfold stretchDen; positivity
  have p := fun (e : ℝ) ↦ Real.rpow_nonneg (le_of_lt hr) e
  have ht0 : 0 ≤ tail index r / stretchDen r := div_nonneg (add_nonneg
    (mul_nonneg (coeff_nonneg 3) (p _)) (mul_nonneg (coeff_nonneg 4) (p _))) (den_pos hr).le
  have hcore0 : 0 ≤ core index r := add_nonneg (add_nonneg (coeff_nonneg 0)
    (mul_nonneg (coeff_nonneg 1) hr.le)) (mul_nonneg (coeff_nonneg 2) (p _))
  have htail : tail index r / stretchDen r ≤ tail index upper / stretchDen upper := by
    have mono (e : ℝ) (he : 11/6 ≤ e) := stretchTail_mono he hr hu hrc
    simp only [tail, add_div, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (mono _ (by norm_num)) (coeff_nonneg 3))
      (mul_le_mul_of_nonneg_left (mono _ (by norm_num)) (coeff_nonneg 4))
  simp only [add_div, mul_div_assoc]
  exact mul_le_mul (Real.sqrt_le_sqrt hangle)
    (add_le_add (core_div_mono index hi hr hu hrc)
      (mul_le_mul (Real.sqrt_le_sqrt hxc) htail ht0 (Real.sqrt_nonneg _)))
    (add_nonneg (div_nonneg hcore0 (den_pos hr).le) (mul_nonneg (Real.sqrt_nonneg _) ht0))
    (Real.sqrt_nonneg _)

private theorem physical_eq (index : Fin 3) (hi : index = 1 ∨ index = 2)
    {pt : ℝ^2} (hx : 0 < |pt 0|) (hr : 0 < ‖pt‖) :
    |pt 0| * decayWeight index pt / holderWeight 0 pt = Real.sqrt (|pt 0| / ‖pt‖) *
      ((core index ‖pt‖ + Real.sqrt |pt 0| * tail index ‖pt‖) / stretchDen ‖pt‖) := by
  let r := ‖pt‖
  let x := |pt 0|
  have rad (a b : ℝ) : r^a * r^b = r^(a+b) := (Real.rpow_add hr a b).symm
  have hr2 : r ^ (2 : ℝ) = r^2 := Real.rpow_natCast r 2
  have reg : r^2 * holderWeight 0 pt = stretchDen r := by
    have aa := rad 2 (-2); have bb := rad 2 (-(1/2)); have cc := rad 2 (-(1/6))
    norm_num [r] at aa bb cc
    rw [holderWeight_zero_eq]
    unfold stretchDen r
    norm_num
    linarith only [aa, bb, cc]
  have half : Real.sqrt x * x ^ (-(1/2) : ℝ) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num
  have numer : r^(5/2 : ℝ) * Real.sqrt x * decayWeight index pt =
      core index r + Real.sqrt x * tail index r := by
    have aa := rad (5/2) (-(5/2)); have bb := rad (5/2) (-(3/2)); have cc := rad (5/2) (-(1/6))
    have dd := rad (5/2) (-(1/4)); have ee := rad (5/2) (1/7)
    norm_num at aa bb cc dd ee
    have inner (e : ℝ) : r^(5/2 : ℝ) * Real.sqrt x * (x^(-(1/2) : ℝ) * r^e) =
        r^(5/2 : ℝ) * r^e := by linear_combination (r^(5/2 : ℝ) * r^e) * half
    have terms := fun (e : ℝ) ↦ inner e
    have ta := (terms (-(5/2))).trans aa; have tb := (terms (-(3/2))).trans bb
    have tc := (terms (-(1/6))).trans cc
    have td := congrArg (Real.sqrt x * ·) dd; have te := congrArg (Real.sqrt x * ·) ee
    dsimp only [x, r] at ta tb tc td te ⊢
    rcases hi with rfl | rfl <;>
      norm_num [decayWeight, core, tail, decayCoeff, decayExponent, Fin.sum_univ_two,
        Fin.sum_univ_three] <;> linarith only [ta, tb, tc, td, te]
  have scalar : Real.sqrt (x/r) * (r ^ (5/2 : ℝ) * Real.sqrt x) = x * r^2 := by
    have split := rad 2 (1/2)
    norm_num only [show (2:ℝ)+1/2=5/2 by norm_num] at split
    rw [hr2, ← Real.sqrt_eq_rpow] at split
    rw [Real.sqrt_div hx.le, ← split]
    have hn : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
    calc Real.sqrt x / Real.sqrt r * (r^2 * Real.sqrt r * Real.sqrt x) =
            r^2 * (Real.sqrt x)^2 := by field_simp [hn]
         _ = x * r^2 := by rw [Real.sq_sqrt hx.le]; ring
  change x * decayWeight index pt / holderWeight 0 pt =
    Real.sqrt (x/r) * ((core index r + Real.sqrt x * tail index r) / stretchDen r)
  rw [← numer, ← reg, ← mul_div_assoc, ← mul_assoc, scalar]
  have denom : holderWeight 0 pt ≠ 0 := by
    intro h
    rw [h, mul_zero] at reg
    have hp : 0 < stretchDen r := by unfold stretchDen; positivity
    linarith
  have hn : r ≠ 0 := hr.ne'
  field_simp [denom, hn]

/-- At the common upper radius, evaluate both regularized gradient terms and the regularized
Hölder denominator together; the angle and horizontal coordinate have separate upper bounds. -/
def gradientStretchCorner (index : Fin 3) (upper xmax angle : ℝ) : ℝ :=
  let coeff := fun j ↦ (decayCoeff index j : ℝ)
  Real.sqrt angle * ((coeff 0 + coeff 1 * upper + coeff 2 * upper ^ (7/3 : ℝ) +
    Real.sqrt xmax * (coeff 3 * upper ^ (9/4 : ℝ) + coeff 4 * upper ^ (37/14 : ℝ))) /
      (1 + (1/2 : ℝ) * upper ^ (3/2 : ℝ) + (1/5 : ℝ) * upper ^ (11/6 : ℝ)))

/-- A single upper radius, including in the denominator, bounds either printed stretching
ratio. It is the two full radial quotients that increase, not the reciprocal weight. -/
theorem gradientStretch_le_corner (index : Fin 3) (hi : index = 1 ∨ index = 2)
    {pt : ℝ^2} {upper xmax angle : ℝ} (hx : 0 < |pt 0|) (hr : 0 < ‖pt‖)
    (hrc : ‖pt‖ ≤ upper) (hxc : |pt 0| ≤ xmax) (hangle : |pt 0| / ‖pt‖ ≤ angle) :
    |pt 0| * decayWeight index pt / holderWeight 0 pt ≤
      gradientStretchCorner index upper xmax angle :=
  (physical_eq index hi hx hr).le.trans (combined_corner index hi hr hrc hxc hangle)

end Boussinesq.BoundaryBlowup
