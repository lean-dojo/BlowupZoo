module

public import BoussinesqBlowup.Boundary.Stability.CoupledTransport.Formal.EtaMass
public import BoussinesqBlowup.Boundary.Stability.FiniteRadius.Formal.GradientStretch
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Binary corner prices for the two stretching terms

## Motivation
Can the correction from the binary to the printed gradient weight consume the entire signed margin?

## The idea
On the unit disk, convexity in the exponent bounds the numerator loss uniformly. The positive
leading coefficient absorbs that additive loss, and the regular denominator is at least one.
Together the two corrections cost less than one relative binary64 unit in the full quotient.

## Main results
* `corner_le_binary_upper` (family): an absolute allowance given separate enclosures.
* `printed_le_relative_corner` (family): one relative allowance for the whole quotient.
* `nestedPrice_le_relative` (family): this same allowance suffices after taking both minima.

## Relations
Uses `EtaMass.etaCoefficientWord` and `gradientStretchCorner`. Apply the last comparison to
`abs_duhamelSum_stretch_le`, then `Model.sum_lt_of_separated_endpoints` to a nonnegative row.

## What stays open
Identifying all input enclosures and both endpoints of the actual signed test; radii above one.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup.StretchBinary

open FloatLib.Floats.Formats.BinaryInterchange

local notation "rounded" => (fun val : ℚ ↦ Model.ofRat FloatFormat.binary64 val)

/-- The second gradient multiplies each first-gradient word by its separately rounded factor. -/
def coefficientWord (index : Fin 3) (term : Fin 5) : Model FloatFormat.binary64 :=
  if index = 1 then EtaMass.etaCoefficientWord term else
    (EtaMass.etaCoefficientWord term).mul (rounded (decayCoeff 2 term / decayCoeff 1 term))

def coefficient (index : Fin 3) (term : Fin 5) : ℚ :=
  ((coefficientWord index term).toRat?).getD 0

private def chordFraction : ℚ := (3 + EtaMass.middle - 7 / 3) / (3 + EtaMass.middle)

private def debit (index : Fin 3) : ℚ :=
  let diff := fun term ↦ decayCoeff index term - coefficient index term
  diff 0 + max (diff 1) 0 + max (diff 2) 0 + max (diff 3) 0 + max (diff 4) 0 +
    decayCoeff index 2 * chordFraction

private theorem data_bound (index : Fin 3) (hi : index = 1 ∨ index = 2) :
    (∀ term, (coefficientWord index term).toRat?.isSome = true) ∧
    0 ≤ decayCoeff index 2 ∧ 0 ≤ coefficient index 4 ∧
      debit index < gradientCornerAllowance index := by
  rcases hi with rfl | rfl <;> decide +kernel

def mass (coeff : Fin 5 → ℚ) (radius angular mid final : ℝ) : ℝ :=
  (coeff 0 : ℝ) + coeff 1 * radius + coeff 2 * radius ^ mid +
    angular * (coeff 3 * radius ^ (11 / 4 : ℝ) + coeff 4 * radius ^ final)

/-- The absolute loss from rounding the coefficients and shifting the two exponents. -/
theorem printed_mass_lt_budget (index : Fin 3) (hi : index = 1 ∨ index = 2)
    {radius angular : ℝ} (hr : 0 < radius) (hu : radius ≤ 1)
    (ha : 0 ≤ angular) (ha1 : angular ≤ 1) :
    mass (decayCoeff index) radius angular (7 / 3) (22 / 7) <
      mass (coefficient index) radius angular (3 + (EtaMass.middle : ℝ))
        (3 + (EtaMass.last : ℝ)) + (gradientCornerAllowance index : ℝ) := by
  let mid : ℚ := 3 + EtaMass.middle
  have raw : 0 ≤ chordFraction ∧ chordFraction ≤ 1 ∧ 0 ≤ mid ∧
      7 / 3 = (1 - chordFraction) * mid ∧ 3 + EtaMass.last ≤ 22 / 7 := by decide +kernel
  obtain ⟨h0, h1, hm, hid, hlast⟩ := raw
  have hc0 : 0 ≤ (chordFraction : ℝ) := by exact_mod_cast h0
  have hc1 : (chordFraction : ℝ) ≤ 1 := by exact_mod_cast h1
  have hm0 : 0 ≤ (mid : ℝ) := by exact_mod_cast hm
  have mid_eq : (mid : ℝ) = 3 + (EtaMass.middle : ℝ) := by
    simp only [mid, Rat.cast_add, Rat.cast_ofNat]
  have shift_eq : 7 / 3 = (1 - (chordFraction : ℝ)) * (mid : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_one, Rat.cast_mul] using
      congrArg (Rat.cast : ℚ → ℝ) hid
  have power_le : 3 + (EtaMass.last : ℝ) ≤ 22 / 7 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_add] using (Rat.cast_le (K := ℝ)).2 hlast
  have chord := (convexOn_rpow_left hr).2 (Set.mem_univ (mid : ℝ)) (Set.mem_univ (0 : ℝ))
    (sub_nonneg.mpr hc1) hc0 (sub_add_cancel 1 _)
  change radius ^ ((1 - (chordFraction : ℝ)) * (mid : ℝ) + (chordFraction : ℝ) * 0) ≤
    (1 - (chordFraction : ℝ)) * radius ^ (mid : ℝ) + (chordFraction : ℝ) * radius ^ (0 : ℝ) at chord
  rw [mul_zero, add_zero, ← shift_eq, Real.rpow_zero, mul_one] at chord
  have middle_loss : radius ^ (7 / 3 : ℝ) ≤ radius ^ (mid : ℝ) + (chordFraction : ℝ) := by
    nlinarith only [chord, mul_nonneg hc0 (Real.rpow_nonneg hr.le (mid : ℝ))]
  obtain ⟨_, hp2, hb4, hdebit⟩ := data_bound index hi
  have hp : 0 ≤ (decayCoeff index 2 : ℝ) := by exact_mod_cast hp2
  have hb : 0 ≤ (coefficient index 4 : ℝ) := by exact_mod_cast hb4
  have allow := (Rat.cast_lt (K := ℝ)).2 hdebit
  simp only [debit, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_max, Rat.cast_zero] at allow
  have excess (term : Fin 5) {v : ℝ} (hv : 0 ≤ v) (hmax : v ≤ 1) :
      ((decayCoeff index term : ℝ) - coefficient index term) * v ≤
      max ((decayCoeff index term : ℝ) - coefficient index term) 0 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hv).trans
      (mul_le_of_le_one_right (le_max_right _ _) hmax)
  have ang (expo : ℝ) (he : 0 ≤ expo) : angular * radius ^ expo ≤ 1 :=
    (mul_le_mul_of_nonneg_right ha1 (Real.rpow_nonneg hr.le _)).trans
      (by simpa using Real.rpow_le_one hr.le hu he)
  have last_loss := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hu power_le)
    (mul_nonneg ha hb)
  rw [← mid_eq]; unfold mass
  nlinarith only [allow, excess 1 hr.le hu,
    excess 2 (Real.rpow_nonneg hr.le _) (Real.rpow_le_one hr.le hu hm0),
    excess 3 (mul_nonneg ha (Real.rpow_nonneg hr.le _)) (ang (11 / 4) (by norm_num)),
    excess 4 (mul_nonneg ha (Real.rpow_nonneg hr.le _)) (ang (22 / 7) (by norm_num)),
    mul_le_mul_of_nonneg_left middle_loss hp, last_loss]

def denCoeff := (rounded (holderWeightCoeff 0 2)).toRat?.getD 0

def denRaw := (rounded (holderWeightExponent 0 2)).toRat?.getD 0

/-- Regularized binary Hölder denominator at the selected radius. -/
def denominator (radius : ℝ) : ℝ :=
  1 + radius ^ (3 / 2 : ℝ) / 2 + denCoeff * radius ^ (2 + (denRaw : ℝ))

private theorem lower_denominator {radius : ℝ} (hr : 0 < radius) (hu : radius ≤ 1) :
    denominator radius - ((denCoeff : ℝ) - 1 / 5) ≤
      1 + radius ^ (3 / 2 : ℝ) / 2 + radius ^ (11 / 6 : ℝ) / 5 := by
  have rat : 1 / 5 ≤ denCoeff ∧ 11 / 6 ≤ 2 + denRaw ∧
      (rounded (holderWeightCoeff 0 2)).toRat?.isSome = true ∧
      (rounded (holderWeightExponent 0 2)).toRat?.isSome = true := by decide +kernel
  have coeff_le : 1 / 5 ≤ (denCoeff : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 rat.1
  have exp_le : (11 / 6 : ℝ) ≤ 2 + (denRaw : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_add] using (Rat.cast_le (K := ℝ)).2 rat.2.1
  have hh := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hu exp_le)
    (by linarith : 0 ≤ (denCoeff : ℝ))
  unfold denominator
  nlinarith only [hh, mul_nonneg (sub_nonneg.mpr coeff_le) (sub_nonneg.mpr
    (Real.rpow_le_one hr.le hu (by norm_num : 0 ≤ (11 / 6 : ℝ))))]

/-- At the common corner the numerator and the corrected positive denominator can be enclosed
separately. The denominator requires a lower, not an upper, arithmetic endpoint. -/
theorem corner_le_binary_upper (index : Fin 3) (hi : index = 1 ∨ index = 2)
    {upper xmax angle numerator lower : ℝ} (hu : 0 < upper)
    (hunit : upper ≤ 1) (hxmax : 0 ≤ xmax) (hxr : xmax ≤ upper) (hl : 0 < lower)
    (hden : lower ≤ denominator upper - ((denCoeff : ℝ) - 1 / 5))
    (hnum : mass (coefficient index) upper (Real.sqrt (xmax / upper))
      (3 + (EtaMass.middle : ℝ)) (3 + (EtaMass.last : ℝ)) ≤ numerator) :
    gradientStretchCorner index upper xmax angle ≤
      Real.sqrt angle * ((numerator + (gradientCornerAllowance index : ℝ)) / lower) := by
  have hang : Real.sqrt (xmax / upper) ≤ 1 :=
    (Real.sqrt_le_left (by norm_num)).2 (by simpa using (div_le_one hu).2 hxr)
  have compare := (printed_mass_lt_budget index hi hu hunit (Real.sqrt_nonneg _) hang).le.trans
    (add_le_add hnum (le_refl _))
  have mid (e : ℝ) : Real.sqrt (xmax / upper) * upper ^ (e + 1 / 2) =
      Real.sqrt xmax * upper ^ e := by
    rw [Real.sqrt_div hxmax, Real.rpow_add hu, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.2 hu).ne']
  have cot := mid (9 / 4); have tip := mid (37 / 14)
  norm_num at cot tip
  let den := 1 + upper ^ (3 / 2 : ℝ) / 2 + upper ^ (11 / 6 : ℝ) / 5
  have low : lower ≤ den := hden.trans (lower_denominator hu hunit)
  have positive (term : Fin 5) : 0 ≤ (decayCoeff index term : ℝ) := by
    rcases hi with rfl | rfl <;> fin_cases term <;> norm_num [decayCoeff]
  have masspos : 0 ≤ mass (decayCoeff index) upper (Real.sqrt (xmax / upper)) (7 / 3) (22 / 7) := by
    unfold mass; positivity [positive 0, positive 1, positive 2, positive 3, positive 4]
  calc _ = Real.sqrt angle * (mass (decayCoeff index) upper (Real.sqrt (xmax / upper))
            (7 / 3) (22 / 7) / den) := by
         unfold gradientStretchCorner mass den
         apply congrArg (Real.sqrt angle * ·)
         congr 1
         · linear_combination -(decayCoeff index 3 : ℝ) * cot - (decayCoeff index 4 : ℝ) * tip
         · ring
       _ ≤ _ := mul_le_mul_of_nonneg_left
         (div_le_div₀ (masspos.trans compare) compare hl low) (Real.sqrt_nonneg _)

/-- Binary corner in real arithmetic, before any outward endpoint rounding. -/
def binaryCorner (index : Fin 3) (upper xmax angle : ℝ) : ℝ :=
  Real.sqrt angle * (mass (coefficient index) upper (Real.sqrt (xmax / upper))
    (3 + (EtaMass.middle : ℝ)) (3 + (EtaMass.last : ℝ)) / denominator upper)

/-- Replacing both binary weights at the common upper radius by the printed ones costs at most
one relative unit roundoff. The strictly positive constant term pays the absolute numerator loss. -/
theorem printed_le_relative_corner (index : Fin 3) (hi : index = 1 ∨ index = 2)
    {upper xmax angle : ℝ} (hupper : 0 < upper) (hunit : upper ≤ 1)
    (hxmax : 0 ≤ xmax) (hxr : xmax ≤ upper) :
    gradientStretchCorner index upper xmax angle ≤
      (1 + 1 / 2 ^ 53 : ℝ) * binaryCorner index upper xmax angle := by
  let factor : ℝ := 1 + 1 / 2 ^ 53
  let eps : ℝ := denCoeff - 1 / 5
  let binary := mass (coefficient index) upper (Real.sqrt (xmax / upper))
    (3 + (EtaMass.middle : ℝ)) (3 + (EtaMass.last : ℝ))
  have rat : (∀ term, 0 ≤ coefficient index term) ∧ 0 ≤ denCoeff ∧
      0 ≤ denCoeff - 1 / 5 ∧ denCoeff - 1 / 5 < 1 ∧
      0 ≤ (1 + 1 / 2 ^ 53) * (1 - (denCoeff - 1 / 5)) - 1 ∧
      gradientCornerAllowance index ≤
        ((1 + 1 / 2 ^ 53) * (1 - (denCoeff - 1 / 5)) - 1) * coefficient index 0 := by
    rcases hi with rfl | rfl <;> decide +kernel
  obtain ⟨hc, hd, h0, h1, hcoef, hbudget⟩ := rat
  have hc' (term : Fin 5) : 0 ≤ (coefficient index term : ℝ) := by exact_mod_cast hc term
  have he : 0 ≤ eps := by
    simpa [eps] using (Rat.cast_le (K := ℝ)).2 h0
  have he1 : eps < 1 := by
    simpa [eps] using (Rat.cast_lt (K := ℝ)).2 h1
  have hf : 0 ≤ factor * (1 - eps) - 1 := by
    simpa [factor, eps] using (Rat.cast_le (K := ℝ)).2 hcoef
  have hb : (gradientCornerAllowance index : ℝ) ≤
      (factor * (1 - eps) - 1) * (coefficient index 0 : ℝ) := by
    simpa [factor, eps] using (Rat.cast_le (K := ℝ)).2 hbudget
  have hden : 1 ≤ denominator upper := by
    have hd' : 0 ≤ (denCoeff : ℝ) := by exact_mod_cast hd
    have first : 0 ≤ upper ^ (3 / 2 : ℝ) / 2 := by positivity
    have last : 0 ≤ (denCoeff : ℝ) * upper ^ (2 + (denRaw : ℝ)) := by positivity
    unfold denominator; linarith only [first, last]
  have hlead : (coefficient index 0 : ℝ) ≤ binary := by
    dsimp only [binary, mass]
    have hrest : 0 ≤ (coefficient index 1 : ℝ) * upper +
        coefficient index 2 * upper ^ (3 + (EtaMass.middle : ℝ)) +
        Real.sqrt (xmax / upper) * (coefficient index 3 * upper ^ (11 / 4 : ℝ) +
        coefficient index 4 * upper ^ (3 + (EtaMass.last : ℝ))) := by
      positivity [hc' 1, hc' 2, hc' 3, hc' 4]
    linarith only [hrest]
  have hmass := (hc' 0).trans hlead
  have pay := hb.trans (mul_le_mul_of_nonneg_left hlead hf)
  have hnum : binary + (gradientCornerAllowance index : ℝ) ≤ factor * binary * (1 - eps) := by
    linarith only [pay]
  have hlow : 0 < denominator upper - eps := by linarith
  have first := corner_le_binary_upper (angle := angle) index hi hupper hunit hxmax hxr hlow
    (le_refl _) (le_refl _)
  have hcross : (1 - eps) * denominator upper ≤ denominator upper - eps := by
    nlinarith only [mul_nonneg he (sub_nonneg.mpr hden)]
  have hfactor : 0 ≤ factor := by norm_num [factor]
  have hdpos : 0 < denominator upper := by linarith
  have hdiv : (binary + (gradientCornerAllowance index : ℝ)) / (denominator upper - eps) ≤
      (factor * binary) / denominator upper := by
    rw [div_le_div_iff₀ hlow hdpos]
    calc _ ≤ (factor * binary * (1 - eps)) * denominator upper :=
           mul_le_mul_of_nonneg_right hnum hdpos.le
         _ = (factor * binary) * ((1 - eps) * denominator upper) := mul_assoc ..
         _ ≤ _ := mul_le_mul_of_nonneg_left hcross (mul_nonneg hfactor hmass)
  refine first.trans ((mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg angle)).trans_eq ?_)
  change _ = factor * (Real.sqrt angle * (binary / denominator upper)); ring

/-- If the ray price changes, the two minima in the actual stretching estimate need only the
same relative allowance. The other alternatives must themselves be valid. -/
theorem nestedPrice_le_relative (index : Fin 3) (hi : index = 1 ∨ index = 2)
    {upper xmax angle raw cap plain avg : ℝ} (hu : 0 < upper) (hunit : upper ≤ 1)
    (hx : 0 ≤ xmax) (hxr : xmax ≤ upper) (ha : 0 ≤ raw) (hc : 0 ≤ cap)
    (hb : 0 ≤ plain) (hm : 0 ≤ avg) :
    min raw (cap * min (gradientStretchCorner index upper xmax angle * avg) plain) ≤
      (1 + 1 / 2 ^ 53 : ℝ) *
        min raw (cap * min (binaryCorner index upper xmax angle * avg) plain) := by
  let factor : ℝ := 1 + 1 / 2 ^ 53
  have hf : 1 ≤ factor := by norm_num [factor]
  have hfn := (zero_le_one.trans hf)
  have hq := mul_le_mul_of_nonneg_right
    (printed_le_relative_corner (angle := angle) index hi hu hunit hx hxr) hm
  change _ ≤ factor * min _ _
  rw [mul_min_of_nonneg _ _ hfn, mul_left_comm factor cap, mul_min_of_nonneg _ _ hfn]
  apply min_le_min (le_mul_of_one_le_left ha hf) (mul_le_mul_of_nonneg_left _ hc)
  apply min_le_min _ (le_mul_of_one_le_left hb hf)
  simpa only [factor, mul_assoc] using hq

end Boussinesq.BoundaryBlowup.StretchBinary
