module

public import BoussinesqBlowup.Boundary.Stability.CoupledTransport.Formal.FrozenStretch

/-!
# The signed frozen coefficient on the second wall strip

## Motivation
Can a quotient interval pay the strain even when it does not contain the derivative?

## The idea
On the second strip two points of the short quotient interval enclose an affine mixing
of the derivative with the left nodal quotient. Recover the derivative by extrapolating
once. Keep the signed angular multiplier on the short quotient's variation: where the
other coordinate is long, the doubled transport price pays the extrapolation error.

## Main results
* `abs_second_strip_stretch_le_doubled` (family): a charge from the parent endpoint caps.

## Relations
Supplies a coefficient cap for `lintegral_uncut_transport_sub_stretch_le` in (D.17).

## What stays open
An angular condition alone does not pay interior stretching without the affine witness.
-/

public section

namespace Boussinesq.BoundaryBlowup

/-- On a second-strip child the full signed coefficient fits the same doubled transport
charge. The two witnesses in the short interval may recover either sign of the strain;
this allows one proof for both coordinate orientations. -/
theorem abs_second_strip_stretch_le_doubled
    {short long stretch angle tilt center other radius width anchor mixed ratio sumCap diffCap : ℝ}
    (ha : |short - center| ≤ radius) (hb : |long - other| ≤ width)
    (hq : |anchor - center| ≤ radius) (hm : |mixed - center| ≤ radius)
    (hratio : 0 ≤ ratio)
    (hd : (1 + ratio) * mixed - ratio * anchor = stretch ∨
      (1 + ratio) * mixed - ratio * anchor = -stretch)
    (hsum : max |(center + radius) + (other + width)|
      |(center - radius) + (other - width)| ≤ sumCap)
    (hdiff : max |(center + radius) - (other - width)|
      |(center - radius) - (other + width)| ≤ diffCap)
    (ht : 1 / 4 ≤ tilt) (hang : |angle| ≤ tilt)
    (hroom : |1 + 2 * angle| + (1 + 2 * ratio) ≤ 2 + 4 * tilt) :
    |short + long + 2 * angle * (short - long) + stretch| ≤ 2 * sumCap + 4 * tilt * diffCap := by
  have hr := (abs_nonneg _).trans ha
  have hw := (abs_nonneg _).trans hb
  have signed : |(1 + ratio) * mixed - ratio * anchor| = |stretch| := by
    rcases hd with h | h <;> simp [h]
  have hex := abs_sub ((1 + ratio) * (mixed - center)) (ratio * (anchor - center))
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + ratio), abs_of_nonneg hratio] at hex
  have hstretch : |stretch| ≤ |center| + (1 + 2 * ratio) * radius := by
    have leftBound := mul_le_mul_of_nonneg_left hm (show 0 ≤ 1 + ratio by linarith)
    have rightBound := mul_le_mul_of_nonneg_left hq hratio
    rw [← signed]
    calc _ = |center + ((1 + ratio) * (mixed - center) - ratio * (anchor - center))| := by ring_nf
         _ ≤ _ := (abs_add_le ..).trans (by linarith only [hex, leftBound, rightBound])
  have hcSum : |center + other| + (radius + width) ≤ sumCap := by
    rw [← le_sub_iff_add_le, abs_le]
    have caps := max_le_iff.mp hsum
    constructor <;> linarith only [(abs_le.mp caps.1).2, (abs_le.mp caps.2).1]
  have hcDiff : |center - other| + (radius + width) ≤ diffCap := by
    rw [← le_sub_iff_add_le, abs_le]
    have caps := max_le_iff.mp hdiff
    constructor <;> linarith only [(abs_le.mp caps.1).2, (abs_le.mp caps.2).1]
  have hcenter := abs_add_le (center + other) (center - other)
  rw [show center + other + (center - other) = 2 * center by ring, abs_mul, abs_two] at hcenter
  have hor : |1 + 2 * angle| ≤ 2 + 4 * tilt - (1 + 2 * ratio) := by linarith only [hroom]
  have ver : |1 - 2 * angle| ≤ 2 + 4 * tilt := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.mp hang).1, (abs_le.mp hang).2, ht]
  have prod {coef arg cap rad : ℝ} (hc : |coef| ≤ cap) (hd : |arg| ≤ rad) :
      |coef * arg| ≤ cap * rad := by
    rw [abs_mul]; exact mul_le_mul hc hd (abs_nonneg _) ((abs_nonneg _).trans hc)
  have tiltBound := prod hang (le_refl |center - other|)
  have sumBound := prod hor ha
  have diffBound := prod ver hb
  have assembled : |short + long + 2 * angle * (short - long) + stretch| ≤
      |center + other| + 2 * |angle * (center - other)| + |(1 + 2 * angle) * (short - center)| +
      |(1 - 2 * angle) * (long - other)| + |stretch| := by
    rw [show short + long + 2 * angle * (short - long) = center + other +
      2 * (angle * (center - other)) + (1 + 2 * angle) * (short - center) +
      (1 - 2 * angle) * (long - other) by ring]
    generalize center + other = base
    generalize angle * (center - other) = tilted
    generalize (1 + 2 * angle) * (short - center) = nearTerm
    generalize (1 - 2 * angle) * (long - other) = farTerm
    have first := abs_add_le base (2 * tilted)
    rw [abs_mul, abs_two] at first
    linarith only [first, abs_add_le (base + 2 * tilted) nearTerm,
      abs_add_le (base + 2 * tilted + nearTerm) farTerm,
      abs_add_le (base + 2 * tilted + nearTerm + farTerm) stretch]
  nlinarith only [assembled, tiltBound, sumBound, diffBound, hcenter, hstretch,
    hcSum, mul_le_mul_of_nonneg_left hcDiff (show 0 ≤ 4 * tilt by linarith),
    abs_nonneg (center + other), mul_nonneg (show 0 ≤ 2 * tilt - 1 / 2 by linarith)
      (abs_nonneg (center - other))]

end Boussinesq.BoundaryBlowup
