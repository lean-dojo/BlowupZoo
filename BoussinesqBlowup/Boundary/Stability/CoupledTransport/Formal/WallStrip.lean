module

public import BoussinesqBlowup.Boundary.Stability.CoupledTransport.Formal.FrozenStretch

/-!
# The uncut first-gradient price on a wall strip

## Motivation
When does doubling the transport price of a cell also pay for frozen stretching?

## The idea
On the first column the horizontal quotient enclosure contains the horizontal strain;
on the first row the vertical enclosure contains its negative. Test the same Cartesian
product of intervals twice to price twice the strain by the sum and difference caps.
The physical angular product never exceeds one half, even if the table uses a larger cap.

## Main results
* `lintegral_wall_stretch_le_doubled_transport` (family): the doubled price on one child.

## Relations
Uses `uncut_transport_sub_stretch_eq` for the frozen first-gradient term of (D.17).

## What stays open
The wall criterion does not identify a stored endpoint, pay the interior cells or certify
the sum of all the columns against the eta margin.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE
open scoped ENNReal

namespace Boussinesq.BoundaryBlowup

/-- The cap for either quotient can also enclose the corresponding normal derivative on
a wall cell. The comparison uses the same partner in the sum and difference estimates. -/
theorem wall_stretch_le_doubled_transport {horiz vert : Set ℝ}
    {horizontal vertical stretch angle angularProd sumCap diffCap tilt prodCap : ℝ}
    (hh : horizontal ∈ horiz) (hv : vertical ∈ vert) (hwall : stretch ∈ horiz ∨ -stretch ∈ vert)
    (hcaps : ∀ z ∈ horiz, ∀ v ∈ vert, |z + v| ≤ sumCap ∧ |z - v| ≤ diffCap)
    (hang : |angle| ≤ tilt) (hpos : 0 ≤ angularProd) (hp : angularProd ≤ prodCap)
    (hhalf : angularProd ≤ 1 / 2)
    (hgeom : min prodCap (1 / 2) * (2 * tilt + 1 / 2) ≤ 4 * prodCap * tilt) :
    angularProd * |horizontal + vertical + 2 * angle * (horizontal - vertical) + stretch| ≤
      prodCap * (2 * sumCap + 4 * tilt * diffCap) := by
  obtain ⟨hsum, hdiff⟩ := hcaps horizontal hh vertical hv
  have hd : 2 * |stretch| ≤ sumCap + diffCap := by
    rcases hwall with h | h
    · obtain ⟨hs, hd⟩ := hcaps stretch h vertical hv
      have he := (abs_add_le (stretch + vertical) (stretch - vertical)).trans (add_le_add hs hd)
      rwa [show stretch + vertical + (stretch - vertical) = 2 * stretch by ring,
        abs_mul, abs_two] at he
    · obtain ⟨hs, hd⟩ := hcaps horizontal hh (-stretch) h
      have he := (abs_sub (horizontal - -stretch) (horizontal + -stretch)).trans
        (add_le_add hd hs)
      rwa [show horizontal - -stretch - (horizontal + -stretch) = 2 * stretch by ring,
        abs_mul, abs_two, add_comm diffCap sumCap] at he
  have htilt := (abs_nonneg angle).trans hang
  have hsum0 := (abs_nonneg _).trans hsum
  have hdiff0 := (abs_nonneg _).trans hdiff
  have hbracket : |horizontal + vertical + 2 * angle * (horizontal - vertical) + stretch| ≤
      3 / 2 * sumCap + (2 * tilt + 1 / 2) * diffCap := by
    have ht := abs_add_le (horizontal + vertical) (2 * angle * (horizontal - vertical))
    simp only [abs_mul, abs_two] at ht
    linarith only [abs_add_le (horizontal + vertical + 2 * angle * (horizontal - vertical)) stretch,
      ht, hsum, hd, mul_le_mul hang hdiff (abs_nonneg _) htilt]
  have hpay := (mul_le_mul_of_nonneg_right (le_min hp hhalf)
    (show 0 ≤ 2 * tilt + 1 / 2 by positivity)).trans hgeom
  nlinarith only [mul_le_mul_of_nonneg_left hbracket hpos,
    mul_le_mul_of_nonneg_right (show 3 / 2 * angularProd ≤ 2 * prodCap by linarith) hsum0,
    mul_le_mul_of_nonneg_right hpay hdiff0]

/-- On a wall-adjacent child the same area and radial cap price the full frozen kernel,
not just its transport summands. The interval and angular hypotheses concern this child;
no measurability of its caps or averaging between children is required. -/
theorem lintegral_wall_stretch_le_doubled_transport (cell : Set (ℝ^2))
    (horizontal vertical stretch weight : ℝ^2 → ℝ) (horiz vert : Set ℝ)
    {sumCap diffCap tilt prodCap radial : ℝ}
    (hcaps : ∀ z ∈ horiz, ∀ v ∈ vert, |z + v| ≤ sumCap ∧ |z - v| ≤ diffCap)
    (hgeom : min prodCap (1 / 2) * (2 * tilt + 1 / 2) ≤ 4 * prodCap * tilt)
    (hcell : ∀ᵐ pt ∂volume.restrict cell, pt ∈ quadrant ∧ horizontal pt ∈ horiz ∧
      vertical pt ∈ vert ∧ (stretch pt ∈ horiz ∨ -stretch pt ∈ vert) ∧
      |(pt 0 ^ 2 - pt 1 ^ 2) / ‖pt‖ ^ 2| ≤ tilt ∧ pt 0 * pt 1 / ‖pt‖ ^ 2 ≤ prodCap ∧
      0 ≤ weight pt / ‖pt‖ ^ 2 ∧ weight pt / ‖pt‖ ^ 2 ≤ radial) :
    ∫⁻ pt in cell, ENNReal.ofReal (weight pt * |horizontal pt * pt 0 * ∂[0] strainKernel pt +
      vertical pt * pt 1 * ∂[1] strainKernel pt - stretch pt * strainKernel pt|) ≤
      ENNReal.ofReal (radial * (prodCap * (2 * sumCap + 4 * tilt * diffCap))) * volume cell := by
  rw [← Measure.restrict_apply_univ, ← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [hcell] with pt he
  obtain ⟨⟨hx, hy⟩, hh, hv, hwall, hang, hp, hweight, hrad⟩ := he
  have hn : pt ≠ 0 := by rintro rfl; simp at hx
  have hs : ‖pt‖ ^ 2 = pt 0 ^ 2 + pt 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hhalf : pt 0 * pt 1 / ‖pt‖ ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (pow_pos (norm_pos_iff.mpr hn) 2), hs]
    linarith only [sq_nonneg (pt 0 - pt 1)]
  have hpos : 0 ≤ pt 0 * pt 1 / ‖pt‖ ^ 2 := div_nonneg (mul_nonneg hx.le hy.le) (sq_nonneg _)
  have hprice := wall_stretch_le_doubled_transport hh hv hwall hcaps hang hpos hp hhalf hgeom
  apply ENNReal.ofReal_le_ofReal
  rw [uncut_transport_sub_stretch_eq hn, abs_mul, abs_neg, strainKernel,
    abs_of_nonneg (div_nonneg (mul_nonneg hx.le hy.le) (pow_nonneg (norm_nonneg _) 4))]
  calc _ = weight pt / ‖pt‖ ^ 2 * (pt 0 * pt 1 / ‖pt‖ ^ 2 * |horizontal pt + vertical pt +
           2 * ((pt 0 ^ 2 - pt 1 ^ 2) / ‖pt‖ ^ 2) * (horizontal pt - vertical pt) +
           stretch pt|) := by ring
       _ ≤ _ := mul_le_mul hrad hprice (mul_nonneg hpos (abs_nonneg _)) (hweight.trans hrad)

end Boussinesq.BoundaryBlowup
