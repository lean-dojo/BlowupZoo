module

public import BoussinesqBlowup.Boundary.Stability.CoupledTransport.Formal.Cells
import PDE.FDeriv.Calculus

/-!
# The signed uncut transport and stretching kernel

## Motivation
Which angular coefficient must a single cell bound for the uncut first-gradient equation?

## The idea
Add and subtract the coordinate-weighted derivatives of the homogeneous kernel. The sum
is its Euler derivative and the difference has an explicit angular factor. The frozen
stretching is multiplied by the very same kernel, so retain it in the signed coefficient.

## Main results
* `uncut_transport_sub_stretch_eq` (all): the signed local kernel in quotient variables.
* `lintegral_uncut_transport_sub_stretch_le` (all): a signed coefficient cap prices the cell.
* `lintegral_frozen_stretch_le_two_moments` (all): reuse the two transport moments for stretching.
* `doubled_transport_lt_affine_stretch_on_square` (example): strict loss on a whole square.

## Relations
Uses `advectiveDerivative_id_strainKernel` and `coord_sub_coord_partial_strainKernel` for
the uncut physical pairing in `FrozenProfile.Spec.abs_strainForcing_le_of_joint_envelope`.

## What stays open
These identities supply neither a profile-specific enclosure nor the final eta margin.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE
open scoped ENNReal NNReal

namespace Boussinesq.BoundaryBlowup

/-- With velocity `(horizontal * x, vertical * y)` the frozen horizontal strain belongs
inside the angular bracket. Taking stretching zero gives ordinary uncut transport. -/
theorem uncut_transport_sub_stretch_eq {y : ℝ^2} (hy : y ≠ 0)
    (horizontal vertical stretching : ℝ) :
    horizontal * y 0 * ∂[0] strainKernel y + vertical * y 1 * ∂[1] strainKernel y -
      stretching * strainKernel y = -((horizontal + vertical) +
        2 * ((y 0 ^ 2 - y 1 ^ 2) / ‖y‖ ^ 2) * (horizontal - vertical) + stretching) *
          strainKernel y := by
  have hsum := advectiveDerivative_id_strainKernel hy
  rw [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two] at hsum
  change y 0 * ∂[0] strainKernel y + y 1 * ∂[1] strainKernel y = -2 * strainKernel y at hsum
  have hdiff : y 0 * ∂[0] strainKernel y - y 1 * ∂[1] strainKernel y =
      -4 * ((y 0 ^ 2 - y 1 ^ 2) / ‖y‖ ^ 2) * strainKernel y := by
    rw [coord_sub_coord_partial_strainKernel hy, strainKernel]
    field_simp [norm_ne_zero_iff.mpr hy]
  linear_combination (horizontal + vertical) / 2 * hsum + (horizontal - vertical) / 2 * hdiff

/-- A cell budget for the signed angular coefficient prices the combined physical term.
The same weight and cell occur on both sides; no separate integral maxima are needed. -/
theorem lintegral_uncut_transport_sub_stretch_le (cell : Set (ℝ^2))
    (horizontal vertical stretching weight cap : ℝ^2 → ℝ) (price : ℝ≥0∞)
    (hcell : ∀ᵐ y ∂volume.restrict cell, y ≠ 0 ∧ 0 ≤ weight y ∧
      |(horizontal y + vertical y) + 2 * ((y 0 ^ 2 - y 1 ^ 2) / ‖y‖ ^ 2) *
        (horizontal y - vertical y) + stretching y| ≤ cap y)
    (hprice : ∫⁻ y in cell, ENNReal.ofReal (weight y * (cap y * |strainKernel y|)) ≤ price) :
    ∫⁻ y in cell, ENNReal.ofReal (weight y * |horizontal y * y 0 * ∂[0] strainKernel y +
      vertical y * y 1 * ∂[1] strainKernel y - stretching y * strainKernel y|) ≤ price := by
  refine le_trans (lintegral_mono_ae ?_) hprice
  filter_upwards [hcell] with y hy
  rw [uncut_transport_sub_stretch_eq hy.1, abs_mul, abs_neg]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hy.2.2 (abs_nonneg _)) hy.2.1)

/-- The unchanged angular moments suffice for transport and stretching: the strain is paid
once against the ordinary kernel mass, not the angular difference mass. The moment prices
must bound the actual inverse-weighted masses on this same cell. -/
theorem lintegral_frozen_stretch_le_two_moments (cell : Set (ℝ^2))
    (horizontal vertical stretching weight : ℝ^2 → ℝ) (sumCap diffCap stretchCap : ℝ≥0)
    (mass angledMass : ℝ≥0∞) :
    let angle := fun pt : ℝ^2 ↦ (pt 0 ^ 2 - pt 1 ^ 2) / ‖pt‖ ^ 2
    let base := fun pt ↦ weight pt * |strainKernel pt|
    (∀ᵐ pt ∂volume.restrict cell, pt ≠ 0 ∧ 0 ≤ weight pt ∧
      |horizontal pt + vertical pt| ≤ sumCap ∧ |horizontal pt - vertical pt| ≤ diffCap ∧
      |stretching pt| ≤ stretchCap) →
    AEMeasurable (fun pt ↦ ENNReal.ofReal (base pt)) (volume.restrict cell) →
    (∫⁻ pt in cell, ENNReal.ofReal (base pt)) ≤ mass →
    (∫⁻ pt in cell, ENNReal.ofReal (|angle pt| * base pt)) ≤ angledMass →
    (∫⁻ pt in cell, ENNReal.ofReal (weight pt * |horizontal pt * pt 0 * ∂[0] strainKernel pt +
      vertical pt * pt 1 * ∂[1] strainKernel pt - stretching pt * strainKernel pt|)) ≤
      ↑(sumCap + stretchCap) * mass + ↑(2 * diffCap) * angledMass := by
  intro angle base hcell hm hmass hangle
  let direct := sumCap + stretchCap
  let tilted := 2 * diffCap
  apply lintegral_uncut_transport_sub_stretch_le cell horizontal vertical stretching weight
    (fun pt ↦ (direct : ℝ) + (tilted : ℝ) * |angle pt|)
  · filter_upwards [hcell] with pt hp
    obtain ⟨hn, hw, hsum, hdiff, hstretch⟩ := hp
    refine ⟨hn, hw, ?_⟩
    have hprod := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 2 * |angle pt| by positivity)
    have htri := abs_add_le (horizontal pt + vertical pt)
      (2 * angle pt * (horizontal pt - vertical pt))
    simp only [abs_mul, abs_two] at htri
    change |(horizontal pt + vertical pt) + 2 * angle pt * (horizontal pt - vertical pt) +
      stretching pt| ≤ _
    simp only [direct, tilted, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    linarith only [abs_add_le ((horizontal pt + vertical pt) + 2 * angle pt *
      (horizontal pt - vertical pt)) (stretching pt), htri, hprod, hsum, hstretch]
  · calc
      _ ≤ ∫⁻ pt in cell, ↑direct * ENNReal.ofReal (base pt) +
          ↑tilted * ENNReal.ofReal (|angle pt| * base pt) := by
        apply lintegral_mono
        intro pt
        have expand : weight pt * (((direct : ℝ) + (tilted : ℝ) * |angle pt|) *
            |strainKernel pt|) = (direct : ℝ) * base pt +
              (tilted : ℝ) * (|angle pt| * base pt) := by
          dsimp [base]; ring
        dsimp only
        rw [expand]
        exact ENNReal.ofReal_add_le.trans (by simp [ENNReal.ofReal_mul])
      _ ≤ _ := by
        rw [lintegral_add_left' (hm.const_mul (direct : ℝ≥0∞)),
          lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        exact add_le_add (mul_le_mul_right hmass _) (mul_le_mul_right hangle _)

/-- On a positive-area diagonal square the tight doubled transport-only price per unit
area is at most `1/8`, strictly less than the frozen affine price with inverse weight `r²`.
The last inequality even allows separate upper bounds of one for cosine and sine. -/
theorem doubled_transport_lt_affine_stretch_on_square {x y : ℝ}
    (hx : x ∈ Icc 1 (65 / 64 : ℝ)) (hy : y ∈ Icc 1 (65 / 64 : ℝ)) :
    let angular := (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2)
    let product := x * y / (x ^ 2 + y ^ 2)
    8 * |angular| ≤ 1 / 8 ∧ 1 / 8 < |1 + 4 * angular| * product := by
  intro angular product
  have hlowX : 1 ≤ x ^ 2 := by nlinarith only [hx.1, sq_nonneg (x - 1)]
  have hlowY : 1 ≤ y ^ 2 := by nlinarith only [hy.1, sq_nonneg (y - 1)]
  have hhighX : x ^ 2 ≤ (65 / 64 : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ (by linarith [hx.1]) hx.2 2
  have hhighY : y ^ 2 ≤ (65 / 64 : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ (by linarith [hy.1]) hy.2 2
  have hden : 0 < x ^ 2 + y ^ 2 := by linarith
  have ha : |angular| ≤ 1 / 64 := by
    dsimp only [angular]; rw [abs_le, le_div_iff₀ hden, div_le_iff₀ hden]
    constructor <;> linarith
  have hxy : 1 * 1 ≤ x * y := mul_le_mul hx.1 hy.1 (by norm_num) (by linarith [hx.1])
  have hp : 1 / 3 < product := by
    dsimp only [product]; rw [lt_div_iff₀ hden]; linarith
  have hcoef : 3 / 4 < |1 + 4 * angular| := by
    linarith [(abs_le.mp ha).1, le_abs_self (1 + 4 * angular)]
  constructor
  · linarith
  · nlinarith only [mul_lt_mul_of_pos_left hp
      (lt_trans (by norm_num : (0 : ℝ) < 3 / 4) hcoef), hcoef]

end Boussinesq.BoundaryBlowup
