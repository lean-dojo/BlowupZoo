module

public import BoussinesqBlowup.Boundary.Stability.SignedAxis.Formal.CornerSlope
public import BoussinesqBlowup.Boundary.Interfaces.OnePointObservation
public import BoussinesqBlowup.Boundary.Stability.WeightedForcing

/-!
# The two physical perturbation prices for the axis weight

## Motivation
What does the minimum in the axis perturbation estimate pay in the signed box condition?

## The idea
The radial weight decreases away from the origin. Its logarithmic slope is a weighted mean
of three negative exponents. The axial factor contributes one additional horizontal half,
so the absolute values introduce no loss. The squared radial directions sum to one. This
gives a global price wherever the weight is finite, including inside the first mesh cell.
On a regular cell the corner comparison gives a second price for the same quantity.

## Main results
* `weightTransportBound_axis_eq` (all): the two directions share one radial slope.
* `weightTransportBound_axis_le_global`, `weightTransportBound_axis_le_min` (all): the
  global and two-candidate prices, respectively.
* `SupWeight.axis_margin_iff`, `SupWeight.axis_margin_of_cell_price` (all): the normalized
  physical margin and its sufficient test using the cell prices.

## Relations
Uses `axisRadialSlope_le_corner_price` and `weightTransportBound_smul` to pay
`SupWeight.margin` for the axis row of `BoxCertificates`.

## What stays open
The lower endpoint of the signed aggregate must cover the common rate on every cell.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

private theorem slope_bounds {r : ℝ} (hr : 0 < r) : 0 ≤ -axisRadialSlope false r ∧
    -axisRadialSlope false r ≤ 2 := by
  obtain ⟨lo, _⟩ := holder_firstCell_log_slope hr (le_refl r)
  constructor
  · dsimp [axisRadialSlope, axisHolderTailMass]
    apply neg_nonneg.mpr
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have hf := Real.rpow_pos_of_pos hr (-2 : ℝ)
    have hm := Real.rpow_pos_of_pos hr (-(1/2) : ℝ)
    have ht := Real.rpow_pos_of_pos hr (-(1/6) : ℝ)
    linarith
  · dsimp [axisRadialSlope, axisHolderTailMass]
    convert neg_le_neg lo using 1 <;> ring

private theorem axis_partial {x : ℝ^2} (hx : x 0 ≠ 0) (idx : Fin 2) :
    x idx * (∂[idx] axisWeight) x / axisWeight x =
      (if idx = 0 then -(1 / 2) else 0) + (x idx / ‖x‖) ^ 2 * axisRadialSlope false ‖x‖ := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr fun e ↦ hx (by simp [e])
  rw [axisWeight_eq_axialPowerSum, mul_div_assoc]
  change x idx * (fderiv ℝ _ x (EuclideanSpace.single idx 1) / _) = _
  rw [PDE.Analysis.fderiv_common_axial_sum_div 0 _ _ _ _ hx]
  · have alternatives : idx = 0 ∨ idx = 1 := by omega
    rcases alternatives with rfl | rfl <;>
      norm_num [Fin.sum_univ_two, Fin.sum_univ_four, PiLp.single_apply,
        holderWeightCoeff, holderWeightExponent, axisRadialSlope, axisHolderTailMass] <;>
      field_simp [hx, hn.ne'] <;> ring
  · norm_num [Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]; positivity

/-- The horizontal half-charge is added only once; both coordinate logarithmic derivatives
have the same sign as the radial slope on the quadrant. -/
theorem weightTransportBound_axis_eq {x : ℝ^2} (hx : x 0 ≠ 0) (ratio : Fin 2 → ℝ) :
    weightTransportBound ratio axisWeight x = ratio 0 / 2 +
      (∑ idx, ratio idx * (x idx / ‖x‖) ^ 2) * -axisRadialSlope false ‖x‖ := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr fun e ↦ hx (by simp [e])
  have hs := (slope_bounds hn).1
  rw [weightTransportBound, axis_partial hx, axis_partial hx]
  have off : (1 : Fin 2) ≠ 0 := by decide
  simp only [ite_true, ite_eq_right off, zero_add, Fin.sum_univ_two]
  have dirs (idx : Fin 2) := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x idx / ‖x‖))
    (neg_nonneg.mp hs)
  rw [abs_of_nonpos (by linarith only [dirs 0]), abs_of_nonpos (dirs 1)]
  ring

/-- The squared radial directions sum to one, so the global radial charge uses the larger
transport ratio only. This bound does not use a value of the weight at the mesh vertex. -/
theorem weightTransportBound_axis_le_global {x : ℝ^2} (hx : x 0 ≠ 0) (ratio : Fin 2 → ℝ)
    (positive : ∀ idx, 0 ≤ ratio idx) : weightTransportBound ratio axisWeight x ≤
      ratio 0 / 2 + 2 * max (ratio 0) (ratio 1) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr fun eq ↦ hx (by simp [eq])
  have normSq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have unit : (x 0 / ‖x‖) ^ 2 + (x 1 / ‖x‖) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← normSq, div_self (pow_ne_zero _ hn.ne')]
  let hi := max (ratio 0) (ratio 1)
  have mix : ∑ idx, ratio idx * (x idx / ‖x‖) ^ 2 ≤ hi := by
    rw [Fin.sum_univ_two]
    calc _ ≤ hi * (x 0 / ‖x‖) ^ 2 + hi * (x 1 / ‖x‖) ^ 2 := add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
      _ = hi := by rw [← mul_add, unit, mul_one]
  rw [weightTransportBound_axis_eq hx]
  exact add_le_add_right ((mul_le_mul mix (slope_bounds hn).2 (slope_bounds hn).1
    ((positive 0).trans (le_max_left ..))).trans_eq (mul_comm hi 2)) _

/-- On a regular cell both directional corner estimates and the global slope price bound
the actual perturbation term. The half-charge does not take part in the minimum. -/
theorem weightTransportBound_axis_le_min {x : ℝ^2} (hx : x 0 ≠ 0) (ratio : Fin 2 → ℝ)
    (positive : ∀ idx, 0 ≤ ratio idx) {lower : ℝ} (hl : 0 < lower) (hr : lower ≤ ‖x‖)
    (adjacent cap : Fin 2 → ℝ) (ha : ∀ idx, lower ≤ adjacent idx)
    (hc : ∀ idx, |x idx / ‖x‖| ≤ cap idx)
    (reserve : ∀ idx, ((axisSlopeLossFactors.2 : ℝ) * (axisSlopeRoundingShift : ℝ)) * lower ≤
      (adjacent idx - lower) * -(binaryVorticityTail : ℝ)) :
    weightTransportBound ratio axisWeight x ≤ ratio 0 / 2 +
      min (2 * max (ratio 0) (ratio 1)) (∑ idx, ratio idx *
        (cap idx ^ 2 * (adjacent idx / lower * -axisRadialSlope true lower))) := by
  rw [← min_add_add_left]
  refine le_min (weightTransportBound_axis_le_global hx ratio positive) ?_
  rw [weightTransportBound_axis_eq hx, Finset.sum_mul]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro idx _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (positive idx)
  simpa only [sq_abs] using axisRadialSlope_le_corner_price hl hr (ha idx) (abs_nonneg _)
    (hc idx) (reserve idx)

/-- Cancel the axis forcing normalization before comparing the two transport prices. The
strain, transport, damping and rate have coefficient one in the normalized physical test. -/
theorem SupWeight.axis_margin_iff (P : FrozenProfile) (br : ResidualBudget) (bf : ForcingBudget)
    (rate : ℝ) (x : ℝ^2) : SupWeight.axis.margin P br bf rate x ↔
    (P.axisLinearBound bf energyThreshold x + br.axis x + axisWeight x / decayWeight 0 x *
      (bf.finiteRankNonlinear 0 x + bf.residualOperator 0 x)) * (√2 / holderCoupling) /
      energyThreshold + P.strainBound + weightTransportBound (fun idx ↦ bf.transportRatio idx x)
        axisWeight x + P.dampingCoefficient 0 axisWeight x ≤ -rate := by
  rw [← mul_le_mul_iff_left₀ energyThreshold_pos]
  simp only [SupWeight.margin, forcingCosts, forcingScale, component, weight, axisNonlinearBound,
    stretchBound, axisCoupling, Matrix.cons_val_zero]
  have hs : (√(2 : ℝ)) ≠ 0 := by positivity
  have hc : (holderCoupling : ℝ) ≠ 0 := by norm_num [holderCoupling]
  apply Iff.of_eq
  congr 1
  field_simp [hs, hc, energyThreshold_pos.ne']
  ring

/-- A lower signed cell remainder pays the actual box test. Its transport receipt can be
the global price at the singular corner or the smaller verified price on a regular cell. -/
theorem SupWeight.axis_margin_of_cell_price (P : FrozenProfile) (br : ResidualBudget)
    (bf : ForcingBudget) (rate : ℝ) (x : ℝ^2) (ratio : Fin 2 → ℝ)
    {energy strain transport other damping : ℝ} (he : 0 ≤ energy)
    (hratio : ∀ idx, bf.transportRatio idx x ≤ energy * ratio idx)
    (hstrain : P.strainBound ≤ energy * strain)
    (htransport : weightTransportBound ratio axisWeight x ≤ transport)
    (hother : (P.axisLinearBound bf energyThreshold x + br.axis x + axisWeight x / decayWeight 0 x *
      (bf.finiteRankNonlinear 0 x + bf.residualOperator 0 x)) * (√2 / holderCoupling) /
        energyThreshold ≤ other)
    (hd : P.dampingCoefficient 0 axisWeight x ≤ damping)
    (paid : rate ≤ -damping - other - energy * (strain + transport)) :
    SupWeight.axis.margin P br bf rate x := by
  apply (axis_margin_iff ..).mpr
  have comparison : weightTransportBound (fun idx ↦ bf.transportRatio idx x) axisWeight x ≤
      weightTransportBound (fun idx ↦ energy * ratio idx) axisWeight x := by
    exact add_le_add (mul_le_mul_of_nonneg_right (hratio 0) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hratio 1) (abs_nonneg _))
  rw [weightTransportBound_smul] at comparison
  have ht := comparison.trans (mul_le_mul_of_nonneg_left htransport he)
  linarith only [hother, hstrain, ht, hd, paid]

end Boussinesq.BoundaryBlowup
