module

public import BoussinesqBlowup.Boundary.Stability.VelocityModes

/-!
# The prescribed velocity modes on the origin plateau

## Motivation
When do the boundary modes in (4.44) have the same strain as the derivative of velocity?

## The idea
Every boundary partial sum is one before its first knot. The far modes then vanish,
while the differences of the boundary kernels telescope from the origin kernel to zero.
The surviving coefficient is a cubic velocity with the indicated quadratic strain.

## Main results
* `boundaryPartialSum_eq_one_of_first` (all): a first-knot test for every partial sum.
* `VelocityModeParameters.kernel_mode_sum_on_plateau` (all): one origin kernel in all channels.
* `taylorCoefficient_axis_derivatives` (all): the two normal derivatives have opposite signs.

## Relations
Uses `boundaryLevelKernel` and `VelocityModeParameters.boundaryTotal` for the finite sum
in `VelocityApproximation.HasModes.approx_on_origin_plateau`.

## What stays open
This identity does not bound the physical velocity remainder on a mesh cell.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- Below the first knot and the common height, every partial cutoff is one. -/
theorem boundaryPartialSum_eq_one_of_first {count : ℕ} {nodes : Fin (count + 2) → ℝ}
    (order : StrictMono nodes) {height : ℝ} (pos : 0 < height)
    {site : ℝ^2} (horizontal : |site 0| ≤ nodes 0) (vertical : site 1 ≤ height)
    (idx : Fin (count + 1)) : boundaryPartialSum nodes height idx site = 1 := by
  rw [boundaryPartialSum, evenCutoffComplement_of_abs_le
    (sub_pos.mpr (order (show idx.castSucc < idx.succ from Fin.castSucc_lt_succ)))
    (horizontal.trans (order.monotone (Fin.zero_le _))),
    cutoffComplement_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr vertical) pos.le),
    mul_one]

private theorem sum_levels {count : ℕ} (nodes : Fin (count + 2) → ℝ)
    (width : Fin count → ℝ) (component : VelocityComponent) (source : ℝ^2) :
    ∑ idx : Fin (count + 1), (boundaryLevelKernel component nodes width idx.castSucc source -
      boundaryLevelKernel component nodes width idx.succ source) = originKernel source := by
  let level := fun idx ↦ boundaryLevelKernel component nodes width idx source
  have first : level 0 = originKernel source := rfl
  have last : level (Fin.last (count + 1)) = 0 := by
    change boundaryLevelKernel component nodes width (Fin.last count).succ source = 0
    simp only [boundaryLevelKernel, Fin.cases_succ, Fin.lastCases_last, Pi.zero_apply]
  change ∑ idx : Fin (count + 1), (level idx.castSucc - level idx.succ) = _
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_castSucc level, Fin.sum_univ_succ level, first, last]

/-- On the common plateau the combined kernel is the origin kernel times the Taylor
coefficient, including in the two telescoped boundary channels. -/
theorem VelocityModeParameters.kernel_mode_sum_on_plateau (params : VelocityModeParameters)
    (comp : VelocityComponent) (site source : ℝ^2) (origin : params.originCutoff site = 1)
    (ux : ∀ idx, boundaryPartialSum params.uxPoint params.height idx site = 1)
    (hor : ∀ idx, boundaryPartialSum params.uPoint params.height idx site = 1) :
    ∑ idx, params.kernel idx source * params.mode idx comp site =
      originKernel source * taylorCoefficient comp site := by
  have total : params.boundaryTotal comp site = 1 := by
    cases comp
    · exact hor _
    · exact origin
    · exact ux _
    · exact origin
    · exact origin
  simp only [VelocityModeParameters.kernel, VelocityModeParameters.mode,
    VelocityModeParameters.rank]
  erw [Fin.sum_univ_add (a := params.farCount)]
  simp only [Fin.addCases_left, Fin.addCases_right, VelocityModeParameters.farMode, total,
    sub_self, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Fin.sum_univ_add (a := 1)]
  simp only [Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_one]
  rw [Fin.sum_univ_add (a := params.uxCount + 1)]
  cases comp <;>
    simp [Fin.addCases_left, Fin.addCases_right, VelocityModeParameters.uxMode,
      VelocityModeParameters.uMode, VelocityModeParameters.originMode, hor, ux, origin,
      ← Finset.sum_mul, VelocityModeParameters.uxKernel, VelocityModeParameters.uKernel,
      -Finset.sum_sub_distrib, sum_levels]

/-- The two normal derivatives of the Taylor velocity are the strain and its negative. -/
theorem taylorCoefficient_axis_derivatives (horizontal vertical : ℝ) :
    HasDerivAt (fun t : ℝ ↦ taylorCoefficient .u !₂[t, vertical])
      (taylorCoefficient .ux !₂[horizontal, vertical]) horizontal ∧
    HasDerivAt (fun t : ℝ ↦ taylorCoefficient .v !₂[horizontal, t])
      (-taylorCoefficient .ux !₂[horizontal, vertical]) vertical := by
  constructor
  · convert ((((hasDerivAt_id horizontal).pow 3).div_const 3).sub
      ((hasDerivAt_id horizontal).mul_const (vertical ^ 2))).neg using 1 <;>
      first | rfl | simp [taylorCoefficient]
  · convert (((hasDerivAt_id vertical).const_mul (horizontal ^ 2)).sub
      (((hasDerivAt_id vertical).pow 3).div_const 3)) using 1 <;>
      first | rfl | simp [taylorCoefficient]

end Boussinesq.BoundaryBlowup
