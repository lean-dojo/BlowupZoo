module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.PairJet
public import BoussinesqBlowup.Boundary.Analysis.WeightPowerBounds
public import Upstream.PDEAtlas.Analysis.Approximation.WeightedEndpointSupport

/-!
# Pricing the corrected vorticity mode without differentiating a singular quotient

## Motivation
Can the horizontal vorticity row use the stored mode endpoints instead of the angular callback?

## The idea
The full vorticity weight decreases with radius. Use signed bounds on the two unweighted values
and their difference to price the weighted difference directly. Apply the gap and restore the
energy just once. The price is for this pair and this history, not a uniform cell supremum.

## Main results
* `swappedAngularCap_iff` (all): exactly when the vertical angular cap covers the horizontal one.
* `vorticityJet_le_of_signed_endpoints` (family): a sufficient price for the physical strain flow.

## Relations
Uses `PDE.Analysis.weightedEndpoint_le` and `holderWeight_zero_eq`. Its conclusion supplies the
last input of `SplitHistory.vorticity_pairForcing_le` at the same pair and energy.

## What stays open
The enclosure of the corrected mode of the stored evolution and its fit in the retained slot.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- On a rectangle of the first quadrant, the untransposed angular callback is large enough on
the common mesh diagonal and above it. On a bottom strip with positive left edge it is not. -/
theorem swappedAngularCap_iff {left right bottom top : ℝ} (hl : 0 ≤ left) (hr : 0 < right)
    (hb : 0 ≤ bottom) (ht : 0 < top) :
    right / √(right ^ 2 + bottom ^ 2) ≤ top / √(left ^ 2 + top ^ 2) ↔
      left * right ≤ bottom * top := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), div_pow, div_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← sq_le_sq₀ (mul_nonneg hl hr.le) (mul_nonneg hb ht.le)]
  constructor <;> intro bound <;> nlinarith only [bound]

/-- Signed bounds on the two normalized mode values and their increment suffice for the exact
weighted jet on this pair. The candidate must still fit the allowance actually retained. -/
theorem vorticityJet_le_of_signed_endpoints (modes : PerturbationState) (x z : ℝ^2)
    (hx : x ≠ 0) (hz : z ≠ 0) (hr : ‖x‖ ≤ ‖z‖) {energy jet : ℝ} (he : 0 < energy)
    (firstLo firstHi secondLo secondHi incLo incHi : ℝ) :
    let mode := (strainFlowTerm modes).omega
    let left := mode x / energy
    let right := mode z / energy
    let first := holderWeight 0 x
    let second := holderWeight 0 z
    let gap := holderGap 0 (x - z)
    let positive := PDE.Analysis.weightedEndpointPrice first second firstHi secondLo secondHi incHi
    let negative := PDE.Analysis.weightedEndpointPrice first second (-firstLo) (-secondHi)
      (-secondLo) (-incLo)
    left ∈ Set.Icc firstLo firstHi → right ∈ Set.Icc secondLo secondHi →
    left - right ∈ Set.Icc incLo incHi → max positive negative * gap ≤ jet →
      |(mode x * first - mode z * second) * gap| ≤ jet * energy := by
  intro mode left right first second gap positive negative hleft hright hdiff hprice
  have hs := (holderWeight_pos 0 hz).le
  have mono (power : ℝ) (hp : power ≤ 0) := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx) hr hp
  have hw : second ≤ first := by
    dsimp only [first, second]; rw [holderWeight_zero_eq, holderWeight_zero_eq]
    linarith only [mono (-2) (by norm_num), mono (-(1 / 2)) (by norm_num),
      mono (-(1 / 6)) (by norm_num)]
  have upper : first * left - second * right ≤ positive :=
    PDE.Analysis.weightedEndpoint_le hs hw hleft.2 hright.1 hright.2 hdiff.2
  have lower := PDE.Analysis.weightedEndpoint_le hs hw (neg_le_neg hleft.1)
    (neg_le_neg hright.2) (neg_le_neg hright.1) (show -left - -right ≤ -incLo by linarith [hdiff.1])
  have hneg : -(first * left - second * right) ≤ negative := by
    simpa only [mul_neg, neg_sub_neg, neg_sub] using lower
  have habs := abs_le.mpr ⟨neg_le.mp (hneg.trans (le_max_right _ _)), upper.trans (le_max_left _ _)⟩
  have raw : (mode x * first - mode z * second) * gap =
      (first * left - second * right) * gap * energy := by
    dsimp only [left, right]; field_simp [he.ne']
  rw [raw, abs_mul, abs_of_pos he, abs_mul, abs_of_nonneg (holderGap_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right habs (holderGap_nonneg _ _)).trans hprice) he.le

end Boussinesq.BoundaryBlowup
