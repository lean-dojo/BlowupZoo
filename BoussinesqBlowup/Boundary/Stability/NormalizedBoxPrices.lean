module

public import BoussinesqBlowup.Boundary.Interfaces.BoxCertificates
import BoussinesqBlowup.Boundary.Stability.GrowingWeights

/-!
# The one-point margins in the units of the cell checks

## Motivation

Can the point margins be read directly from the normalized cell subtraction?

## The idea

Read damping and linear cost on the same child before subtracting the nonlinear cost of its
parent. Convert each of the two normalized costs to physical units with the same energy scale.

## Main results

* `NormalizedBoxRow.margin_of_subcell_min` (all): the combined minimum works for every child.
* `StabilityTables.normalizedPointMargins` (construction): the three one-point margins of
  the tables with these prices, in the units used in the bootstrap.

## Relations

Uses `Finset.inf'_le` and `growScale_pos`. Supplies `BoxCertificates.decay`,
`BoxCertificates.axis` and `BoxCertificates.grow` at the same table witnesses.

## What stays open

The physical damping and forcing comparisons to these very prices are separate hypotheses.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- The three operands of a normalized point check, before taking their signed difference. -/
structure NormalizedBoxRow where
  /-- Upper endpoint of the signed damping, without an energy factor. -/
  damping : ℝ
  /-- Upper linear price, including the scale and normalized by the bootstrap threshold. -/
  linear : ℝ
  /-- Upper nonlinear and error price, in the same units as the linear price. -/
  nonlinear : ℝ

/-- A lower bound on the parent minimum after charging its nonlinear cost holds on every
child. Take the minimum of the signed difference, not the difference of separate maxima. -/
theorem NormalizedBoxRow.margin_of_subcell_min {Child : Type*} {children : Finset Child}
    {child : Child} (hchild : child ∈ children) (damping linear : Child → ℝ)
    {nonlinear rate : ℝ} (hmin : rate ≤ children.inf' ⟨child, hchild⟩
      (fun idx ↦ -damping idx - linear idx) - nonlinear) :
    rate ≤ -damping child - linear child - nonlinear :=
  hmin.trans (sub_le_sub_right (Finset.inf'_le (fun idx ↦ -damping idx - linear idx) hchild) _)

private theorem scale_margin (row : NormalizedBoxRow) {rate scale : ℝ} (hs : scale ≠ 0)
    (hg : rate ≤ -row.damping - row.linear - row.nonlinear) :
    rate * energyThreshold ≤ -row.damping * energyThreshold - scale *
      (energyThreshold * row.linear / scale + energyThreshold * row.nonlinear / scale) := by
  calc _ ≤ (-row.damping - row.linear - row.nonlinear) * energyThreshold :=
          mul_le_mul_of_nonneg_right hg energyThreshold_nonneg
       _ = _ := by field_simp; ring

/-- Replace only the one-point entries by the checked prices in physical units. All two-point
entries and the common off-diagonal bound of `rest` keep their values. -/
def StabilityTables.withNormalizedBoxRows (rest : StabilityTables)
    (decay grow : Fin 3 → ℝ^2 → NormalizedBoxRow) (axis : ℝ^2 → NormalizedBoxRow) :
    StabilityTables := { rest with
  dampDecay := fun idx point ↦ (decay idx point).damping
  linearDecay := fun idx point ↦ energyThreshold * (decay idx point).linear
  nonlinearDecay := fun idx point ↦ energyThreshold * (decay idx point).nonlinear
  dampAxis := fun point ↦ (axis point).damping
  linearAxis := fun point ↦ energyThreshold * (axis point).linear / (√2 / holderCoupling)
  nonlinearAxis := fun point ↦ energyThreshold * (axis point).nonlinear / (√2 / holderCoupling)
  dampGrow := fun idx point ↦ (grow idx point).damping
  linearGrow := fun idx point ↦ energyThreshold * (grow idx point).linear / growScale idx
  nonlinearGrow := fun idx point ↦ energyThreshold * (grow idx point).nonlinear / growScale idx }

/-- The three normalized subtractions give the corresponding margins on the box at the
printed scales. This fixes the two price witnesses separately; it does not prove either
one bounds the physical forcing. -/
theorem StabilityTables.normalizedPointMargins (rest : StabilityTables)
    (decay grow : Fin 3 → ℝ^2 → NormalizedBoxRow) (axis : ℝ^2 → NormalizedBoxRow)
    {edge rate : ℝ}
    (hd : ∀ idx, ∀ point ∈ boxRegion edge, rate ≤ -(decay idx point).damping -
      (decay idx point).linear - (decay idx point).nonlinear)
    (ha : ∀ point ∈ boxRegion edge, rate ≤ -(axis point).damping -
      (axis point).linear - (axis point).nonlinear)
    (hg : ∀ idx, ∀ point ∈ boxRegion edge, rate ≤ -(grow idx point).damping -
      (grow idx point).linear - (grow idx point).nonlinear) :
    let tab := rest.withNormalizedBoxRows decay grow axis
    (∀ idx, ∀ point ∈ boxRegion edge, rate * energyThreshold ≤
      -tab.dampDecay idx point * energyThreshold -
        tab.linearDecay idx point - tab.nonlinearDecay idx point) ∧
    (∀ point ∈ boxRegion edge, rate * energyThreshold ≤ -tab.dampAxis point * energyThreshold -
      √2 / holderCoupling * (tab.linearAxis point + tab.nonlinearAxis point)) ∧
    (∀ idx, ∀ point ∈ boxRegion edge, rate * energyThreshold ≤
      -tab.dampGrow idx point * energyThreshold - growScale idx *
        (tab.linearGrow idx point + tab.nonlinearGrow idx point)) := by
  refine ⟨fun idx point hp ↦ ?_, fun point hp ↦ ?_, fun idx point hp ↦ ?_⟩
  · simpa [withNormalizedBoxRows, sub_sub] using
      scale_margin (decay idx point) (scale := 1) one_ne_zero (hd idx point hp)
  · exact scale_margin (axis point) (div_ne_zero (by positivity)
      (by norm_num [holderCoupling])) (ha point hp)
  · exact scale_margin (grow idx point) (growScale_pos idx).ne' (hg idx point hp)

end Boussinesq.BoundaryBlowup
