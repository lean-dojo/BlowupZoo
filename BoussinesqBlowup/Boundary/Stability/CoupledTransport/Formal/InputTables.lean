module

public import BoussinesqBlowup.Boundary.Stability.CoupledTransport.Formal.Columns
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# From the fixed table prices to the uncut nonlinear row

## Motivation
When can the angular prices be added without a new measurability premise on the density?

## The idea
The coordinate derivatives of the fixed kernel are measurable. The support of the velocity
box and strip is a finite expression in the input tables, minima and absolute values. Use the
three normalized columns as their own measurable majorants and add the point and residual prices.

## Main results
* `ForcingBudget.aemeasurable_uncutColumn` (all): measurability from the ratio and gradient tables.
* `uncut_strain_nonlinear_le_budget_of_columns` (family): the uncut `StrainBounds.nonlinear_le` row.

## Relations
Uses `strainNonlinear_lintegral_le_of_uncut_columns`; column prices can be supplied by
`ForcingBudget.uncutColumn_lintegral_le_angle_bins`.

## What stays open
The mesh and tail bounds, the residual price and their comparison with the allowance remain inputs.
-/

@[expose] public noncomputable section

open Real Set MeasureTheory PDE
open scoped ENNReal

namespace Boussinesq.BoundaryBlowup

/-- The clipped physical column is measurable for any measure when the velocity ratios,
their strain-free sum and the applicable gradients are. No residual table is used here. -/
theorem ForcingBudget.aemeasurable_uncutColumn {μ : Measure (ℝ^2)} (bf : ForcingBudget)
    {k : Fin 4} (hk : 2 ≤ (k : ℕ)) (b : Fin 3)
    (hR : ∀ i, AEMeasurable (bf.transportRatio i) μ)
    (hS : AEMeasurable (fun y ↦ bf.strainFreeRatio 0 y + bf.strainFreeRatio 1 y) μ)
    (hgradients : strainComponent k ≠ 0 → AEMeasurable (bf.strainFreeGradient 0) μ ∧
      AEMeasurable (bf.strainFreeGradient 1) μ) :
    AEMeasurable (fun y ↦ ENNReal.ofReal (4 * energyThreshold / (π * strainWeight b y) *
      bf.uncutVelocityColumn k b y)) μ := by
  have hcoord (i : Fin 2) : Measurable (fun y : ℝ^2 ↦ y i) :=
    (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).continuous.measurable
  have hkern : Measurable strainKernel := by unfold strainKernel; fun_prop
  have hpart (i : Fin 2) : Measurable (∂[i] strainKernel) :=
    measurable_fderiv_apply_const ℝ strainKernel _
  have hweight : Measurable (strainWeight b) := by
    unfold strainWeight growWeight decayWeight; fun_prop
  have htransport : AEMeasurable (bf.strainTransportBound k) μ := by
    change AEMeasurable (fun y ↦ bf.strainTransportBound k y) μ
    simp only [ForcingBudget.strainTransportBound, ite_eq_right (not_lt.mpr hk),
      Analysis.boxStripSupport]
    fun_prop
  have hgrad : AEMeasurable (bf.uncutGradientColumn k b) μ := by
    unfold ForcingBudget.uncutGradientColumn
    split_ifs with he
    · fun_prop
    · obtain ⟨hD, hG⟩ := hgradients he
      fin_cases b
      · exact aemeasurable_const
      · exact hD
      · exact hG
  unfold ForcingBudget.uncutVelocityColumn
  split_ifs <;> fun_prop

/-- The measurable table columns can be priced independently, keeping diagonal transport
together. Adding the residual and point prices within one allowance yields the precise uncut
nonlinear strain inequality. This conclusion uses, and does not certify, the joint allowance. -/
theorem uncut_strain_nonlinear_le_budget_of_columns (P : FrozenProfile) (residual : ResidualBudget)
    (bf : ForcingBudget) (budget : ScalarBudget) {k : Fin 4} (hk : 2 ≤ (k : ℕ))
    (hR : ∀ i, AEMeasurable (bf.transportRatio i) (volume.restrict quadrant))
    (hS : AEMeasurable (fun y ↦ bf.strainFreeRatio 0 y + bf.strainFreeRatio 1 y)
      (volume.restrict quadrant))
    (hgradients : strainComponent k ≠ 0 →
      AEMeasurable (bf.strainFreeGradient 0) (volume.restrict quadrant) ∧
      AEMeasurable (bf.strainFreeGradient 1) (volume.restrict quadrant))
    (price : Fin 3 → ℝ≥0∞) (residualPrice : ℝ≥0∞) :
    let b := (strainComponent k).castSucc
    let point := ENNReal.ofReal (strainEnergyScale k *
      (scalarScale 2 * energyThreshold + |P.poissonStrain|) * energyThreshold)
    (∀ i, (∫⁻ y in quadrant, ENNReal.ofReal (4 * energyThreshold / (π * strainWeight i y) *
      bf.uncutVelocityColumn k i y)) ≤ price i) →
    (∫⁻ y in quadrant, ENNReal.ofReal (4 / π * |strainKernel y| * ((residual.decay b y +
      bf.finiteRankNonlinear b y + bf.residualOperator b y) / decayWeight b y))) ≤ residualPrice →
    point + (residualPrice + ∑ i, price i) ≤ ENNReal.ofReal (budget.strainNonlinear k) →
    point + (∫⁻ y in quadrant, ENNReal.ofReal (strainNonlinearIntegrand residual bf k y)) ≤
      ENNReal.ofReal (budget.strainNonlinear k) := by
  intro b point hprice hres htotal
  apply le_trans _ htotal
  refine add_le_add le_rfl ?_
  refine (strainNonlinear_lintegral_le_of_uncut_columns residual bf hk _
    (fun i ↦ bf.aemeasurable_uncutColumn hk i hR hS hgradients) (fun _ _ _ ↦ le_rfl)).trans ?_
  exact add_le_add hres (Finset.sum_le_sum fun i _ ↦ hprice i)

end Boussinesq.BoundaryBlowup
