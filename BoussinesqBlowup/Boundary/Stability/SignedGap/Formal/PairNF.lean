module

public import BoussinesqBlowup.Boundary.Stability.FiniteRankStability

/-!
# The independent residual price in a directional forcing row

## Motivation
Which part of the residual price in (D.16) is divided by the bootstrap energy?

## The idea
The frozen residual carries no factor of the energy. For the other term, apply the
observed mode-edge estimate to coefficients bounded by the energy times their caps.
The horizontal square root absorbs the exact gap; no conversion of the gap parameters is needed.

## Main results
* `holderResidual_pairPrice_of_edges` (all): combine the two physical edge bounds directly.
* `SplitHistory.residual_pairPrice_le` (all): the frozen and stopped-mode prices at one time.

## Relations
Uses `FiniteRankData.SeparatedSolution.enorm_residual_edge_le_prefix` and
`anisotropicWeight_mul_sqrt_le_one` for the independent residual in the signed forcing row.

## What stays open
Comparison of the two exact weighted prices with the exterior cell and correction tables.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open scoped ENNReal

/-- Direct physical edge prices suffice: the frozen error is divided by the lower energy endpoint,
whereas the evolution error already carries one power of the energy. -/
theorem holderResidual_pairPrice_of_edges (j : Fin 3) (x z : ℝ^2)
    (fixed response : ℝ^2 → ℝ) {raw modes energy lower : ℝ}
    (hr : 0 ≤ raw) (hm : 0 ≤ modes) (hl : 0 < lower) (hle : lower ≤ energy) :
    let w := holderWeight j
    let d := √|(x - z) 0|
    |fixed x * w x - fixed z * w z| ≤ raw * d →
    |response x * w x - response z * w z| ≤ energy * (modes * d) →
    (holderScale j : ℝ) * |((fixed x - response x) * w x - (fixed z - response z) * w z) *
      holderGap j (x - z)| ≤ (holderScale j : ℝ) * (raw / lower + modes) * energy := by
  intro w d hfixed hresp
  let gap := holderGap j (x - z)
  have hg : 0 ≤ gap := holderGap_nonneg _ _
  have he : 0 < energy := hl.trans_le hle
  have combined : |(fixed x - response x) * w x - (fixed z - response z) * w z| ≤
      (raw + energy * modes) * d := by
    rw [show (fixed x - response x) * w x - (fixed z - response z) * w z =
      (fixed x * w x - fixed z * w z) - (response x * w x - response z * w z) by ring]
    exact (abs_sub _ _).trans ((add_le_add hfixed hresp).trans_eq (by ring))
  have cancel : d * gap ≤ 1 := by
    rw [mul_comm]; exact anisotropicWeight_mul_sqrt_le_one (holderGapCoeff_pos j) _
  have pay : raw ≤ raw / lower * energy := by
    calc raw = raw / lower * lower := (div_mul_cancel₀ _ hl.ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_left hle (div_nonneg hr hl.le)
  rw [abs_mul, abs_of_nonneg hg, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (holderScale_nonneg j)
  calc _ ≤ (raw + energy * modes) * d * gap := mul_le_mul_of_nonneg_right combined hg
       _ ≤ raw + energy * modes := by
         rw [mul_assoc]; exact mul_le_of_le_one_right (by positivity) cancel
       _ ≤ _ := by linarith only [pay]


/-- The mode-edge bill gains the energy used to bound the history, even before the final stop.
Only the frozen directional error is divided by the lower endpoint of the energy interval. -/
theorem SplitHistory.residual_pairPrice_le {P : FrozenProfile} {D : FiniteRankData}
    (history : SplitHistory P D) (hP : P.Spec) (rep : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((rep.field m k).component j) {p | 0 ≤ p 1})
    (evolution : D.HasWeakEvolution P) {time : ℝ} (ht : 0 ≤ time)
    (hc : ∀ m, ContinuousOn (history.coefficient m) (Set.Icc 0 time))
    (cap : D.Mode → ℝ) (hcap : ∀ m, ∀ s ∈ Set.Icc 0 time,
      |history.coefficient m s| ≤ (energyThreshold : ℝ) * cap m)
    (j : Fin 3) (x z : ℝ^2) {raw modes lower : ℝ} (hr : 0 ≤ raw) (hm : 0 ≤ modes)
    (hl : 0 < lower) (hle : lower ≤ (energyThreshold : ℝ)) :
    let fixed := (P.localResidual D.approx).component j
    let response := (P.localResidualOperator (history.residual time)
      (history.finiteRankPart time)).component j
    let w := holderWeight j
    let d := √|(x - z) 0|
    |fixed x * w x - fixed z * w z| ≤ raw * d →
    D.prefixEdgePrice P cap time j x z ≤ modes * d →
    (holderScale j : ℝ) * |((fixed x - response x) * w x - (fixed z - response z) * w z) *
      holderGap j (x - z)| ≤ (holderScale j : ℝ) * (raw / lower + modes) * energyThreshold := by
  intro fixed response w d hfixed hmode
  let energy := (energyThreshold : ℝ)
  have he : 0 < energy := energyThreshold_pos
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have obs := rep.enorm_residual_edge_le_prefix hP hreg evolution ht he.le hc hcap j x z
  change ‖response x * w x - response z * w z‖ₑ ≤ _ at obs
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul he.le] at obs
  have bound := obs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmode he.le))
  have hresp := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg he.le (mul_nonneg hm hd))).1 bound
  exact holderResidual_pairPrice_of_edges j x z fixed response hr hm hl hle hfixed hresp

end Boussinesq.BoundaryBlowup
