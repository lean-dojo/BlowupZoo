module

public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.Observed
public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.DirectionBin

/-!
# The stopped residual at a common cell corner

## Motivation
Which history-independent estimates suffice for the physical edge in (D.14a)?

## The idea
For each leg add the fixed profile edge to the stopped atoms and integrated densities of
the modes. Bound the two paths on the same history before taking their smaller cost.

## Main results
* `Budgets.testsResidualEdge_of_directionBin` (all): assembly from four physical leg bounds.
* `Budgets.testsResidualEdge_of_prefix_bin` (all): assembly from the stopped mode prices.

## Relations
Uses `FiniteRankData.SeparatedSolution.enorm_residual_edge_le_prefix` and
`anisotropicWeight_sqrt_price_le_bin` to construct `Budgets.TestsResidualEdge`.

## What stays open
Comparing the directional quadratures and the exact stopped prefixes on the mesh.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- The two paths of a direction bin price the assembled residual edge at a stopped history.
Use both increments on the same corner before taking the smaller of the two prices. -/
theorem Budgets.testsResidualEdge_of_directionBin {D : FiniteRankData} (B : Budgets D)
    (P : FrozenProfile) (j : Fin 3) (x z : ℝ^2) {scale cap : ℝ}
    {lower direction upper : ℝ^2} (hs : 0 < scale) (hd : x - z = scale • direction)
    (hne : lower ≠ 0) (hl : ∀ i, |lower i| ≤ |direction i|)
    (hu : ∀ i, |direction i| ≤ |upper i|) (price : Fin 2 → Fin 2 → ℝ)
    (hp : ∀ path axis, 0 ≤ price path axis)
    (hcost : (holderScale j : ℝ) * holderGap j lower * min
      (price 0 0 * √|upper 0| + price 0 1 * √|upper 1|)
      (price 1 0 * √|upper 0| + price 1 1 * √|upper 1|) ≤ cap)
    {response : (D.Mode → ℝ → ℝ) → ℝ → PerturbationState}
    (hleg : ∀ t, 0 ≤ t → (∀ mode, D.stoppingTime mode ≤ t) → ∀ a : D.Mode → ℝ → ℝ,
      (∀ mode, Continuous (a mode)) →
      (∀ mode time, |a mode time| ≤ B.spaceTime.coefficient mode * energyThreshold) →
      let field y := ((P.localResidual D.approx).component j y - (response a t).component j y) *
        holderWeight j y
      let p := !₂[z 0, x 1]
      let q := !₂[x 0, z 1]
      |field x - field p| ≤ price 0 0 * √|(x - z) 0| ∧
      |field p - field z| ≤ price 0 1 * √|(x - z) 1| ∧
      |field x - field q| ≤ price 1 1 * √|(x - z) 1| ∧
      |field q - field z| ≤ price 1 0 * √|(x - z) 0|) :
    B.TestsResidualEdge P j x z cap response := by
  apply B.testsResidualEdge_of_rectangle
  intro t ht hstop a ha hc field path
  obtain ⟨hxp, hpz, hxq, hqz⟩ := hleg t ht hstop a ha hc
  have bin (index : Fin 2) : holderGap j (x - z) *
      (price index 0 * √|(x - z) 0| + price index 1 * √|(x - z) 1|) ≤ holderGap j lower *
      (price index 0 * √|upper 0| + price index 1 * √|upper 1|) := by
    rw [hd]
    exact anisotropicWeight_sqrt_price_le_bin (holderGapCoeff_pos j) hs
      (hp index 0) (hp index 1) hne hl hu
  apply le_trans _ hcost
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (holderScale_nonneg j)
  rw [mul_min_of_nonneg _ _ (holderGap_nonneg j _), mul_min_of_nonneg _ _ (holderGap_nonneg j _)]
  apply min_le_min
  · exact (mul_le_mul_of_nonneg_left (add_le_add hxp hpz) (holderGap_nonneg j _)).trans (bin 0)
  · exact (mul_le_mul_of_nonneg_left ((add_le_add hxq hqz).trans_eq (add_comm ..))
      (holderGap_nonneg j _)).trans (bin 1)

open scoped ENNReal in
/-- Price each leg before the coefficient history is chosen: only the fixed edge and the
stopped atoms and absolute edge densities of the modes enter this rectangle test. -/
theorem Budgets.testsResidualEdge_of_prefix_bin {D : FiniteRankData} (B : Budgets D)
    {P : FrozenProfile} (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P) (j : Fin 3) (x z : ℝ^2) {scale cap : ℝ}
    {lower direction upper : ℝ^2} (hs : 0 < scale) (hd : x - z = scale • direction)
    (hne : lower ≠ 0) (hl : ∀ i, |lower i| ≤ |direction i|)
    (hu : ∀ i, |direction i| ≤ |upper i|) (price : Fin 2 → Fin 2 → ℝ)
    (hp : ∀ path axis, 0 ≤ price path axis)
    (hcost : (holderScale j : ℝ) * holderGap j lower * min
      (price 0 0 * √|upper 0| + price 0 1 * √|upper 1|)
      (price 1 0 * √|upper 0| + price 1 1 * √|upper 1|) ≤ cap)
    (hcell : ∀ t, 0 ≤ t → (∀ mode, D.stoppingTime mode ≤ t) →
      let fixed y := (P.localResidual D.approx).component j y * holderWeight j y
      let cost u v := ENNReal.ofReal |fixed u - fixed v| + ENNReal.ofReal
        (D.prefixEdgePrice P (fun mode ↦ B.spaceTime.coefficient mode * energyThreshold) t j u v)
      let p := !₂[z 0, x 1]
      let q := !₂[x 0, z 1]
      cost x p ≤ ENNReal.ofReal (price 0 0 * √|(x - z) 0|) ∧
      cost p z ≤ ENNReal.ofReal (price 0 1 * √|(x - z) 1|) ∧
      cost x q ≤ ENNReal.ofReal (price 1 1 * √|(x - z) 1|) ∧
      cost q z ≤ ENNReal.ofReal (price 1 0 * √|(x - z) 0|)) : B.TestsResidualEdge P j x z cap := by
  apply B.testsResidualEdge_of_directionBin P j x z hs hd hne hl hu price hp hcost
  intro t ht hstop a ha hc
  let fixed y := (P.localResidual D.approx).component j y * holderWeight j y
  let obs y := (P.localResidualOperator (residualOperator P D a t)
    (D.duhamelSum a t)).component j y * holderWeight j y
  let field y := ((P.localResidual D.approx).component j y - (P.localResidualOperator
    (residualOperator P D a t) (D.duhamelSum a t)).component j y) * holderWeight j y
  have leg (u v : ℝ^2) (index axis : Fin 2)
      (h : ENNReal.ofReal |fixed u - fixed v| + ENNReal.ofReal
        (D.prefixEdgePrice P (fun m ↦ B.spaceTime.coefficient m * energyThreshold) t j u v) ≤
        ENNReal.ofReal (price index axis * √|(x - z) axis|)) :
      |field u - field v| ≤ price index axis * √|(x - z) axis| := by
    have he := R.enorm_residual_edge_le_prefix hP hreg hE ht (zero_le_one : (0 : ℝ) ≤ 1)
      (fun m ↦ (ha m).continuousOn) (c := fun m ↦ B.spaceTime.coefficient m * energyThreshold)
      (fun m s _ ↦ by simpa using hc m s) j u v
    change ‖obs u - obs v‖ₑ ≤ _ at he
    simp only [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_one, one_mul] at he
    have hsum := (add_le_add_right he (ENNReal.ofReal |fixed u - fixed v|)).trans h
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at hsum
    have heq : field u - field v = (fixed u - fixed v) - (obs u - obs v) := by
      dsimp [field, fixed, obs]; ring
    rw [heq]
    exact (abs_sub _ _).trans ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hp index axis)
      (Real.sqrt_nonneg _))).1 hsum)
  obtain ⟨hxp, hpz, hxq, hqz⟩ := hcell t ht hstop
  exact ⟨leg _ _ 0 0 hxp, leg _ _ 0 1 hpz, leg _ _ 1 1 hxq, leg _ _ 1 0 hqz⟩

end Boussinesq.BoundaryBlowup
