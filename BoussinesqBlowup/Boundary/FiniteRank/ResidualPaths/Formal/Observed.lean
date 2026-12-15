module

public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.Applications
import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.NumericalEdge
import BoussinesqBlowup.Boundary.Analysis.HolderGap
public import BoussinesqBlowup.Boundary.FiniteRank.CoefficientBounds
public import Upstream.PDEAtlas.Analysis.Evolution.StoppedAtoms

/-!
# A uniform residual price on a rectangle

## Motivation
How can an observed mode density lower the derivative-based price of a pair?

## The idea
Subtract the two weighted values before pricing a mode. Keep the initial and stopped
atoms, integrate the absolute edge density, and compare the two complete paths at the same time.

## Main results
* `enorm_residual_edge_le_prefix` (all): one edge uniformly over capped histories.
* `enorm_residual_edge_le_assembled` (all): the smaller of two proved upper bounds.
* `residualPair_le_of_certificates` (all): the common price on a relaxed history.
* `Budgets.residualPair_of_rectangle`, `Budgets.residualPair_of_separate` (all): two tests for it.

* `Budgets.residualPair_of_stopped_offsets` (all): a single direct-edge sign test.

## Relations
Uses `abs_offset_sub_residual_edge_le`, `ofReal_abs_le_stopped_price` and `edist_le_twoPathBound`.

## What stays open
The spatial caps must cover both legs at the same displacement. Other parts of the bootstrap
need a numerical enclosure of the assembled bracket, including its Poisson correction.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution

open MeasureTheory Set PDE.Analysis.Evolution
open scoped ENNReal

/-- The exact weighted edge costs only its initial and stopped atoms and the time integral of
the observed density. The normalized price is fixed before any coefficient history is chosen. -/
theorem enorm_residual_edge_le_prefix {P : FrozenProfile} {D : FiniteRankData}
    (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P)
    {a : D.Mode → ℝ → ℝ} {t q : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) {c : D.Mode → ℝ}
    (hc : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ q * c m) (j : Fin 3) (x z : ℝ^2) :
    let F := (P.localResidualOperator (residualOperator P D a t) (D.duhamelSum a t)).component j
    ‖F x * holderWeight j x - F z * holderWeight j z‖ₑ ≤
      ENNReal.ofReal q * ENNReal.ofReal (D.prefixEdgePrice P c t j x z) := by
  intro F
  let edge := fun H : PerturbationState ↦ H.component j x * holderWeight j x -
    H.component j z * holderWeight j z
  let init := fun m ↦ edge (D.solution m 0 - D.range P m)
  let jump := fun m ↦ edge (D.jump m)
  let mass := fun m ↦ ∫ s in 0..t,
    |edge (P.localEvolutionResidual (D.solution m) (D.solutionStream m) s)|
  let atom := fun m ↦ a m t * init m +
    if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) * jump m else 0
  have h : |edge (P.localResidualOperator (residualOperator P D a t) (D.duhamelSum a t))| ≤
      |∑ m, atom m| + ∑ m, q * c m * mass m := by
    have he := R.abs_offset_sub_residual_edge_le hP hreg hE ht ha hc j x z
      (holderWeight j x) (holderWeight j z) 0
    simpa only [edge, init, mass, jump, atom, FiniteRankData.duhamelSum, zero_sub, abs_neg] using he
  simp only [Real.eNorm_eq_ofReal_abs, FiniteRankData.prefixEdgePrice]
  exact ofReal_abs_le_stopped_price ht hq (fun m ↦ (hE.stoppingTime_pos m).le) hc init jump mass h

/-- Either the derivative and Poisson majorants or the cheaper of the two paths of observed
mode edges suffices. Both choices remain valid for the same scaled history. -/
theorem enorm_residual_edge_le_assembled {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P)
    {a : D.Mode → ℝ → ℝ} {t q : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (hc : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ q * (B.spaceTime.coefficient m * energyThreshold))
    (j : Fin 3) (x z : ℝ^2) :
    let F := (P.localResidualOperator (residualOperator P D a t) (D.duhamelSum a t)).component j
    let v := fun y ↦ F y * holderWeight j y
    ‖v x - v z‖ₑ ≤ ENNReal.ofReal q * B.residualPairBound P j x z →
    ‖v x - v z‖ₑ ≤ ENNReal.ofReal q * B.assembledResidualPairBound P j x z := by
  intro F v hold
  rw [Budgets.assembledResidualPairBound,
    mul_min_of_nonneg _ _ (show 0 ≤ ENNReal.ofReal q from zero_le)]
  refine le_min hold ?_
  let cost := fun (s : Ici (0 : ℝ)) u w ↦ ENNReal.ofReal
    (D.prefixEdgePrice P (fun m ↦ B.spaceTime.coefficient m * energyThreshold) s j u w)
  have leg (u w : ℝ^2) : edist (v u) (v w) ≤ ENNReal.ofReal q * cost ⟨t, ht⟩ u w := by
    rw [eDist_eq_eNorm_sub]; exact R.enorm_residual_edge_le_prefix hP hreg hE ht hq ha hc j u w
  rw [← eDist_eq_eNorm_sub]
  refine (PDE.Analysis.edist_le_twoPathBound (D := Set.univ) (fun u _ w _ ↦ leg u w)
    (x := x) (z := z) (p := !₂[z 0, x 1]) (q := !₂[x 0, z 1])
    trivial trivial trivial trivial).trans ?_
  exact mul_le_mul' le_rfl (le_iSup (fun s ↦ PDE.Analysis.twoPathBound (cost s) x z
    !₂[z 0, x 1] !₂[x 0, z 1]) ⟨t, ht⟩)

/-- A single normalized rectangle allowance controls the fixed profile and the actual residual.
Only the latter depends on the coefficient history; the same allowance scales by `q ≥ 1`. -/
theorem residualPair_le_of_price {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (hP : P.Spec) (R : D.SeparatedSolution) (hE : D.HasWeakEvolution P)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    {a : D.Mode → ℝ → ℝ} {t q : ℝ} (ht : 0 ≤ t) (hq : 1 ≤ q)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (hc : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ q * (B.spaceTime.coefficient m * energyThreshold))
    (j : Fin 3) {x z : ℝ^2}
    (hrow : B.PaysResidualPrice P j x z (B.holderResidualPair j x z)) :
    let edge := fun H : PerturbationState ↦ H.component j x * holderWeight j x -
      H.component j z * holderWeight j z
    let value := edge (P.localResidualOperator (residualOperator P D a t) (D.duhamelSum a t))
    let weight := (holderScale j : ℝ) * holderGap j (x - z)
    ‖value‖ₑ ≤ ENNReal.ofReal q * B.residualPairBound P j x z →
      weight * |edge (P.localResidual D.approx)| + weight * |value| ≤
        q * B.holderResidualPair j x z := by
  intro edge value weight hold
  have hp := R.enorm_residual_edge_le_assembled hP hreg hE ht
    (zero_le_one.trans hq) ha hc j x z hold
  change ‖value‖ₑ ≤ _ at hp
  rw [Real.eNorm_eq_ofReal_abs] at hp
  exact PDE.Analysis.weighted_fixed_add_scaled_le hq
    (mul_nonneg (holderScale_nonneg j) (holderGap_nonneg j _)) hp hrow.1 hrow.2

end Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution

namespace Boussinesq.BoundaryBlowup

open scoped ENNReal

/-- The two complete directional prices suffice for the common normalized allowance. Neither
the time nor the intermediate site may change between the two legs of one path. -/
theorem Budgets.residualPair_of_rectangle {D : FiniteRankData} (B : Budgets D) (P : FrozenProfile)
    (j : Fin 3) (x z : ℝ^2) (cap : ℝ≥0∞) :
    let profile := fun y ↦ (P.localResidual D.approx).component j y * holderWeight j y
    let weight := ENNReal.ofReal (holderScale j * holderGap j (x - z))
    let leg := fun t a b ↦ ENNReal.ofReal |profile a - profile b| + ENNReal.ofReal
      (D.prefixEdgePrice P (fun m ↦ B.spaceTime.coefficient m * energyThreshold) t j a b)
    let p := !₂[z 0, x 1]
    let q := !₂[x 0, z 1]
    (∀ t, 0 ≤ t → weight * min (leg t x p + leg t p z) (leg t x q + leg t q z) ≤ cap) →
      weight * (ENNReal.ofReal |profile x - profile z| + B.assembledResidualPairBound P j x z) ≤
        cap := by
  intro profile weight leg p q hrect
  let price := fun (t : Set.Ici (0 : ℝ)) a b ↦ ENNReal.ofReal
    (D.prefixEdgePrice P (fun m ↦ B.spaceTime.coefficient m * energyThreshold) t j a b)
  let _ : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, Set.mem_Ici.mpr le_rfl⟩⟩
  simpa only [Budgets.assembledResidualPairBound, eDist_eq_eNorm_sub, Real.eNorm_eq_ofReal_abs]
    using PDE.Analysis.weighted_add_min_iSup_twoPathBound_le profile price x z p q weight
      (B.residualPairBound P j x z) cap (fun t ↦ by
        simpa only [eDist_eq_eNorm_sub, Real.eNorm_eq_ofReal_abs] using hrect t t.property)

/-- The former separate allowances still give the new row with their sum. No positive lower
bound on the Hölder weight is needed. -/
theorem Budgets.residualPair_of_separate {D : FiniteRankData} (B : Budgets D) (P : FrozenProfile)
    (j : Fin 3) (x z : ℝ^2) (profileCost evolvingCost : ℝ≥0∞) :
    let profile := fun y ↦ (P.localResidual D.approx).component j y * holderWeight j y
    let weight := ENNReal.ofReal (holderScale j * holderGap j (x - z))
    weight * ENNReal.ofReal |profile x - profile z| ≤ profileCost →
    weight * B.residualPairBound P j x z ≤ evolvingCost →
    weight * (ENNReal.ofReal |profile x - profile z| + B.assembledResidualPairBound P j x z) ≤
      profileCost + evolvingCost := by
  intro profile weight hprofile hevolving
  rw [mul_add]
  exact add_le_add hprofile ((mul_le_mul' le_rfl (min_le_left ..)).trans hevolving)

open MeasureTheory Set PDE.Analysis.Evolution in
/-- A joint signed test of the exact stopped response on this pair supplies the entire residual
allowance. The scalar test histories are independently bounded, not selected by a bootstrap. -/
theorem Budgets.residualPair_of_stopped_offsets {D : FiniteRankData} (B : Budgets D)
    {P : FrozenProfile} (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P) {j : Fin 3} (x z : ℝ^2) (cap : ℝ)
    (hc : ∀ m, 0 ≤ B.spaceTime.coefficient m) :
    let edge := fun H : PerturbationState ↦ H.component j x * holderWeight j x -
      H.component j z * holderWeight j z
    let w := (holderScale j : ℝ) * holderGap j (x - z)
    let c := fun m ↦ B.spaceTime.coefficient m * energyThreshold
    let F := edge (P.localResidual D.approx)
    let I := fun m ↦ edge (D.solution m 0 - D.range P m)
    let J := fun m ↦ edge (D.jump m)
    let G := fun m s ↦ edge (P.localEvolutionResidual (D.solution m) (D.solutionStream m) s)
    (∀ t, 0 ≤ t → (∀ m, D.stoppingTime m ≤ t) → ∀ a : D.Mode → ℝ → ℝ,
      (∀ m, Continuous (a m)) → (∀ m s, |a m s| ≤ c m) → w * |F - ∑ m, (a m t * I m +
        (if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) * J m else 0) +
        (∫ s in 0..t, a m s * G m (t - s)))| ≤ cap) →
    ENNReal.ofReal w * (ENNReal.ofReal |F| + B.assembledResidualPairBound P j x z) ≤
      ENNReal.ofReal cap ∧ 0 ≤ cap := by
  intro edge w c F I J G h
  have hi (m t) (ht : 0 ≤ t) : IntervalIntegrable (G m) volume 0 t :=
    ((R.intervalIntegrable_localEvolutionResidual_component hP hreg hE ht m j x).mul_const
      (holderWeight j x)).sub ((R.intervalIntegrable_localEvolutionResidual_component hP hreg hE ht
        m j z).mul_const (holderWeight j z))
  have hw : 0 ≤ w := mul_nonneg (holderScale_nonneg j) (holderGap_nonneg j _)
  have hcn (m) : 0 ≤ c m := mul_nonneg (hc m) energyThreshold_nonneg
  have hrow (t : ℝ) (ht : 0 ≤ t) : w * (|F| + D.prefixEdgePrice P c t j x z) ≤ cap :=
    weighted_prefix_le_of_stopped_offsets hcn hE.stoppingTime_pos hi F w cap hw h t ht
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 ≤ D.prefixEdgePrice P c t j x z :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (hcn m) (add_nonneg
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (intervalIntegral.integral_nonneg ht
        fun _ _ ↦ abs_nonneg _))
  refine ⟨?_, (mul_nonneg hw (add_nonneg (abs_nonneg _) (hp 0 le_rfl))).trans (hrow 0 le_rfl)⟩
  let _ : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, mem_Ici.mpr le_rfl⟩⟩
  unfold Budgets.assembledResidualPairBound
  refine (mul_le_mul' le_rfl (add_le_add le_rfl (min_le_right ..))).trans ?_
  rw [ENNReal.add_iSup, ENNReal.mul_iSup]
  refine iSup_le fun t ↦ (mul_le_mul' le_rfl (add_le_add le_rfl (min_le_left ..))).trans ?_
  simpa only [ENNReal.ofReal_mul hw, ENNReal.ofReal_add (abs_nonneg F) (hp t t.property)] using
    ENNReal.ofReal_le_ofReal (hrow t t.property)

/-- A uniform cap on the actual assembled profile-minus-residual edge of continuous histories
gives the numerical row. The signed terms are assembled before taking the absolute value. -/
theorem Budgets.residualPair_of_continuous_edge {D : FiniteRankData} (B : Budgets D)
    {P : FrozenProfile} (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P) {j : Fin 3} (x z : ℝ^2) (cap : ℝ)
    (hc : ∀ m, 0 ≤ B.spaceTime.coefficient m) :
    let edge := fun H : PerturbationState ↦ H.component j x * holderWeight j x -
      H.component j z * holderWeight j z
    let w := (holderScale j : ℝ) * holderGap j (x - z)
    (∀ t, 0 ≤ t → (∀ m, D.stoppingTime m ≤ t) → ∀ a : D.Mode → ℝ → ℝ,
      (∀ m, Continuous (a m)) → (∀ m s, |a m s| ≤ B.spaceTime.coefficient m * energyThreshold) →
      w * |edge (P.localResidual D.approx) - edge (P.localResidualOperator
        (residualOperator P D a t) (D.duhamelSum a t))| ≤ cap) →
    ENNReal.ofReal w * (ENNReal.ofReal |edge (P.localResidual D.approx)| +
      B.assembledResidualPairBound P j x z) ≤ ENNReal.ofReal cap ∧ 0 ≤ cap := by
  intro edge w h
  apply B.residualPair_of_stopped_offsets hP R hreg hE x z cap hc
  intro t ht hstop a ha hab
  have he := R.residual_samples_eq_stopped hP hreg hE ht (fun m ↦ (ha m).continuousOn) j ![x, z]
    ![holderWeight j x, -holderWeight j z]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_neg, ← sub_eq_add_neg] at he
  have hp := h t ht hstop a ha hab
  dsimp only [edge, FiniteRankData.duhamelSum] at hp
  rw [he, ← Finset.sum_add_distrib] at hp
  exact hp

/-- The rectangular estimate (5.42) on the assembled weighted field implies its normalized
edge test. Each corner is tested on the same history and with the original displacement. -/
theorem Budgets.testsResidualEdge_of_rectangle {D : FiniteRankData} (B : Budgets D)
    (P : FrozenProfile) (j : Fin 3) (x z : ℝ^2) (cap : ℝ)
    {response : (D.Mode → ℝ → ℝ) → ℝ → PerturbationState}
    (h : ∀ t, 0 ≤ t → (∀ m, D.stoppingTime m ≤ t) → ∀ a : D.Mode → ℝ → ℝ,
      (∀ m, Continuous (a m)) → (∀ m s, |a m s| ≤ B.spaceTime.coefficient m * energyThreshold) →
      let f y := ((P.localResidual D.approx).component j y - (response a t).component j y) *
        holderWeight j y
      let path p := |f x - f p| + |f p - f z|
      (holderScale j : ℝ) * holderGap j (x - z) *
        min (path !₂[z 0, x 1]) (path !₂[x 0, z 1]) ≤ cap) :
    B.TestsResidualEdge P j x z cap response := by
  intro t ht hs a ha hc
  specialize h t ht hs a ha hc
  let f y := ((P.localResidual D.approx).component j y - (response a t).component j y) *
        holderWeight j y
  have leg p : |f x - f z| ≤ |f x - f p| + |f p - f z| := abs_sub_le ..
  have hh := (mul_le_mul_of_nonneg_left (le_min (leg !₂[z 0, x 1]) (leg !₂[x 0, z 1]))
    (mul_nonneg (holderScale_nonneg j) (holderGap_nonneg j (x - z)))).trans h
  have he : ((P.localResidual D.approx).component j x * holderWeight j x -
      (P.localResidual D.approx).component j z * holderWeight j z) -
      ((response a t).component j x *
        holderWeight j x - (response a t).component j z * holderWeight j z) = f x - f z := by
    dsimp [f]; ring
  rw [he]
  exact hh

end Boussinesq.BoundaryBlowup
