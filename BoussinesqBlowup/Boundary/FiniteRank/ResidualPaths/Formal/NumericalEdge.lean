module

public import BoussinesqBlowup.Boundary.Interfaces.Bundle
public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.Edge
public import Upstream.PDEAtlas.Analysis.Evolution.StoppedAtoms
public import BoussinesqBlowup.Boundary.Stability.ModeErrors

/-!
# Keeping the assembled Poisson remainder in a stopped edge

## Motivation
Which signed correction converts the edge of the tabulated density to the physical edge?

## The idea
At both sites the exact residual is the sum of the numerical brackets minus the velocity
remainder of one assembled Poisson error. Subtract these identities before taking a modulus.

## Main results
* `FiniteRankData.numericalBracket_edge` (all): the signed conversion for any prefix and weights.
* `Budgets.testsResidualEdge_iff_numerical` (all): equivalent tests at the same cap.
* `Budgets.testsResidualEdge_of_numericalPrice` (all): one Poisson price suffices for the history.

## Relations
Uses `FiniteRankData.SeparatedSolution.localResidualOperator_residualOperator_eq_sub`.
The second result gives the input `Budgets.TestsResidualEdge` for the rectangular comparison.

## What stays open
The cell prices must cover the numerical density and the assembled correction on one history.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set

/-- Take the signed difference of the numerical bracket identity on the same history.
The initial and stopping atoms occur in the brackets, not in the velocity correction. -/
theorem FiniteRankData.numericalBracket_edge {P : FrozenProfile} {D : FiniteRankData}
    (hP : P.Spec) (sep : D.HasSeparatedModes) (loc : LocalEvolutionSpec P D)
    (evol : D.HasWeakEvolution P) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (wx wz : ℝ) :
    let edge (field : PerturbationState) := field.component j x * wx - field.component j z * wz
    edge (P.localResidualOperator (residualOperator P D a t) (D.duhamelSum a t)) =
      edge (∑ m, D.localResidualTerm P a (P.numericalResidual D) m t) -
        edge (velocityTerm (D.approx.remainder (D.modeErrorSum a t) (D.modeErrorSumStream a t))
          0 P.state) := by
  obtain ⟨rep, fields, -, -, streams, regular, numerical⟩ := sep.exists_numericalSeparated
  have obs (y : ℝ^2) (hy : y ∈ quadrant) := rep.localResidualOperator_residualOperator_eq_sub
    hP loc fields regular streams numerical evol ht ha j hy
  dsimp only [FiniteRankData.duhamelSum]
  rw [obs x hx, obs z hz]; ring

/-- Testing the stopped numerical brackets minus their common Poisson correction is exactly
the old test of the exact-stream response. The margin and the admissible histories do not change. -/
theorem Budgets.testsResidualEdge_iff_numerical {P : FrozenProfile} {D : FiniteRankData}
    (B : Budgets D) (hP : P.Spec) (sep : D.HasSeparatedModes) (loc : LocalEvolutionSpec P D)
    (evol : D.HasWeakEvolution P) (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant)
    (hz : z ∈ quadrant) (cap : ℝ) : B.TestsResidualEdge P j x z cap ↔
      B.TestsResidualEdge P j x z cap (D.tabulatedResidual P) := by
  unfold TestsResidualEdge
  apply forall_congr'; intro t
  apply forall_congr'; intro ht
  apply forall_congr'; intro _
  apply forall_congr'; intro a
  apply forall_congr'; intro ha
  apply forall_congr'; intro _
  have obs := FiniteRankData.numericalBracket_edge hP sep loc evol ht
    (fun m ↦ (ha m).continuousOn) j hx hz (holderWeight j x) (holderWeight j z)
  dsimp only at obs ⊢
  rw [obs]
  simp only [FiniteRankData.tabulatedResidual, PerturbationState.sub_component, Pi.sub_apply]
  ring_nf

/-- A receipt may retain the signed frozen-minus-numerical edge and pay for the velocity
remainder once. The cap must cover both at the same observations, including the original gap. -/
theorem Budgets.testsResidualEdge_of_numericalPrice {P : FrozenProfile} {D : FiniteRankData}
    (B : Budgets D) (sep : D.HasSeparatedModes) (space : SpaceTimeSpec P D B.spaceTime)
    (loc : LocalEvolutionBounds P D B.localEvolution)
    (vel : VelocityCertificates D.approx B.velocity)
    (ctrl : B.localEvolution.modeErrorControl B.velocity.gamma
      (fun m ↦ B.spaceTime.coefficient m * energyThreshold) ≤
        ENNReal.ofReal B.localEvolution.modeErrorBound)
    (nonneg : 0 ≤ B.localEvolution.modeErrorBound) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (cap : ℝ) :
    let edge (field : PerturbationState) := field.component j x * holderWeight j x -
      field.component j z * holderWeight j z
    let scale := (holderScale j : ℝ) * holderGap j (x - z)
    (∀ t, 0 ≤ t → (∀ m, D.stoppingTime m ≤ t) → ∀ a : D.Mode → ℝ → ℝ,
      (∀ m, Continuous (a m)) → (∀ m s, |a m s| ≤ B.spaceTime.coefficient m * energyThreshold) →
      scale * (|edge (P.localResidual D.approx) -
        edge (∑ m, D.localResidualTerm P a (P.numericalResidual D) m t)| +
        P.remainderHolderBound D.approx B.velocity 2 j x z B.localEvolution.modeErrorBound) ≤ cap) →
      B.TestsResidualEdge P j x z cap (D.tabulatedResidual P) := by
  intro edge scale price t ht stops a ha hc
  obtain ⟨rep, fields, -, -, streams, regular, numerical⟩ := sep.exists_numericalSeparated
  have corr := rep.abs_velocityTerm_modeErrorSum_mul_sub_le space loc vel fields regular streams
    numerical ht (fun m s _ ↦ hc m s) (fun m ↦ (ha m).continuousOn) nonneg ctrl j hx hz
  let sum := ∑ m, D.localResidualTerm P a (P.numericalResidual D) m t
  let remainder := velocityTerm (D.approx.remainder (D.modeErrorSum a t) (D.modeErrorSumStream a t))
    0 P.state
  change |edge remainder| ≤ _ at corr
  change scale * |edge (P.localResidual D.approx) - edge (sum - remainder)| ≤ cap
  have signed : edge (P.localResidual D.approx) - edge (sum - remainder) =
      edge (P.localResidual D.approx) - edge sum + edge remainder := by
    simp only [edge, PerturbationState.sub_component, Pi.sub_apply]; ring
  rw [signed]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl corr))
    (mul_nonneg (holderScale_nonneg j) (holderGap_nonneg j _))).trans (price t ht stops a ha hc)

/-- An offset and the prefix price of any integrable density bound the physical edge of its
stopped sum. Neither the endpoint atoms nor the density use independent histories. -/
theorem FiniteRankData.abs_offset_sub_stoppedEdge_le_prefix {P : FrozenProfile} {D : FiniteRankData}
    (flow : D.Mode → ℝ → PerturbationState) {t : ℝ} (ht : 0 ≤ t)
    (stops : ∀ m, 0 ≤ D.stoppingTime m) {a : D.Mode → ℝ → ℝ}
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) {c : D.Mode → ℝ}
    (hc : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ c m) (j : Fin 3) (x z : ℝ^2) (offset : ℝ)
    (hi : ∀ m, ∀ y ∈ ({x, z} : Set (ℝ^2)),
      IntervalIntegrable (fun s ↦ (flow m s).component j y) MeasureTheory.volume 0 t) :
    let edge (state : PerturbationState) := state.component j x * holderWeight j x -
      state.component j z * holderWeight j z
    |offset - edge (∑ m, D.localResidualTerm P a flow m t)| ≤
      |offset| + D.prefixEdgePrice P c t j x z flow := by
  intro edge
  let first m := edge (D.solution m 0 - D.range P m)
  let last m := edge (D.jump m)
  let atom m := a m t * first m + if D.stoppingTime m ≤ t then
    a m (t - D.stoppingTime m) * last m else 0
  let mass m := ∫ s in 0..t, |edge (flow m s)|
  have sites (i : Fin 2) : ![x, z] i ∈ ({x, z} : Set (ℝ^2)) := by fin_cases i <;> simp
  have pair : |offset - edge (∑ m, D.localResidualTerm P a flow m t)| ≤
      |offset - ∑ m, atom m| + ∑ m, c m * mass m := by
    simpa [edge, atom, mass, first, last, Fin.sum_univ_two, sub_eq_add_neg] using
      abs_offset_sub_stoppedSum_samples_le (D := D) (P := P) flow ht ha hc j ![x, z]
        ![holderWeight j x, -holderWeight j z] offset (fun m i ↦ hi m _ (sites i))
  have atoms : |∑ m, atom m| ≤ ∑ m, c m * (|first m| + |last m|) :=
    PDE.Analysis.Evolution.abs_stopped_atom_sum_le ht stops hc
  refine pair.trans ((add_le_add ((abs_sub offset _).trans (add_le_add le_rfl atoms))
    le_rfl).trans ?_)
  simp only [prefixEdgePrice, mul_add, Finset.sum_add_distrib, first, last, mass, edge, add_assoc,
    le_refl]

/-- At open quadrant sites the separated numerical density supplies its own integrability.
A uniform common-cell prefix price and one assembled Poisson price suffice for the H4 test. -/
theorem Budgets.testsResidualEdge_of_numericalPrefix {P : FrozenProfile} {D : FiniteRankData}
    (B : Budgets D) (sep : D.HasSeparatedModes)
    {damping : ℝ} (space : SpaceTimeCertificates P D damping B.spaceTime)
    (loc : LocalEvolutionCertificates P D B.localEvolution)
    (vel : VelocityCertificates D.approx B.velocity)
    (ctrl : B.localEvolution.modeErrorControl B.velocity.gamma
      (fun m ↦ B.spaceTime.coefficient m * energyThreshold) ≤
        ENNReal.ofReal B.localEvolution.modeErrorBound)
    (nonneg : 0 ≤ B.localEvolution.modeErrorBound) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (cap : ℝ) :
    let fixed := (P.localResidual D.approx).component j x * holderWeight j x -
      (P.localResidual D.approx).component j z * holderWeight j z
    let scale := (holderScale j : ℝ) * holderGap j (x - z)
    (∀ t, 0 ≤ t → (∀ m, D.stoppingTime m ≤ t) → scale * (|fixed| +
      D.prefixEdgePrice P (fun m ↦ B.spaceTime.coefficient m * energyThreshold) t j x z
        (P.numericalResidual D) +
      P.remainderHolderBound D.approx B.velocity 2 j x z B.localEvolution.modeErrorBound) ≤ cap) →
      B.TestsResidualEdge P j x z cap (D.tabulatedResidual P) := by
  intro fixed scale price
  apply B.testsResidualEdge_of_numericalPrice sep space.toSpaceTimeSpec loc.toLocalEvolutionBounds
    vel ctrl nonneg j hx hz cap
  intro t ht stops a ha hc
  have hi m y (hy : y ∈ quadrant) := (intervalIntegrable_mul_of_isSeparatedAt
    (loc.separated m j y hy) (a := fun _ ↦ 1) ht continuousOn_const).comp_sub_left t
  have pair := FiniteRankData.abs_offset_sub_stoppedEdge_le_prefix (P := P) (D := D)
    (P.numericalResidual D) ht
    (fun m ↦ (space.stoppingTime_pos m).le) (fun m ↦ (ha m).continuousOn)
    (fun m s _ ↦ hc m s) j x z fixed (fun m y hy ↦ by
      have inQuad : y ∈ quadrant := by
        rcases Set.mem_insert_iff.mp hy with first | last
        · exact first.symm ▸ hx
        · exact (Set.mem_singleton_iff.mp last).symm ▸ hz
      simpa using (hi m y inQuad).symm)
  exact (mul_le_mul_of_nonneg_left (add_le_add pair le_rfl)
    (mul_nonneg (holderScale_nonneg j) (holderGap_nonneg j _))).trans (price t ht stops)

end Boussinesq.BoundaryBlowup
