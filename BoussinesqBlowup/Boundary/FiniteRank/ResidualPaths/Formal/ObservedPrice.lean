module

public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.IntegrableTail
public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.NumericalEdge
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Bounded prices for finite observations of the stopped physical residual

## Motivation
Can the price of a fixed observation diverge as the end time of the test tends to infinity?

## The idea
Keep the finite initial and stopping atoms. Extend the absolute density integral to the whole
positive time axis, using its absolute integrability at each of the finitely many sites.

## Main results
* `SpaceTimeSpec.abs_sub_residual_samples_le_mass` (family): one cap for every prefix and history.
* `SpaceTimeSpec.residual_samples_test_iff` (family): the late continuous tests give that price.

## Relations
Uses `SpaceTimeSpec.integrableOn_localEvolutionResidual` and `abs_offset_sub_residual_samples_le`.

## What stays open
The exact cap is not an enclosure by the archived numerical margin.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter Topology

/-- The time and coefficient history can vary without making a fixed finite observation
unbounded. The coarse atom and density costs certify existence, not the price charged. -/
theorem SpaceTimeSpec.abs_sub_residual_samples_le_mass {D : FiniteRankData} {P : FrozenProfile}
    {budget : SpaceTimeBudget D} (hs : SpaceTimeSpec P D budget) (hP : P.Spec)
    (rep : D.SeparatedSolution)
    (reg : ∀ m k i, ContDiffOn ℝ 3 ((rep.field m k).component i) {y | 0 ≤ y 1})
    (weak : D.HasWeakEvolution P) (hω : P.jetRateOmega < 0) (hθ : P.jetRateTheta < 0)
    (c : D.Mode → ℝ) (j : Fin 3) {ι : Type*} [Fintype ι] (site : ι → ℝ^2) (weight : ι → ℝ)
    (offset : ℝ) {t : ℝ} (ht : 0 ≤ t) {a : D.Mode → ℝ → ℝ}
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) (hc : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ c m) :
    let obs (W : PerturbationState) := ∑ i, W.component j (site i) * weight i
    |offset - obs (P.localResidualOperator (residualOperator P D a t) (D.duhamelSum a t))| ≤
      |offset| + D.residualObservationMass P c obs := by
  classical
  intro obs
  let first m := obs (D.solution m 0 - D.range P m)
  let jump m := obs (D.jump m)
  let density m s := obs (P.localEvolutionResidual (D.solution m) (D.solutionStream m) s)
  let mass m := ∫ s in Ioi (0 : ℝ), |density m s|
  have integ (m : D.Mode) : IntegrableOn (density m) (Ioi 0) :=
    integrable_finsetSum _ fun i _ ↦
      (hs.integrableOn_localEvolutionResidual hP rep reg weak hω hθ m j (site i)).mul_const _
  change _ ≤ |offset| + ∑ m, c m * (|first m| + |jump m| + mass m)
  simp only [mul_add, Finset.sum_add_distrib, ← add_assoc]
  apply (rep.abs_offset_sub_residual_samples_le hP reg weak ht ha hc j site weight offset).trans
  apply add_le_add
  · have atoms := PDE.Analysis.Evolution.abs_stopped_atom_sum_le (I := first) (J := jump) ht
      (fun m ↦ (weak.stoppingTime_pos m).le) hc
    simp only [mul_add, Finset.sum_add_distrib] at atoms
    simpa only [add_assoc, Finset.sum_add_distrib] using
      (abs_sub offset _).trans (add_le_add le_rfl atoms)
  · refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_
      ((abs_nonneg _).trans (hc m t ⟨ht, le_rfl⟩))
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set (integ m).abs (ae_of_all _ fun s ↦ abs_nonneg (density m s))
      (ae_of_all _ fun _ h ↦ h.1)

/-- Late continuous tests charge the offset, both atoms and the observed density's full mass.
The least cap need not be attained. -/
theorem SpaceTimeSpec.residual_samples_test_iff {D : FiniteRankData} {P : FrozenProfile}
    {budget : SpaceTimeBudget D} (hs : SpaceTimeSpec P D budget) (hP : P.Spec)
    (rep : D.SeparatedSolution)
    (reg : ∀ m k i, ContDiffOn ℝ 3 ((rep.field m k).component i) {y | 0 ≤ y 1})
    (weak : D.HasWeakEvolution P) (hω : P.jetRateOmega < 0) (hθ : P.jetRateTheta < 0)
    {c : D.Mode → ℝ} (hn : ∀ m, 0 ≤ c m) (j : Fin 3) {ι : Type*} [Fintype ι]
    (site : ι → ℝ^2) (weight : ι → ℝ) (offset outer cap : ℝ) (hw : 0 ≤ outer) :
    let obs (W : PerturbationState) := ∑ i, W.component j (site i) * weight i
    (∀ t, 0 ≤ t → (∀ m, D.stoppingTime m ≤ t) → ∀ a : D.Mode → ℝ → ℝ,
      (∀ m, Continuous (a m)) → (∀ m s, |a m s| ≤ c m) → outer * |offset - obs
        (P.localResidualOperator (residualOperator P D a t) (D.duhamelSum a t))| ≤ cap) ↔
      outer * (|offset| + D.residualObservationMass P c obs) ≤ cap := by
  classical
  intro obs
  constructor
  · intro test
    let first m := obs (D.solution m 0 - D.range P m)
    let jump m := obs (D.jump m)
    let density m s := obs (P.localEvolutionResidual (D.solution m) (D.solutionStream m) s)
    have integ (m : D.Mode) : IntegrableOn (density m) (Ioi 0) :=
      integrable_finsetSum _ fun i _ ↦
        (hs.integrableOn_localEvolutionResidual hP rep reg weak hω hθ m j (site i)).mul_const _
    have prefix_le (u : ℝ) (hu : 0 ≤ u) : outer * (|offset| + ∑ m,
        c m * (|first m| + |jump m| + ∫ s in 0..u, |density m s|)) ≤ cap := by
      apply PDE.Analysis.Evolution.weighted_prefix_le_of_stopped_offsets hn weak.stoppingTime_pos
        (fun m t ht ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
          ((integ m).mono_set (fun _ h ↦ h.1))) offset outer cap hw _ u hu
      intro t ht stops a ha hc
      have exactSum := rep.residual_samples_eq_stopped hP reg weak ht
        (fun m ↦ (ha m).continuousOn) j site weight
      have bound := test t ht stops a ha hc
      dsimp only at exactSum
      dsimp only [obs, FiniteRankData.duhamelSum] at bound
      rw [exactSum, ← Finset.sum_add_distrib] at bound
      exact bound
    have term (m : D.Mode) := (intervalIntegral_tendsto_integral_Ioi 0 (integ m).abs
      (tendsto_id : Tendsto id atTop (atTop : Filter ℝ))).const_add (|first m| + |jump m|)
    apply le_of_tendsto ((tendsto_finsetSum _ fun m _ ↦ (term m).const_mul (c m)).const_add
      |offset| |>.const_mul outer)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu using prefix_le u hu
  · intro paid t ht _ a ha hc
    exact (mul_le_mul_of_nonneg_left (hs.abs_sub_residual_samples_le_mass hP rep reg weak hω hθ
      c j site weight offset ht (fun m ↦ (ha m).continuousOn) (fun m s _ ↦ hc m s)) hw).trans paid

end Boussinesq.BoundaryBlowup
