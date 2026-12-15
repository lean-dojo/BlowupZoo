module

public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.Edge
public import Upstream.PDEAtlas.Analysis.Evolution.StoppedAtoms

/-!
# An observed residual before the last stop

## Motivation
Does the signed late-time test pay the local residual of a relaxed history before all stops?

## The idea
Test independent modes against both signs after every stop. Their absolute price increases
with the time horizon and therefore pays each earlier observation, including its live atoms.

## Main results
* `weighted_residual_samples_le_of_late_test` (all): direct control at any nonnegative scale.

## Relations
Uses `residual_samples_eq_stopped` and `weighted_prefix_le_of_stopped_offsets`.

## What stays open
The nominal signed numerical test is an input, not a consequence of this comparison.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution

open MeasureTheory Set PDE.Analysis.Evolution

/-- A late-time test pays any finite observation on an earlier relaxed history. Scaling the
fixed offset as well makes the comparison valid at scale zero without dividing by the scale. -/
theorem weighted_residual_samples_le_of_late_test {P : FrozenProfile} {D : FiniteRankData}
    (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P) (j : Fin 3) {ι : Type*} [Fintype ι]
    (site : ι → ℝ^2) (weight : ι → ℝ) (offset outer cap : ℝ) (hw : 0 ≤ outer)
    {c : D.Mode → ℝ} (hn : ∀ m, 0 ≤ c m) {a : D.Mode → ℝ → ℝ} {t q : ℝ}
    (ht : 0 ≤ t) (hq : 0 ≤ q) (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (hc : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ q * c m) :
    let obs := fun H : PerturbationState ↦ ∑ i, H.component j (site i) * weight i
    let response := fun b u ↦ P.localResidualOperator (residualOperator P D b u) (D.duhamelSum b u)
    (∀ u, 0 ≤ u → (∀ m, D.stoppingTime m ≤ u) → ∀ b : D.Mode → ℝ → ℝ,
      (∀ m, Continuous (b m)) → (∀ m s, |b m s| ≤ c m) →
        outer * |offset - obs (response b u)| ≤ cap) →
    outer * (q * |offset| + |obs (response a t)|) ≤ q * cap := by
  intro obs response test
  let init := fun m ↦ obs (D.solution m 0 - D.range P m)
  let jump := fun m ↦ obs (D.jump m)
  let density := fun m s ↦ obs (P.localEvolutionResidual (D.solution m) (D.solutionStream m) s)
  let mass := fun m ↦ ∫ s in 0..t, |density m s|
  let price := ∑ m, c m * (|init m| + |jump m| + mass m)
  have hi (m u) (hu : 0 ≤ u) : IntervalIntegrable (density m) volume 0 u := by
    simpa only [density, obs, Finset.sum_fn] using IntervalIntegrable.sum Finset.univ
      (fun i _ ↦ (R.intervalIntegrable_localEvolutionResidual_component hP hreg hE hu m j
        (site i)).mul_const (weight i))
  have hprice : outer * (|offset| + price) ≤ cap := by
    apply weighted_prefix_le_of_stopped_offsets hn hE.stoppingTime_pos hi offset outer cap hw _ t ht
    intro u hu hs b hb hbc
    have he := R.residual_samples_eq_stopped hP hreg hE hu (fun m ↦ (hb m).continuousOn)
      j site weight
    have hh := test u hu hs b hb hbc
    dsimp only at he
    dsimp only [obs, response, FiniteRankData.duhamelSum] at hh
    rw [he, ← Finset.sum_add_distrib] at hh
    exact hh
  have hp : 0 ≤ price := Finset.sum_nonneg fun m _ ↦ mul_nonneg (hn m) (add_nonneg
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) (intervalIntegral.integral_nonneg ht
      fun _ _ ↦ abs_nonneg _))
  have hval := ofReal_abs_le_stopped_price (v := obs (response a t)) ht hq
    (fun m ↦ (hE.stoppingTime_pos m).le) hc init jump mass (by
      simpa only [init, jump, mass, density, obs, response, FiniteRankData.duhamelSum,
        zero_sub, abs_neg] using
        R.abs_offset_sub_residual_samples_le hP hreg hE ht ha hc j site weight 0)
  rw [← ENNReal.ofReal_mul hq] at hval
  have hv := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hq hp)).mp hval
  calc outer * (q * |offset| + |obs (response a t)|) ≤ outer * (q * |offset| + q * price) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) hw
    _ = q * (outer * (|offset| + price)) := by ring
    _ ≤ q * cap := mul_le_mul_of_nonneg_left hprice hq

end Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution
