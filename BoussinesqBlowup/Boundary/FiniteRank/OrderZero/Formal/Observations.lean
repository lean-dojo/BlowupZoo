module

public import BoussinesqBlowup.Boundary.FiniteRank.OrderZero.Formal.StoppedTail
public import BoussinesqBlowup.Boundary.Stability.ModeIntegrals
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Integral.StoppedObservation

/-!
# Absolute costs of stopped mode observations

## Motivation
Does the infinite-time cost of a mode observation exist after its numerical response stops?

## The idea
On the finite prefix the separated expansion has bounded coefficients. After the cut the stream
is the first jet amplitude times a fixed corrector. The forced vorticity amplitude has finite
absolute integral even when the two rates coincide; each thermal amplitude decays exponentially.

## Main results
* `SpaceTimeSpec.streamObservationCost_ne_top` (family): each finite weighted sum is finite.
* `SpaceTimeSpec.component_observation_ne_top` (family): each observed state component is finite.

## Relations
Uses `FrozenProfile.jetRates_neg` and `SpaceTimeSpec.lintegral_amplitude_vorticity_of_stop_uniform`;
supplies `Certificates.boundsModePrices`.

## What stays open
These pointwise finiteness statements do not certify the combined stability margin.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Boussinesq.BoundaryBlowup

/-- A finite spatial expansion with locally bounded coefficients bounds each linear observation
on any finite nonnegative time interval. -/
theorem FiniteRankData.SeparatedSolution.exists_observation_bound {D : FiniteRankData}
    (R : D.SeparatedSolution) (m : D.Mode) {Q : (ℝ^2 → ℝ) → ℝ} (linear : IsLinearOnC2 Q)
    (field : Fin (R.size m) → ℝ^2 → ℝ) (regular : ∀ k, ContDiffOn ℝ 2 (field k) {x | 0 ≤ x 1})
    (T : ℝ) : ∃ K, ∀ s ∈ Ioc 0 T, |Q (fun x ↦ ∑ k, R.coeff m k s * field k x)| ≤ K := by
  choose M hM using fun k ↦ R.bounded_coeff m k T
  refine ⟨∑ k, M k * |Q (field k)|, fun s hs ↦ ?_⟩
  rw [linear _ Finset.univ _ _ (fun k _ ↦ regular k)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hM k s ⟨hs.1.le, hs.2⟩) (abs_nonneg _)

/-- A singleton spatial sum gives homogeneity on each admissible field. -/
theorem IsLinearOnC2.const_mul_field {Q : (ℝ^2 → ℝ) → ℝ} (linear : IsLinearOnC2 Q)
    {field : ℝ^2 → ℝ} (regular : ContDiffOn ℝ 2 field {x | 0 ≤ x 1}) (c : ℝ) :
    Q (fun x ↦ c * field x) = c * Q field := by
  simpa using linear Unit Finset.univ (fun _ ↦ c) (fun _ ↦ field) (fun _ _ ↦ regular)

/-- Each jet coordinate has finite absolute tail cost, also when the two rates coincide. -/
theorem SpaceTimeSpec.amplitude_abs_tail_ne_top {D : FiniteRankData} {P : FrozenProfile}
    {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b) (m : D.Mode) {T : ℝ} (hT : 0 ≤ T)
    (stop : D.stoppingTime m ≤ T) (hω : P.jetRateOmega < 0) (hθ : P.jetRateTheta < 0)
    (j : Fin 3) : (∫⁻ s in Ioi T, ENNReal.ofReal |D.amplitude m s j|) ≠ ⊤ := by
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hs.lintegral_amplitude_vorticity_of_stop_uniform m hT stop hω hθ)
  · rw [hs.lintegral_amplitude_temperature_of_stop m hT stop k hθ]
    exact ENNReal.ofReal_ne_top

/-- At a fixed observation the stopped stream has finite total cost. Beyond the cut it is
the stream corrector times the first amplitude, not the zero stream. -/
theorem SpaceTimeSpec.stream_observation_ne_top {D : FiniteRankData} {P : FrozenProfile}
    {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b) (sep : D.HasSeparatedModes)
    (m : D.Mode) {Q : (ℝ^2 → ℝ) → ℝ} (linear : IsLinearOnC2 Q)
    (hω : P.jetRateOmega < 0) (hθ : P.jetRateTheta < 0) :
    (∫⁻ s in Ioi 0, ENNReal.ofReal |Q (D.solutionStream m s)|) ≠ ⊤ := by
  let T := max 0 (D.stoppingTime m)
  obtain ⟨R, -, -, -, -⟩ := sep.exists_separated
  obtain ⟨K, bound⟩ := R.exists_observation_bound m linear (R.stream m)
    (fun k ↦ (R.contDiff_stream m k).contDiffOn) T
  refine lintegral_abs_ne_top_of_bounded_prefix (le_max_left ..) (K := K)
    (fun s ht ↦ ?_) (c := Q (fun x ↦ -modeErrorCorrector x)) (fun s ht ↦ ?_)
    (hs.amplitude_abs_tail_ne_top m (le_max_left ..) (le_max_right ..) hω hθ 0)
  · rw [R.solutionStream_eq']; exact bound s ht
  · rw [FiniteRankData.solutionStream, ite_eq_right (not_lt.mpr ((le_max_right _ _).trans ht.le)),
      zero_add]
    have he : D.tailStream m s = fun x ↦ D.amplitude m s 0 * (-modeErrorCorrector x) := by
      funext x; simp [FiniteRankData.tailStream]
    rw [he]; apply linear.const_mul_field
    exact (contDiff_modeErrorCorrector.of_le (by simp)).neg.contDiffOn

/-- The same argument for a scalar state component uses its own jet coordinate. -/
theorem SpaceTimeSpec.component_observation_ne_top {D : FiniteRankData} {P : FrozenProfile}
    {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b) (sep : D.HasSeparatedModes)
    (m : D.Mode) (j : Fin 3) {Q : (ℝ^2 → ℝ) → ℝ} (linear : IsLinearOnC2 Q)
    (hω : P.jetRateOmega < 0) (hθ : P.jetRateTheta < 0) :
    (∫⁻ s in Ioi 0, ENNReal.ofReal |Q ((D.solution m s).component j)|) ≠ ⊤ := by
  let T := max 0 (D.stoppingTime m)
  obtain ⟨R, regular, -, -, -⟩ := sep.exists_separated
  obtain ⟨K, bound⟩ := R.exists_observation_bound m linear (fun k ↦ (R.field m k).component j)
    (fun k ↦ ((regular m k j).of_le (by norm_num)).contDiffOn) T
  refine lintegral_abs_ne_top_of_bounded_prefix (le_max_left ..) (K := K)
    (fun s ht ↦ ?_) (c := Q ((secondCorrection (fun _ ↦ 1)).component j)) (fun s ht ↦ ?_)
    (hs.amplitude_abs_tail_ne_top m (le_max_left ..) (le_max_right ..) hω hθ j)
  · rw [R.solution_component_eq]; exact bound s ht
  · rw [FiniteRankData.solution, ite_eq_right (not_lt.mpr ((le_max_right _ _).trans ht.le)),
      zero_add]
    rw [show (D.tail m s).component j = _ from funext (D.tail_component_eq m s j)]
    exact linear.const_mul_field (contDiff_secondCorrection _ j).contDiffOn _

/-- Finite real caps and finitely many modes preserve finiteness of a fixed observation. -/
theorem SpaceTimeSpec.streamObservationCost_ne_top {D : FiniteRankData} {P : FrozenProfile}
    {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b) (sep : D.HasSeparatedModes)
    (cap : D.Mode → ℝ) {Q : (ℝ^2 → ℝ) → ℝ} (linear : IsLinearOnC2 Q)
    (hω : P.jetRateOmega < 0) (hθ : P.jetRateTheta < 0) :
    D.streamObservationCost (fun m ↦ ENNReal.ofReal (cap m)) Q ≠ ⊤ := by
  unfold FiniteRankData.streamObservationCost
  exact ENNReal.sum_ne_top.mpr fun m _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (hs.stream_observation_ne_top sep m linear hω hθ)

end Boussinesq.BoundaryBlowup
