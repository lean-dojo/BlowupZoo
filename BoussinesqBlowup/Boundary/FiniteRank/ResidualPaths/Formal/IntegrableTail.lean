module

public import BoussinesqBlowup.Boundary.FiniteRank.OrderZero.Formal.StoppedTail
public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.Edge
import BoussinesqBlowup.Boundary.FiniteRank.Corrections
import Mathlib.Analysis.Calculus.Deriv.Shift
import PDE.FDeriv.Laplacian.Regularity

/-!
# Time integrability of a residual at a fixed site

## Motivation
Does stopping the spline make the remaining physical density absolutely integrable?

## The idea
After the stop both the state and stream have fixed spatial columns. The derivative acts only
on the homogeneous jet flow. Each column therefore has an integrable amplitude multiplier.

## Main results
* `SpaceTimeSpec.integrableOn_amplitude_after_stop` (family): absolute integrability of each jet.
* `SpaceTimeSpec.integrableOn_localEvolutionResidual` (family): finiteness at each site.

## Relations
Uses `SpaceTimeSpec.amplitude_eq_jetFlow_of_stop` and the finite-prefix residual representation.

## What stays open
The integral has no numerical upper bound here; in particular it need not fit a signed margin.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Filter Set Topology PDE PDE.Common
open scoped ENNReal ContDiff

/-- On the open ray all jet components are integrable, including at repeated negative rates. -/
theorem SpaceTimeSpec.integrableOn_amplitude_after_stop {D : FiniteRankData} {P : FrozenProfile}
    {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b) (m : D.Mode) {T : ℝ} (hT : 0 ≤ T)
    (hstop : D.stoppingTime m ≤ T) (hω : P.jetRateOmega < 0) (hθ : P.jetRateTheta < 0)
    (j : Fin 3) : IntegrableOn (fun s ↦ D.amplitude m s j) (Ioi T) := by
  have cont : ContinuousOn (fun s ↦ D.amplitude m s j) (Ioi T) := fun s h ↦
    ((continuous_apply j).continuousAt.comp (hs.continuousAt_amplitude m (hT.trans_lt h)
      (hstop.trans_lt h).ne')).continuousWithinAt
  refine ⟨cont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp only [Real.eNorm_eq_ofReal_abs]
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · exact (hs.lintegral_amplitude_vorticity_of_stop_uniform m hT hstop hω hθ).trans_lt
      ENNReal.ofReal_lt_top
  · rw [hs.lintegral_amplitude_temperature_of_stop m hT hstop k hθ]
    exact ENNReal.ofReal_lt_top

/-- The full density, not just the truncated raw mode, has finite absolute integral at a site.
On the tail its spatial and Poisson operators act on three fixed smooth columns. -/
theorem SpaceTimeSpec.integrableOn_localEvolutionResidual {D : FiniteRankData} {P : FrozenProfile}
    {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b) (hP : P.Spec) (rep : D.SeparatedSolution)
    (reg : ∀ m k i, ContDiffOn ℝ 3 ((rep.field m k).component i) {y | 0 ≤ y 1})
    (weak : D.HasWeakEvolution P) (hω : P.jetRateOmega < 0) (hθ : P.jetRateTheta < 0)
    (m : D.Mode) (j : Fin 3) (x : ℝ^2) : IntegrableOn (fun s ↦
      (P.localEvolutionResidual (D.solution m) (D.solutionStream m) s).component j x) (Ioi 0) := by
  classical
  let T := D.stoppingTime m
  have hT : 0 ≤ T := (weak.stoppingTime_pos m).le
  let basis := fun k : Fin 3 ↦ secondCorrection (Pi.single k 1)
  let stream := fun k : Fin 3 ↦ if k = 0 then -modeErrorCorrector else 0
  let χ := (secondCorrection (fun _ ↦ 1)).component j x
  have smooth (k i : Fin 3) : ContDiffOn ℝ 3 ((basis k).component i) {y | 0 ≤ y 1} := by
    apply ContDiff.contDiffOn
    have lap : ContDiff ℝ 3 (laplacian modeErrorCorrector) :=
      contDiff_modeErrorCorrector.coordinate_laplacian (by simp)
    have cut : ContDiff ℝ 3 modeErrorCutoff := contDiff_modeErrorCutoff.of_le (by simp)
    have c (l : Fin 2) : ContDiff ℝ 3 (fun y : ℝ^2 ↦ y l) :=
      (EuclideanSpace.proj l : ℝ^2 →L[ℝ] ℝ).contDiff
    fin_cases i
    · exact contDiff_const.mul lap
    · exact contDiff_const.mul (((c 0).mul (c 1)).mul cut)
    · exact contDiff_const.mul ((((c 0).pow 2).div_const 2).mul cut)
  have sp (k : Fin 3) : ContDiffOn ℝ 2 (stream k) {y | 0 ≤ y 1} := by
    dsimp only [stream]; split_ifs
    · exact (contDiff_modeErrorCorrector.neg.of_le (by simp)).contDiffOn
    · exact contDiffOn_const
  have amp := hs.integrableOn_amplitude_after_stop m hT le_rfl hω hθ
  have mat : IntegrableOn (fun s ↦ P.jetMatrix (D.amplitude m s) j) (Ioi T) := by
    fin_cases j
    · exact ((amp 0).const_mul _).add (amp 1)
    · exact (amp 1).const_mul _
    · exact (amp 2).const_mul _
  rw [← Ioc_union_Ioi_eq_Ioi hT, integrableOn_union]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    (rep.intervalIntegrable_localEvolutionResidual_component hP reg weak hT m j x), ?_⟩
  let lin := fun k ↦ (P.linearizedOperator (basis k) (stream k)).component j x
  let err := fun k ↦ (P.localResidualOperator 0 (basis k)).component j x
  have sum (v : Fin 3 → ℝ) : IntegrableOn (fun s ↦ ∑ k, D.amplitude m s k * v k) (Ioi T) :=
    integrable_finsetSum _ (fun k _ ↦ (amp k).mul_const _)
  apply (((mat.mul_const χ).sub (sum lin)).add (sum err)).congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := T))] with s after
  have state : D.solution m s = ∑ k, D.amplitude m s k • basis k := by
    ext y <;> simp [FiniteRankData.solution, not_lt.mpr after.le, FiniteRankData.tail,
      Fin.sum_univ_three, basis, secondCorrection, Pi.single_apply, T]
  have psi : D.solutionStream m s = ∑ k, D.amplitude m s k • stream k := by
    funext y
    simp [FiniteRankData.solutionStream, not_lt.mpr after.le, FiniteRankData.tailStream,
      Fin.sum_univ_three, stream, T]
  have flow := ((P.hasDerivAt_jetFlow (s - T)).clm_apply
    (hasDerivAt_const (s - T) (D.amplitude m T))).comp_sub_const s T
  have deriv : HasDerivAt (D.amplitude m) (P.jetMatrix (D.amplitude m s)) s := by
    rw [hs.amplitude_eq_jetFlow_of_stop m hT le_rfl after.le]
    apply HasDerivAt.congr_of_eventuallyEq _ (f := fun u ↦ P.jetFlow (u - T) (D.amplitude m T))
    · filter_upwards [lt_mem_nhds after] with u hu
      exact hs.amplitude_eq_jetFlow_of_stop m hT le_rfl hu.le
    · simpa [mul_apply_eq_comp] using flow
  have eqState : (fun u ↦ (D.solution m u).component j x) =ᶠ[𝓝 s]
      fun u ↦ D.amplitude m u j * χ := by
    filter_upwards [lt_mem_nhds after] with u hu
    have beyond : ¬ u < D.stoppingTime m := not_lt.mpr hu.le
    simp only [FiniteRankData.solution, ite_eq_right beyond, zero_add, D.tail_component_eq, χ]
  have dt := ((hasDerivAt_pi.mp deriv j).mul_const χ).congr_of_eventuallyEq eqState
  have l := linearizedOperator_sum_smul Finset.univ (D.amplitude m s) P basis stream
    (fun k _ i ↦ (smooth k i).differentiableOn (by norm_num)) (fun k _ ↦ sp k)
  simp only [Pi.add_apply, Pi.sub_apply, FrozenProfile.localEvolutionResidual_eq_add,
    PerturbationState.add_component, FrozenProfile.evolutionResidual_component, dt.deriv,
    state, psi, l, PerturbationState.sum_smul_component, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hP.localResidualOperator_zero_sum_smul _ _ _ (fun k _ i ↦ smooth k i), lin, err]

end Boussinesq.BoundaryBlowup
