module

public import BoussinesqBlowup.Boundary.FiniteRank.OrderZero.Formal.Corrections
public import BoussinesqBlowup.Boundary.FiniteRank.Amplitudes
import Upstream.PDEAtlas.Analysis.Evolution.Core.ScalarObservation
import Upstream.PDEAtlas.Analysis.Evolution.Core.TriangularResponse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The correction that survives a stopped response

## Motivation
How much of the corrected order-zero integral in (D.18) remains after the stored mode stops?

## The idea
Split the time integral at the cut. The raw mode vanishes afterwards, but the amplitude still
evolves by the homogeneous jet equation. Each decaying eigenrow has an explicit absolute integral.

## Main results
* `FiniteRankData.lintegral_solution_eq_prefix_add_tail` (all): the exact prefix and tail.
* `SpaceTimeSpec.amplitude_eq_jetFlow_of_stop` (family): the full post-stop amplitude.
* `SpaceTimeSpec.lintegral_amplitude_temperature_of_stop` (family): the exact two thermal tails.
* `SpaceTimeSpec.lintegral_amplitude_vorticity_of_stop` (family): a vorticity tail bound.
* `SpaceTimeSpec.lintegral_amplitude_vorticity_of_stop_uniform` (family): a price also at resonance.

* `FiniteRankData.supNormOn_duhamelSum_lt_of_stopped_cells` (all): one strict row per spatial cell.

## Relations
Uses `SpaceTimeSpec.amplitude_eq`, the Duhamel formula, and `observe_eq_exp_mul_of_hasDerivAt`.
The prices can be used in `FiniteRankData.orderZero_lt_of_budgets`.

## What stays open
The corrected prefix and the strict weighted sum at the same spatial point are not certified.
-/

@[expose] public noncomputable section

open MeasureTheory Set NormedSpace
open scoped ENNReal

namespace Boussinesq.BoundaryBlowup

/-- After the cutoff the raw response vanishes, not the second correction. Its exact cost is
the absolute corrected prefix plus the amplitude tail times the fixed spatial corrector. -/
theorem FiniteRankData.lintegral_solution_eq_prefix_add_tail (D : FiniteRankData)
    (m : D.Mode) (j : Fin 3) (x : ℝ^2) {T : ℝ} (hT : 0 ≤ T) (hstop : D.stoppingTime m ≤ T) :
    let χ := (secondCorrection (fun _ ↦ 1)).component j x
    ∫⁻ s in Ioi 0, ENNReal.ofReal |(D.solution m s).component j x| =
      (∫⁻ s in Ioc 0 T, ENNReal.ofReal |(D.solution m s).component j x|) +
        (∫⁻ s in Ioi T, ENNReal.ofReal |D.amplitude m s j|) * ENNReal.ofReal |χ| := by
  intro χ
  rw [← Ioc_union_Ioi_eq_Ioi hT, lintegral_union measurableSet_Ioi (by
    exact Set.disjoint_left.2 fun _ h₁ h₂ ↦ h₁.2.not_gt h₂)]
  congr 1
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h := not_lt.mpr (hstop.trans (le_of_lt hs))
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul]
  simp only [FiniteRankData.solution, ite_eq_right h, zero_add]
  congr 2
  exact D.tail_component_eq m s j x

local instance : NormedAlgebra ℚ ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

/-- The autonomous jet flow composes since scalar multiples of its generator commute. -/
theorem FrozenProfile.jetFlow_add (P : FrozenProfile) (s t : ℝ) :
    P.jetFlow (s + t) = P.jetFlow s * P.jetFlow t := by
  unfold FrozenProfile.jetFlow
  rw [add_smul, exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)]

/-- After the stop the forcing has vanished and the jump has been applied. Propagate the terminal
vector by the homogeneous flow instead of discarding it. -/
theorem SpaceTimeSpec.amplitude_eq_jetFlow_of_stop {D : FiniteRankData} {P : FrozenProfile}
    {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b) (m : D.Mode) {T s : ℝ}
    (hT : 0 ≤ T) (hstop : D.stoppingTime m ≤ T) (hsT : T ≤ s) :
    D.amplitude m s = P.jetFlow (s - T) (D.amplitude m T) := by
  let F := fun u : ℝ ↦ P.jetFlow (-u) (D.amplitudeForcing P m u)
  have hzero (u : ℝ) (hu : u ∈ uIcc T s) : F u = 0 := by
    rw [uIcc_of_le hsT] at hu
    simp [F, FiniteRankData.amplitudeForcing_of_le (hstop.trans hu.1)]
  have hpre : IntervalIntegrable F volume 0 T := by
    obtain ⟨_, _, h⟩ := hs.forcing_regular
    exact FiniteRankData.intervalIntegrable_duhamelIntegrand (h m).1 hT
  have htail : IntervalIntegrable F volume T s :=
    (continuous_const (y := (0 : Fin 3 → ℝ))).intervalIntegrable T s |>.congr fun u hu ↦
      (hzero u (uIoc_subset_uIcc hu)).symm
  have hint : (∫ u in (0 : ℝ)..s, F u) = ∫ u in (0 : ℝ)..T, F u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hpre htail,
      intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, add_zero]
  rw [hs.amplitude_eq m s (hT.trans hsT), hs.amplitude_eq m T hT]
  simp only [FiniteRankData.duhamelAmplitude, ite_eq_left hstop, ite_eq_left (hstop.trans hsT)]
  change P.jetFlow s (_ - (∫ u in (0 : ℝ)..s, F u) + _) = _
  rw [hint, ← mul_apply_eq_comp, ← P.jetFlow_add, sub_add_cancel]

/-- A left eigenvector of the jet matrix observes a scalar exponential along the flow. -/
theorem FrozenProfile.jetFlow_observe_eq (P : FrozenProfile) (L : (Fin 3 → ℝ) →L[ℝ] ℝ)
    {rate : ℝ} (hL : ∀ v, L (P.jetMatrix v) = rate * L v) (v : Fin 3 → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    L (P.jetFlow u v) = Real.exp (rate * u) * L v := by
  have hd (s : ℝ) := (P.hasDerivAt_jetFlow s).clm_apply (hasDerivAt_const s v)
  have h := PDE.Analysis.Evolution.observe_eq_exp_mul_of_hasDerivAt L hu
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ hd s)
    (fun s _ ↦ by simpa [mul_apply_eq_comp] using hL (P.jetFlow s v))
  simpa [P.jetFlow_zero] using h

/-- Normalization eliminates the wall velocity derivative from the thermal rate. -/
theorem FrozenProfile.jetRateTheta_eq (P : FrozenProfile) :
    P.jetRateTheta = P.vorticityRate - 3 * P.spatialRate / 2 := by
  unfold FrozenProfile.jetRateTheta FrozenProfile.vorticityRate; ring

/-- The two rates differ by minus half the spatial rate. -/
theorem FrozenProfile.jetRateOmega_sub_jetRateTheta (P : FrozenProfile) :
    P.jetRateOmega - P.jetRateTheta = -P.spatialRate / 2 := by
  rw [P.jetRateTheta_eq, FrozenProfile.jetRateOmega]; ring

/-- Negative vorticity rate and nonnegative spatial rate make both time exponents negative. -/
theorem FrozenProfile.jetRates_neg (P : FrozenProfile) (hω : P.vorticityRate < 0)
    (hl : 0 ≤ P.spatialRate) : P.jetRateOmega < 0 ∧ P.jetRateTheta < 0 := by
  rw [P.jetRateTheta_eq, FrozenProfile.jetRateOmega]; constructor <;> linarith

/-- For a negative-rate eigenrow, integrating the scalar exponential gives the exact absolute
amplitude tail directly from its value at the cut. -/
theorem SpaceTimeSpec.lintegral_amplitude_observe_of_stop {D : FiniteRankData} {P : FrozenProfile}
    {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b) (m : D.Mode) {T : ℝ} (hT : 0 ≤ T)
    (hstop : D.stoppingTime m ≤ T) (L : (Fin 3 → ℝ) →L[ℝ] ℝ) {rate : ℝ} (hrate : rate < 0)
    (hL : ∀ v, L (P.jetMatrix v) = rate * L v) :
    ∫⁻ s in Ioi T, ENNReal.ofReal |L (D.amplitude m s)| =
      ENNReal.ofReal (|L (D.amplitude m T)| / (-rate)) := by
  let c := |L (D.amplitude m T)| / Real.exp (rate * T)
  have hc : 0 ≤ c := div_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have he (s : ℝ) (hsT : s ∈ Ioi T) : |L (D.amplitude m s)| = Real.exp (rate * s) * c := by
    rw [hs.amplitude_eq_jetFlow_of_stop m hT hstop hsT.le,
      P.jetFlow_observe_eq L hL _ (sub_nonneg.mpr hsT.le),
      abs_mul, abs_of_pos (Real.exp_pos _), mul_sub, Real.exp_sub]
    dsimp [c]; ring
  calc
    _ = ∫⁻ s in Ioi T, ENNReal.ofReal (Real.exp (rate * s) * c) :=
      lintegral_congr_ae
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hsT ↦ congrArg _ (he s hsT))
    _ = ENNReal.ofReal (∫ s in Ioi T, Real.exp (rate * s) * c) :=
      (ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi hrate T).mul_const c)
        (Filter.Eventually.of_forall fun s ↦ mul_nonneg (Real.exp_pos _).le hc)).symm
    _ = _ := by
      rw [integral_mul_const, integral_exp_mul_Ioi hrate]
      congr 1; dsimp [c]; field_simp

/-- The two temperature rows are projections onto a single decay rate, so their terminal
values determine their exact tail costs. -/
theorem SpaceTimeSpec.lintegral_amplitude_temperature_of_stop
    {D : FiniteRankData} {P : FrozenProfile}
    {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b) (m : D.Mode) {T : ℝ} (hT : 0 ≤ T)
    (hstop : D.stoppingTime m ≤ T) (j : Fin 2) (hrate : P.jetRateTheta < 0) :
    ∫⁻ s in Ioi T, ENNReal.ofReal |D.amplitude m s j.succ| =
      ENNReal.ofReal (|D.amplitude m T j.succ| / (-P.jetRateTheta)) := by
  apply hs.lintegral_amplitude_observe_of_stop m hT hstop (ContinuousLinearMap.proj j.succ) hrate
  intro v; fin_cases j <;> rfl

/-- For distinct negative rates, decompose vorticity into the two eigenrows and add their
absolute tail costs. Cancellation can make the actual tail smaller. -/
theorem SpaceTimeSpec.lintegral_amplitude_vorticity_of_stop {D : FiniteRankData} {P : FrozenProfile}
    {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b) (m : D.Mode) {T : ℝ} (hT : 0 ≤ T)
    (hstop : D.stoppingTime m ≤ T) (hω : P.jetRateOmega < 0) (hθ : P.jetRateTheta < 0)
    (hr : P.jetRateOmega ≠ P.jetRateTheta) :
    let d := (P.jetRateOmega - P.jetRateTheta)⁻¹
    ∫⁻ s in Ioi T, ENNReal.ofReal |D.amplitude m s 0| ≤
      ENNReal.ofReal (|D.amplitude m T 0 + d * D.amplitude m T 1| / (-P.jetRateOmega)) +
        ENNReal.ofReal (|D.amplitude m T 1| / (-P.jetRateTheta)) * ENNReal.ofReal |d| := by
  intro d
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0 + d • ContinuousLinearMap.proj 1
  have hL (v : Fin 3 → ℝ) : L (P.jetMatrix v) = P.jetRateOmega * L v := by
    change P.jetRateOmega * v 0 + v 1 + d * (P.jetRateTheta * v 1) =
      P.jetRateOmega * (v 0 + d * v 1)
    dsimp [d]; field_simp [sub_ne_zero.mpr hr]; ring
  have hp := hs.lintegral_amplitude_observe_of_stop m hT hstop L hω hL
  change (∫⁻ s in Ioi T, ENNReal.ofReal |L (D.amplitude m s)|) =
    ENNReal.ofReal (|D.amplitude m T 0 + d * D.amplitude m T 1| / (-P.jetRateOmega)) at hp
  have he := hs.lintegral_amplitude_temperature_of_stop m hT hstop 0 hθ
  have meas : AEMeasurable (fun s ↦ ENNReal.ofReal |D.amplitude m s 1|)
      (volume.restrict (Ioi T)) := by
    apply ContinuousOn.aemeasurable _ measurableSet_Ioi
    intro s hst
    exact (ENNReal.continuous_ofReal.continuousAt.comp (continuous_abs.continuousAt.comp
      ((continuous_apply 1).continuousAt.comp (hs.continuousAt_amplitude m (lt_of_le_of_lt hT hst)
        (ne_of_gt (lt_of_le_of_lt hstop hst)))))).continuousWithinAt
  change (∫⁻ s in Ioi T, ENNReal.ofReal |D.amplitude m s 1|) =
    ENNReal.ofReal (|D.amplitude m T 1| / (-P.jetRateTheta)) at he
  rw [← hp, ← he, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right' _ (meas.mul_const _)]
  apply lintegral_mono; intro s
  dsimp only
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_add (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  change |D.amplitude m s 0| ≤ |D.amplitude m s 0 + d * D.amplitude m s 1| + _
  have heq := abs_sub (D.amplitude m s 0 + d * D.amplitude m s 1) (d * D.amplitude m s 1)
  simpa only [add_sub_cancel_right, abs_mul, mul_comm |d|] using heq

/-- The first jet coordinate is the sum of its free exponential and the forward convolution
driven by the temperature coordinate, including when the two rates coincide. -/
theorem FrozenProfile.jetFlow_vorticity_eq (P : FrozenProfile) (v : Fin 3 → ℝ) {u : ℝ}
    (hu : 0 ≤ u) : P.jetFlow u v 0 = Real.exp (P.jetRateOmega * u) * v 0 +
      (∫ s in (0 : ℝ)..u, Real.exp (P.jetRateTheta * s) * Real.exp (P.jetRateOmega * (u - s))) *
        v 1 := by
  let r := fun s : ℝ ↦ P.jetFlow s v 0
  let f := fun s : ℝ ↦ Real.exp (P.jetRateTheta * s) * v 1
  have hd (s : ℝ) : HasDerivAt r (P.jetRateOmega * r s + P.jetFlow s v 1) s := by
    have h := (P.hasDerivAt_jetFlow s).clm_apply (hasDerivAt_const s v)
    simpa [r, mul_apply_eq_comp, FrozenProfile.jetMatrix] using hasDerivAt_pi.mp h 0
  have hθ (s : ℝ) (hs : 0 ≤ s) : P.jetFlow s v 1 = f s :=
    P.jetFlow_observe_eq (ContinuousLinearMap.proj 1) (fun _ ↦ rfl) v hs
  have e := PDE.Analysis.Evolution.eq_scalarLinearSolution_const_of_hasDerivAt
    (κ := -P.jetRateOmega) (r := r) (f := f) hu
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (by dsimp [f]; fun_prop)
    (fun s hs ↦ by simpa only [neg_neg, hθ s hs.1.le] using hd s)
  rw [PDE.Analysis.Evolution.scalarLinearSolution_const_eq_exp_mul_add_integral] at e
  simp only [r, f, neg_neg, sub_zero, P.jetFlow_zero, one_apply_eq_self] at e
  rw [e, ← intervalIntegral.integral_mul_const]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  ring

/-- The terminal vorticity and temperature give a tail price without dividing by the
difference of the rates. The positive convolution has mass equal to their reciprocal product. -/
theorem SpaceTimeSpec.lintegral_amplitude_vorticity_of_stop_uniform {D : FiniteRankData}
    {P : FrozenProfile} {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b) (m : D.Mode) {T : ℝ}
    (hT : 0 ≤ T) (hstop : D.stoppingTime m ≤ T)
    (hω : P.jetRateOmega < 0) (hθ : P.jetRateTheta < 0) :
    ∫⁻ s in Ioi T, ENNReal.ofReal |D.amplitude m s 0| ≤ ENNReal.ofReal
      (|D.amplitude m T 0| / (-P.jetRateOmega) +
        |D.amplitude m T 1| / (P.jetRateOmega * P.jetRateTheta)) := by
  let row := fun s ↦ ENNReal.ofReal |D.amplitude m s 0|
  have hmove := (measurePreserving_add_right (volume : Measure ℝ) T).setLIntegral_comp_preimage_emb
    (Homeomorph.addRight T).isClosedEmbedding.measurableEmbedding row (Ioi T)
  rw [preimage_add_const_Ioi, sub_self] at hmove
  rw [← hmove]
  apply PDE.Analysis.Evolution.lintegral_abs_le_of_triangular_response hω hθ
    (y := fun u ↦ D.amplitude m (u + T) 0)
  intro u hu
  rw [hs.amplitude_eq_jetFlow_of_stop m hT hstop (le_add_of_nonneg_left hu.le),
    add_sub_cancel_right, P.jetFlow_vorticity_eq _ hu.le]

/-- Per-mode cuts and corrected prefix prices on a finite cover suffice for all capped histories
when the weighted sum of prefix and terminal prices is strictly below the target on each cell. -/
theorem FiniteRankData.supNormOn_duhamelSum_lt_of_stopped_cells
    {P : FrozenProfile} {D : FiniteRankData} {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b)
    {ι : Type*} [Finite ι] (cell : ι → Set (ℝ^2)) {Ω : Set (ℝ^2)}
    (cover : Ω ⊆ (⋃ i, cell i) ∪ {x | 0 ≤ x 1 ∧ (b.support < |x 0| ∨ b.support < x 1)})
    {a : D.Mode → ℝ → ℝ} {C : D.Mode → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m) (j : Fin 3)
    (T : D.Mode → ℝ) (hT : ∀ m, 0 ≤ T m) (hstop : ∀ m, D.stoppingTime m ≤ T m)
    (prefixCost : ι → D.Mode → ℝ≥0∞) (amp : D.Mode → ℝ≥0∞) (corr : ι → ℝ≥0∞)
    (hr : ∀ i m, ∀ x ∈ cell i, ∫⁻ s in Ioc 0 (T m), ENNReal.ofReal
      |(D.solution m s).component j x| ≤ prefixCost i m)
    (ha' : ∀ m, ∫⁻ s in Ioi (T m), ENNReal.ofReal |D.amplitude m s j| ≤ amp m)
    (hc : ∀ i, ∀ x ∈ cell i, ENNReal.ofReal |(secondCorrection (fun _ ↦ 1)).component j x| ≤ corr i)
    {K : ℝ≥0∞} (hK : 0 < K)
    (hrow : ∀ i, ∑ m, ENNReal.ofReal (C m) * (prefixCost i m + amp m * corr i) < K) :
    supNormOn Ω ((D.duhamelSum a t).component j) < K := by
  apply D.supNormOn_duhamelSum_lt_of_mode_cells hs cell cover ht ha j
    (fun i m ↦ prefixCost i m + amp m * corr i) _ hK hrow
  intro i m x hi
  rw [D.lintegral_solution_eq_prefix_add_tail m j x (hT m) (hstop m)]
  exact add_le_add (hr i m x hi) (mul_le_mul' (ha' m) (hc i x hi))

end Boussinesq.BoundaryBlowup
