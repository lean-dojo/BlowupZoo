module

public import BoussinesqBlowup.Boundary.FiniteRank.OrderZero.Formal.StoppedTail
public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.RawStrain
public import BoussinesqBlowup.Boundary.Stability.JetDefect
import BoussinesqBlowup.Boundary.Stream.QuadraticVanishing

/-!
# The frozen and evolving strain corrections

## Motivation
Which signed multipliers enter the evolution residual and its diagonal vorticity equation?

## The idea
Replacing the exact profile strain by the numerical one subtracts the same scalar from each
diagonal jet rate. Its action on the two correction jets is exactly its action on the solution
jet. The localized frozen-error subtraction uses this same jet with a different cutoff.
The evolving strain error has one scalar coefficient on both jet equations. Project them
together before taking an absolute value; the physical frozen residual gives a separate sign test.

## Main results
* `SpaceTimeSpec.frozenMatrixCharge` (all): the signed cutoff difference before a mode stops.
* `FrozenProfile.Spec.diagonalAmplitudeForcing` (all): the two errors of the first eigenrow.
* `FrozenProfile.Spec.diagonalStrain_nonneg_iff` (all): a sign test from two physical residual jets.
* `FrozenProfile.Spec.residualJets_le_numerical` (all): both prices from the numerical matrix.
* `FrozenProfile.Spec.diagonalStrain_nonneg_of_prices` (all): the test using two origin prices.
* `FrozenProfile.lintegral_diagonalStrain_le` (all): the absolute price on a measured family.

## Relations
Uses `SpaceTimeSpec.originJet_solution_of_lt` and `FrozenProfile.Spec.originJet_poissonErrorTerm`
in the numerical density of `FrozenProfile.numericalResidual`.
The diagonal row uses `FiniteRankData.strainDiscrepancy_eq_raw` and the physical profile jet limits.

## What stays open
Neither the stored multiplier's sign nor the amplitude or final cell reserve is certified.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE PDE.Common Filter Topology IncompressibleFlow
open MeasureTheory
open scoped ContDiff ENNReal

/-- The jet matrix of the numerical frozen stream, with the same spatial normalization. -/
def FrozenProfile.numericalJetMatrix (P : FrozenProfile) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let first := P.numericalVorticityRate - 2 * P.spatialRate
  let other := P.numericalVorticityRate - 3 * P.spatialRate / 2
  ![first * v 0 + v 1, other * v 1, other * v 2]

/-- The profile error shifts both diagonal rates equally, without changing their coupling. -/
theorem FrozenProfile.Spec.jetMatrix_eq_numerical {P : FrozenProfile} (hP : P.Spec)
    (v : Fin 3 → ℝ) (j : Fin 3) : P.jetMatrix v j = P.numericalJetMatrix v j +
      streamStrain P.poissonErrorStream * v j := by
  fin_cases j <;> simp [FrozenProfile.jetMatrix, FrozenProfile.numericalJetMatrix,
    FrozenProfile.jetRateOmega, P.jetRateTheta_eq, hP.vorticityRate_eq_add] <;> ring

/-- The two frozen matrix contributions and the localized error jet leave exactly the
jet of the corrected mode times the *difference* of the two cutoff shapes. In particular the
pointwise or two-site price need not bound both localized terms separately. -/
theorem SpaceTimeSpec.frozenMatrixCharge {P : FrozenProfile} {D : FiniteRankData}
    {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b) (hP : P.Spec) {m : D.Mode} {t : ℝ}
    (ht : 0 ≤ t) (before : t < D.stoppingTime m) (j : Fin 3) (x : ℝ^2) :
    let A := D.amplitude m t
    let J := (D.raw m t).originJet
    let W := D.solution m t
    let χ := (secondCorrection (fun _ ↦ 1)).component j x
    (P.jetMatrix A j + P.jetMatrix J j) * χ -
        ∑ k, (P.poissonErrorTerm W).originJet k * (nonlinearRange k).component j x =
      (P.numericalJetMatrix A j + P.numericalJetMatrix J j) * χ +
        streamStrain P.poissonErrorStream * W.originJet j *
          (χ - (nonlinearRange j).component j x) := by
  intro A J W χ
  have reg (k : Fin 3) : ContDiff ℝ 3 (W.component k) :=
    (hs.regular m t k ht).1.of_le (by norm_num)
  have vanish (k : Fin 3) := VanishesToOrder.eq_zero_of_two (hs.vanishes m t k ht)
    ((reg k).differentiable (by norm_num) 0)
  have jets := hP.originJet_poissonErrorTerm (fun k ↦ Boussinesq.IsSmoothToBoundary.of_contDiff
    (reg k)) (fun k ↦ (vanish k).1 ▸ (reg k).continuous.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds) (fun k a ↦ (vanish k).2 a ▸ ((reg k).partialDeriv a (k := 2)
    (by norm_num)).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) j
  have diag := sum_smul_nonlinearRange_component (fun k ↦ (P.poissonErrorTerm W).originJet k) j x
  simp only [PerturbationState.sum_component, Finset.sum_apply, PerturbationState.smul_component,
    Pi.smul_apply, smul_eq_mul] at diag
  rw [diag, jets, hP.jetMatrix_eq_numerical, hP.jetMatrix_eq_numerical,
    show W.originJet j = J j + A j from congrFun (hs.originJet_solution_of_lt ht before) j]
  ring

/-- Before a mode stops, the vorticity eigenrow of its actual amplitude forcing differs from the
numerical one by the frozen strain error on the mode jet and the raw strain discrepancy on the
profile jet. Projecting before pricing keeps the two components of each error together. -/
theorem FrozenProfile.Spec.diagonalAmplitudeForcing {P : FrozenProfile} (hP : P.Spec)
    (D : FiniteRankData) {m : D.Mode} {t : ℝ} (before : t < D.stoppingTime m)
    (stream : IsHalfPlaneStream (D.solution m t).omega (D.solutionStream m t))
    (dec : IsDecayingVorticity (D.solution m t).omega)
    (reg : ContDiffOn ℝ 2 (D.computedNumericalStream m t) {x | 0 ≤ x 1}) :
    let row := fun v : Fin 3 → ℝ ↦ v 0 + v 1 / (-P.spatialRate / 2)
    let jet := fun s ↦ (D.raw m s).originJet
    let num := deriv jet t - P.numericalJetMatrix (jet t) -
      streamStrain (D.numericalStream m t) • P.strainJet
    let diff := strainAtOrigin (D.computedRaw m t).omega -
      streamStrain (D.computedNumericalStream m t)
    row (D.amplitudeForcing P m t) = row num - streamStrain P.poissonErrorStream * row (jet t) -
      diff * row P.strainJet := by
  dsimp only
  have raw := D.strainDiscrepancy_eq_raw before (integrableOn_strainKernel_mul_of_decay dec) reg
  rw [← stream.streamStrain_eq_of_decay dec,
    D.streamStrain_solutionStream_of_lt before stream.contDiffOn] at raw
  rw [← raw]
  simp only [FiniteRankData.amplitudeForcing, before, ↓reduceIte, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, hP.jetMatrix_eq_numerical]
  ring

/-- With a negative vorticity jet rate the signed profile multiplier on the first eigenrow is
nonnegative exactly when the projected residual jet does not exceed the squared wall slope.
The square appears with a plus sign after the two residual equations are combined. -/
theorem FrozenProfile.Spec.diagonalStrain_nonneg_iff {P : FrozenProfile} (hP : P.Spec)
    (spatial : P.spatialRate ≠ 0) (damping : P.jetRateOmega < 0) :
    0 ≤ P.strainJet 0 + P.strainJet 1 / (-P.spatialRate / 2) ↔
      mixedDerivAtOrigin P.residual.omega +
        mixedDerivAtOrigin P.residual.eta / (-P.spatialRate / 2) ≤
          xDerivAtOrigin P.vorticity ^ 2 := by
  have omegaJet := originLimit_eq_of_tendsto hP.tendsto_mixedDeriv_residual_omega
  have etaJet := originLimit_eq_of_tendsto hP.tendsto_mixedDeriv_residual_eta
  have norm : P.spatialRate * xDerivAtOrigin P.vorticity = 2 * xxDerivAtOrigin P.temperature := by
    simp [FrozenProfile.spatialRate, hP.vorticity_x_ne_zero]
  have gap := P.jetRateOmega_sub_jetRateTheta
  have identity : mixedDerivAtOrigin P.residual.omega +
      mixedDerivAtOrigin P.residual.eta / (-P.spatialRate / 2) =
      P.jetRateOmega * (P.strainJet 0 + P.strainJet 1 / (-P.spatialRate / 2)) +
        xDerivAtOrigin P.vorticity ^ 2 := by
    rw [show mixedDerivAtOrigin P.residual.omega = _ from omegaJet,
      show mixedDerivAtOrigin P.residual.eta = _ from etaJet]
    change P.jetRateOmega * _ - _ + _ + (P.jetRateTheta * _ - 2 * _ * _) / _ =
      P.jetRateOmega * (mixedDerivAtOrigin P.vorticity + mixedDerivAtOrigin P.state.eta / _) + _
    field_simp [spatial]
    linear_combination (2 * mixedDerivAtOrigin P.state.eta) * gap -
      2 * xDerivAtOrigin P.vorticity * norm
  rw [identity, add_le_iff_nonpos_left]
  exact ⟨mul_nonpos_of_nonpos_of_nonneg damping.le, fun h ↦ nonneg_of_mul_nonpos_right h damping⟩

/-- A bound on the frozen strain error enlarges each numerical origin residual by exactly one
error price times its own jet height. These are the two absolute prices used by the mode test. -/
theorem FrozenProfile.Spec.residualJets_le_numerical {P : FrozenProfile} (hP : P.Spec) {err : ℝ}
    (strain : |streamStrain P.poissonErrorStream| ≤ err) :
    let num := P.numericalJetMatrix P.strainJet
    let slope := xDerivAtOrigin P.vorticity
    |mixedDerivAtOrigin P.residual.omega| ≤ |num 0 - slope ^ 2| + err * |P.strainJet 0| ∧
    |mixedDerivAtOrigin P.residual.eta| ≤ |num 1 - 2 * slope * xxDerivAtOrigin P.temperature| +
      err * |P.strainJet 1| := by
  dsimp only
  have bound (val num jet : ℝ) (eqn : val = num + streamStrain P.poissonErrorStream * jet) :
      |val| ≤ |num| + err * |jet| := by
    rw [eqn]
    exact (abs_add_le ..).trans (add_le_add le_rfl (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right strain (abs_nonneg _)))
  constructor
  · apply bound
    have phys : mixedDerivAtOrigin P.residual.omega =
        P.jetMatrix P.strainJet 0 - xDerivAtOrigin P.vorticity ^ 2 := by
      rw [show mixedDerivAtOrigin P.residual.omega = _ from
        originLimit_eq_of_tendsto hP.tendsto_mixedDeriv_residual_omega]
      change P.jetRateOmega * _ - _ + _ = P.jetRateOmega * mixedDerivAtOrigin P.vorticity +
        mixedDerivAtOrigin P.state.eta - _
      ring
    rw [phys, hP.jetMatrix_eq_numerical]; ring
  · apply bound
    have phys : mixedDerivAtOrigin P.residual.eta =
        P.jetMatrix P.strainJet 1 -
          2 * xDerivAtOrigin P.vorticity * xxDerivAtOrigin P.temperature :=
      originLimit_eq_of_tendsto hP.tendsto_mixedDeriv_residual_eta
    rw [phys, hP.jetMatrix_eq_numerical]; ring

/-- The upper price of the first residual jet and the lower price of the second suffice to
certify the sign. Clearing the positive spatial rate makes this a division-free comparison. -/
theorem FrozenProfile.Spec.diagonalStrain_nonneg_of_prices {P : FrozenProfile} (hP : P.Spec)
    (spatial : 0 < P.spatialRate) (damping : P.jetRateOmega < 0) {omega eta : ℝ}
    (first : mixedDerivAtOrigin P.residual.omega ≤ omega)
    (second : -mixedDerivAtOrigin P.residual.eta ≤ eta)
    (compare : P.spatialRate * omega + 2 * eta ≤ P.spatialRate * xDerivAtOrigin P.vorticity ^ 2) :
    0 ≤ P.strainJet 0 + P.strainJet 1 / (-P.spatialRate / 2) := by
  apply (hP.diagonalStrain_nonneg_iff spatial.ne' damping).2
  have quotient (a b : ℝ) : a + b / (-P.spatialRate / 2) =
      (P.spatialRate * a - 2 * b) / P.spatialRate := by field_simp [spatial.ne']; ring
  rw [quotient, div_le_iff₀ spatial, mul_comm _ P.spatialRate]
  linarith only [mul_le_mul_of_nonneg_left first spatial.le, second, compare]

/-- A table bounding the total absolute strain discrepancy pays its projected forcing addend if
the largest absolute endpoint times that bound fits the price. The measure can include mode caps
and stop times; no sign of the actual discrepancy is required. -/
theorem FrozenProfile.lintegral_diagonalStrain_le (P : FrozenProfile) {ι : Type*}
    [MeasurableSpace ι] {μ : Measure ι} (error : ι → ℝ) {lo hi mass price : ℝ}
    (lower : lo ≤ P.strainJet 0 + P.strainJet 1 / (-P.spatialRate / 2))
    (upper : P.strainJet 0 + P.strainJet 1 / (-P.spatialRate / 2) ≤ hi) (hmass : 0 ≤ mass)
    (bound : ∫⁻ s, ENNReal.ofReal |error s| ∂μ ≤ ENNReal.ofReal mass)
    (compare : mass * max (-lo) hi ≤ price) :
    ∫⁻ s, ENNReal.ofReal |error s * (P.strainJet 0 + P.strainJet 1 / (-P.spatialRate / 2))| ∂μ ≤
      ENNReal.ofReal price := by
  let jet := P.strainJet 0 + P.strainJet 1 / (-P.spatialRate / 2)
  have hj : |jet| ≤ max (-lo) hi := abs_le.mpr
    ⟨(neg_le_neg (le_max_left (-lo) hi)).trans (by simpa using lower),
      upper.trans (le_max_right _ _)⟩
  simp_rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact (mul_le_mul_left bound _).trans (by
    rw [← ENNReal.ofReal_mul hmass]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hj hmass).trans compare))

end Boussinesq.BoundaryBlowup
