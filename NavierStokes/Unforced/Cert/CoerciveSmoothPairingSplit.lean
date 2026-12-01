/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveSmoothPairingSplitClass
public import NavierStokes.Unforced.Cert.CoerciveSmoothPiecePairingSplitDensity
public import PDE.Analysis.Topology.Limits
public import PDE.Analysis.Topology.Series

/-!
# The pairing of the right side with the multiplier field splits in three: mode weights

## Motivation

The multiplier field `M` of a perturbation is defined by its pairings with test fields. What
is its pairing with the right side `F` of the linearized equation, which is not a test field?
This module proves the formula for a smooth perturbation and weights given mode by mode: the
node `ModePairingSplitSmoothHolds` of the coercive theorems (chains coercive and cell;
question `unforced`).

## The idea

`M` is orthogonal to gradients, so `⟨F, M⟩ = ⟨Q, M⟩` for the divergence-free part `Q` of `F`.
There are divergence-free test fields `ψ_n` with `ψ_n → Q` and `curl ψ_n → curl F` in `L²` over
a period. For each `ψ_n` the definition of a multiplier field gives
`⟨M, ψ_n⟩ = ⟨-Δv, ψ_n⟩ + Σ_ι ∫∫ (c_ι + d_ι)` with the curl term
`c_ι = Re(i ε_ι (curl v)_ι · conj (curl ψ_n)_ι)` and the velocity term
`d_ι = Re(i μ_ι v_ι · conj (ψ_n)_ι)` of the mode `ι`.
As `n → ∞` the left side tends to `⟨M, Q⟩`. The first term on the right tends to `⟨-Δv, Q⟩`,
which is `⟨-Δv, F⟩` because `-Δv` is divergence free. The sum over the modes tends to
`epsPairing ε v F + muPairing μ v Q`. For this limit the velocity term is written with the
field `v/(1 + |y|)`, which is square integrable, and the weight `μ (1 + |y|)`, which is bounded.

## Main results

* **all** `Breakdown.Coercive.modePairingSplitSmoothHolds_of`: the propositions
  `ModeSquareSumHolds` and `SolenoidalModeHolds` imply `ModePairingSplitSmoothHolds`. That is:
  for admissible mode weights `m`, a `C²`, time periodic, divergence-free `W` with decay, a
  smooth perturbation `v`, a multiplier field `M` of `(v, ∇v, ∇²v)` and a divergence-free part
  `Q` of `F = smoothRight P W v`,
  `periodPairing F M = ∫∫ F · (-Δv) + epsPairing ε v F + muPairing μ v Q`.
* **all** `Breakdown.Coercive.Internal.SmoothModeSplit.solenoidal_multiplier_pairing_smooth`:
  the same formula for `periodPairing Q M`.
* **all** `Breakdown.Coercive.Internal.SmoothModeSplit.modeSum_tendsto_smooth`: the limit of the
  sums over the modes along test fields `ψ_n` with `ψ_n → Q` and `curl ψ_n → curl F` in `L²`
  over a period, for a `C¹`, time periodic `F` with square integrable gradient. Needs
  `ModeSquareSumHolds`.
* **general lemma** `Breakdown.Coercive.Internal.SmoothModeSplit.muTerm_eq`,
  `Breakdown.Coercive.Internal.SmoothModeSplit.epsTerm_eq`: the velocity term of a mode is the
  weighted mode term of `v/(1 + |y|)` with the weight `μ (1 + |y|)`, and the curl term of a
  mode is the weighted mode term of the curls of two `C¹` fields.
* **general lemma** `Breakdown.Coercive.Internal.SmoothWeightSplit.cdot_scaled` (in
  `NavierStokes.Unforced.Cert.CoerciveSmoothPiecePairingSplitWeight`),
  `Breakdown.Coercive.Internal.SmoothModeSplit.mu_integrand_eq`: the same change of weight at one
  point.

The module has no further public declarations.

## Relations

The module uses `Breakdown.Coercive.Internal.SmoothWeightSplit.curlGraphDensityL2` for the test
fields, the regularity of the right side and
`Breakdown.Coercive.Internal.SmoothPairingClass.negSsp_solenoidal_self` from
`NavierStokes.Unforced.Cert.CoerciveSmoothPairingSplitClass`, and the pairing lemmas of
`NavierStokes.Unforced.Cert.CoercivePairingSplit`. `NavierStokes.Unforced.Cert.CoerciveMain`
passes the theorem to `Breakdown.Coercive.multiplierDensityHolds_of_nodes`, where
`Breakdown.Coercive.modeDensitySmoothHolds_of` takes the proposition as a hypothesis.

## What stays open

The formula is conditional on the propositions `Breakdown.Coercive.ModeSquareSumHolds` and
`Breakdown.Coercive.SolenoidalModeHolds`. It is for a given multiplier field; that one exists
is the proposition `Breakdown.Coercive.ModeFieldExistsHolds`, which another module proves.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothModeSplit

open ModeL2Internal (IsSquareField weightedModeTerm weightedMode_bound integrable_weightedMode)
open PairingSplitInternal (epsTerm muTerm modeSum)

theorem mu_integrand_eq {C : Type} (m : ModeWeights C) (v X : ℝ → Space → Space) (ι : ℤ × ℤ)
    (σ : ℝ) (y : Space) :
    (Complex.I * (m.muW (m.classOf ι) y : ℂ) * cdot (modeVel ι v σ y) (modeVel ι X σ y)).re
      = (Complex.I * ((m.muW (m.classOf ι) y * (1 + ‖y‖) : ℝ) : ℂ)
        * cdot (modeVel ι (scaledField v) σ y) (modeVel ι X σ y)).re := by
  congr 1
  rw [SmoothWeightSplit.cdot_scaled v ι σ y]
  push_cast
  ring

theorem muTerm_eq {C : Type} (m : ModeWeights C) (v X : ℝ → Space → Space) (ι : ℤ × ℤ) :
    muTerm m v X ι = weightedModeTerm (fun ι y => m.muW (m.classOf ι) y * (1 + ‖y‖))
      (scaledField v) X ι := by
  unfold muTerm weightedModeTerm
  simp only [mu_integrand_eq]

theorem epsTerm_eq {C : Type} (m : ModeWeights C) {v X : ℝ → Space → Space}
    (hv : ContDiff ℝ 1 (fun z : ℝ × Space => v z.1 z.2)) (hX : ContDiff ℝ 1 (fun z : ℝ × Space => X z.1 z.2))
    (ι : ℤ × ℤ) :
    epsTerm m v X ι = weightedModeTerm (fun ι y => m.epsW (m.classOf ι) y)
      (fun s x => curlVec (fderiv ℝ (v s) x)) (fun s x => curlVec (fderiv ℝ (X s) x)) ι := by
  unfold epsTerm weightedModeTerm
  simp only [PairingSplitInternal.curlOfGrad_modeGrad hv, PairingSplitInternal.curlOfGrad_modeGrad hX]

theorem modeSum_tendsto_smooth (hPars : ModeSquareSumHolds) {C : Type} (m : ModeWeights C) {P : ℝ}
    {b : FlowBounds C} {w : Space → ℝ} {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P b w w₀ epsSup epsGradSup ratio) {v : ℝ → Space → Space}
    (hv : IsSmoothPerturbation P v) {F Q : ℝ → Space → Space}
    (hF : ContDiff ℝ 1 (fun z : ℝ × Space => F z.1 z.2)) (hFp : IsTimePeriodic F)
    (hFd : periodLIntegral (fun σ y => matSq (fderiv ℝ (F σ) y)) < ⊤) (hQ : IsSolenoidalPartOf F Q)
    (ψ : ℕ → ℝ → Space → Space) (hψ : ∀ n, IsPeriodicTestField (ψ n))
    (h1 : Tendsto (fun n => periodLIntegral (fun σ y => ‖ψ n σ y - Q σ y‖ ^ 2)) atTop (nhds 0))
    (h2 : Tendsto (fun n => periodLIntegral (fun σ y =>
        ‖curlVec (fderiv ℝ (ψ n σ) y) - curlVec (fderiv ℝ (F σ) y)‖ ^ 2)) atTop (nhds 0)) :
    Tendsto (fun n => modeSum m v (ψ n)) atTop
      (nhds (epsPairing (fun ι y => m.epsW (m.classOf ι) y) v F
        + muPairing (fun ι y => m.muW (m.classOf ι) y) v Q)) := by
  have hv1 : ContDiff ℝ 1 (fun z : ℝ × Space => v z.1 z.2) := hv.smooth.of_le (by norm_cast)
  have hψ1 : ∀ n, ContDiff ℝ 1 (fun z : ℝ × Space => ψ n z.1 z.2) := fun n => (hψ n).1.of_le (by norm_cast)
  have hcv : IsSquareField (fun σ y => curlVec (fderiv ℝ (v σ) y)) :=
    SmoothWeightSplit.curl_square_of_fderiv hv1 hv.periodic (SmoothWeightSplit.perturbation_fderiv_sq hv)
  have hcF : IsSquareField (fun σ y => curlVec (fderiv ℝ (F σ) y)) :=
    SmoothWeightSplit.curl_square_of_fderiv hF hFp hFd
  have hcψ : ∀ n, IsSquareField (fun σ y => curlVec (fderiv ℝ (ψ n σ) y)) := fun n =>
    PairingSplitInternal.curl_square (hψ1 n) (hψ n).2.1 (hψ n).2.2.1
  have hsv := SmoothWeightSplit.scaledField_square hv
  have hQs := PairingSplitInternal.square_of_solenoidal hQ
  have hψs : ∀ n, IsSquareField (ψ n) := fun n => PairingSplitInternal.testField_square (hψ n)
  obtain ⟨B, hB⟩ := hm.muW_decay
  have hwE : ∀ ι y, |(fun ι y => m.epsW (m.classOf ι) y) ι y| ≤ epsSup := fun ι y => hm.epsW_le _ y
  have hwEm : ∀ ι, Measurable ((fun ι y => m.epsW (m.classOf ι) y) ι) := fun ι => by
    obtain ⟨K, hK⟩ := hm.epsW_increment (m.classOf ι)
    exact hK.continuous.measurable
  have hwM : ∀ ι y, |(fun ι y => m.muW (m.classOf ι) y * (1 + ‖y‖)) ι y| ≤ 2 * B := fun ι y => by
    show |m.muW (m.classOf ι) y * (1 + ‖y‖)| ≤ 2 * B
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖y‖), mul_comm]
    exact SmoothWeightSplit.one_add_norm_mul_le (f := fun y => |m.muW (m.classOf ι) y|)
      (fun y => abs_nonneg _) (fun y => ⟨(hB _ y).1, (hB _ y).2.1⟩) y
  have hwMm : ∀ ι, Measurable ((fun ι y => m.muW (m.classOf ι) y * (1 + ‖y‖)) ι) := fun ι => by
    obtain ⟨K, hK⟩ := hm.muW_increment (m.classOf ι)
    exact (hK.continuous.mul (continuous_const.add continuous_norm)).measurable
  obtain ⟨KE, hKE⟩ := weightedMode_bound hPars _ hwEm hwE hcv
  obtain ⟨KM, hKM⟩ := weightedMode_bound hPars _ hwMm hwM hsv
  have tE := tendsto_tsum_of_tsum_abs_sub_le (fun n => (hKE _ _ (hcψ n) hcF).1) (hKE _ _ hcF hcF).1
    (fun n => (hKE _ _ (hcψ n) hcF).2.1) (fun n => (hKE _ _ (hcψ n) hcF).2.2)
    (by simpa only [mul_zero] using (tendsto_sqrt_toReal_zero h2).const_mul KE)
  have tM := tendsto_tsum_of_tsum_abs_sub_le (fun n => (hKM _ _ (hψs n) hQs).1) (hKM _ _ hQs hQs).1
    (fun n => (hKM _ _ (hψs n) hQs).2.1) (fun n => (hKM _ _ (hψs n) hQs).2.2)
    (by simpa only [mul_zero] using (tendsto_sqrt_toReal_zero h1).const_mul KM)
  have lE : epsPairing (fun ι y => m.epsW (m.classOf ι) y) v F
      = ∑' ι, weightedModeTerm (fun ι y => m.epsW (m.classOf ι) y)
          (fun s x => curlVec (fderiv ℝ (v s) x)) (fun s x => curlVec (fderiv ℝ (F s) x)) ι :=
    tsum_congr fun ι => epsTerm_eq m hv1 hF ι
  have lM : muPairing (fun ι y => m.muW (m.classOf ι) y) v Q
      = ∑' ι, weightedModeTerm (fun ι y => m.muW (m.classOf ι) y * (1 + ‖y‖))
          (scaledField v) Q ι :=
    tsum_congr fun ι => muTerm_eq m v Q ι
  have hsplit : ∀ n, modeSum m v (ψ n)
      = (∑' ι, weightedModeTerm (fun ι y => m.epsW (m.classOf ι) y)
          (fun s x => curlVec (fderiv ℝ (v s) x)) (fun s x => curlVec (fderiv ℝ (ψ n s) x)) ι)
        + ∑' ι, weightedModeTerm (fun ι y => m.muW (m.classOf ι) y * (1 + ‖y‖))
          (scaledField v) (ψ n) ι := by
    intro n
    rw [← (hKE _ _ (hcψ n) hcF).1.tsum_add (hKM _ _ (hψs n) hQs).1]
    refine tsum_congr fun ι => ?_
    have iE : Integrable (fun z : ℝ × Space => (Complex.I * (m.epsW (m.classOf ι) z.2 : ℂ)
        * cdot (curlOfGrad (modeGrad ι (gradField v) z.1 z.2))
          (curlOfGrad (modeGrad ι (gradField (ψ n)) z.1 z.2))).re)
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
      simp only [PairingSplitInternal.curlOfGrad_modeGrad hv1, PairingSplitInternal.curlOfGrad_modeGrad (hψ1 n)]
      exact integrable_weightedMode hPars _ hwEm hwE hcv (hcψ n) ι
    have iM : Integrable (fun z : ℝ × Space => (Complex.I * (m.muW (m.classOf ι) z.2 : ℂ)
        * cdot (modeVel ι v z.1 z.2) (modeVel ι (ψ n) z.1 z.2)).re)
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
      simp only [mu_integrand_eq]
      exact integrable_weightedMode hPars _ hwMm hwM hsv (hψs n) ι
    rw [← epsTerm_eq m hv1 (hψ1 n) ι, ← muTerm_eq m v (ψ n) ι]
    unfold epsTerm muTerm
    rw [← integral_prod _ iE, ← integral_prod _ iM, ← integral_add iE iM]
    exact (integral_prod _ (iE.add iM)).symm
  rw [lE, lM]
  exact (tE.add tM).congr fun n => (hsplit n).symm

theorem solenoidal_multiplier_pairing_smooth (hPars : ModeSquareSumHolds) (hSolMode : SolenoidalModeHolds) {C : Type}
    (m : ModeWeights C) {P : ℝ} {b : FlowBounds C} {w : Space → ℝ} {W : ℝ → Space → Space}
    {w₀ epsSup epsGradSup ratio : ℝ} (hm : m.IsAdmissible P b w w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (hWd : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    {v : ℝ → Space → Space} (hv : IsSmoothPerturbation P v) {M Q : ℝ → Space → Space}
    (hM : m.IsMultiplierField v (gradField v) (secondDerivField v) M) (hQ : IsSolenoidalPartOf (smoothRight P W v) Q) :
    periodPairing Q M =
      (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (smoothRight P W v σ y) (-secondDerivTrace (secondDerivField v σ y)))
        + epsPairing (fun ι y => m.epsW (m.classOf ι) y) v (smoothRight P W v)
        + muPairing (fun ι y => m.muW (m.classOf ι) y) v Q := by
  have hFc := SmoothPairingClass.smoothRight_contDiff' hW hv
  have hFp := periodic_smoothRight _ _ _ hWp hv
  have hFs := SmoothPairingClass.smoothRight_square' hW hWp hWd hv
  have hFd := SmoothPairingClass.smoothRight_fderiv_sq hW hWp hWd hv
  obtain ⟨ψ, hψt, hL2, hcurl⟩ := SmoothWeightSplit.curlGraphDensityL2 hSolMode (smoothRight P W v) Q hFc hFp hFs.2.2 hFd hQ
  have hQs := PairingSplitInternal.square_of_solenoidal hQ
  have hMs : IsSquareField M := ⟨hM.1, hM.2.1, hM.2.2.1⟩
  have hψs : ∀ n, IsSquareField (ψ n) := fun n => PairingSplitInternal.testField_square (hψt n)
  have hLself := SmoothPairingClass.negSsp_solenoidal_self hv
  have hLs := PairingSplitInternal.square_of_solenoidal hLself
  have hseq : ∀ n, periodPairing M (ψ n) =
      periodPairing (fun σ y => -secondDerivTrace (secondDerivField v σ y)) (ψ n) + modeSum m v (ψ n) :=
    fun n => hM.2.2.2.2 (ψ n) (hψt n)
  have t1 := PairingSplitInternal.pairing_tendsto hMs hQs hψs hL2
  have t2 := PairingSplitInternal.pairing_tendsto hLs hQs hψs hL2
  have t3 := modeSum_tendsto_smooth hPars m hm hv hFc hFp hFd hQ ψ hψt hL2 hcurl
  have t5 : Tendsto (fun n => periodPairing M (ψ n)) atTop
      (nhds (periodPairing (fun σ y => -secondDerivTrace (secondDerivField v σ y)) Q
        + (epsPairing (fun ι y => m.epsW (m.classOf ι) y) v (smoothRight P W v)
          + muPairing (fun ι y => m.muW (m.classOf ι) y) v Q))) :=
    (t2.add t3).congr fun n => (hseq n).symm
  have hlim := tendsto_nhds_unique t1 t5
  have hL : periodPairing (fun σ y => -secondDerivTrace (secondDerivField v σ y)) Q =
      ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (smoothRight P W v σ y) (-secondDerivTrace (secondDerivField v σ y)) := by
    rw [PairingSplitInternal.pairing_comm hLs hQs]
    exact (PairingSplitInternal.pairing_eq_solenoidal hSolMode hFs hQ hLself).symm
  rw [PairingSplitInternal.pairing_comm hQs hMs, hlim, hL]
  ring

end Internal.SmoothModeSplit

theorem modePairingSplitSmoothHolds_of (hPars : ModeSquareSumHolds) (hSolMode : SolenoidalModeHolds) :
    ModePairingSplitSmoothHolds := by
  intro C m P b w W w₀ epsSup epsGradSup ratio hm hb hW hWp hWdiv hWdecay hwb v hv M Q hM hQ
  rw [PairingSplitInternal.pairing_eq_solenoidal hSolMode
    (Internal.SmoothPairingClass.smoothRight_square' hW hWp hWdecay hv) hQ
    (PairingSplitInternal.solenoidal_self_of_multiplier m hM)]
  exact Internal.SmoothModeSplit.solenoidal_multiplier_pairing_smooth hPars hSolMode m hm hW hWp hWdecay hv hM hQ

end Coercive

end Breakdown
