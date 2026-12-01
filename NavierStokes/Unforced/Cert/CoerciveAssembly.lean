/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveNodes
public import NavierStokes.Unforced.Cert.Nodes

/-!
# The coercive theorems assembled from the nodes of their proof

## Motivation

How do the lemmas behind the coercive estimate fit together? This module composes the node
propositions of the plan into the multiplier density statement, for mode weights and for piece
weights, and derives the multiplier inequality of a certificate from that statement and a rest
inequality; it is the assembly of the coercive chain, and the cell chain reaches it (question
`unforced`).

## The idea

The multiplier density statement says: for admissible weights and a profile `W`, every
perturbation `v` of the equations linearized at `W` with right side `F` has a multiplier field
`M` of controlled norm such that the gap `⟨F, M⟩ - c E - cμ N - Σ κᵢ ⟨actuatorᵢ, M⟩` is at
least the integral of a density: a sum over modes of quadratic forms in the amplitudes of `v`,
plus the stretch form. Here `E` is the weighted energy and `N` the frequency seminorm. The
statement follows from three nodes: the field `M` exists, the gap has a split lower bound for
every such field, and the absorption step. The second node is proved for smooth perturbations
from the pairing split, the energy identity, the base density and the estimates for the two
kinds of weights, and it passes to all perturbations by smooth approximation. For a
certificate, the density statement and a rest inequality give `MultiplierInequality`; the rest
inequality says that the integral of the density is at least
`c Σ κᵢ² - Σ κᵢ ⟨actuatorᵢ, M⟩ - c K² ‖F‖²_ball - t |pins|²`.

## Main results

* **all** `Breakdown.Coercive.multiplierDensity_of_field`: `ModeFieldExistsHolds`,
  `ModeDensityOfFieldHolds` and `ModeAbsorbStepHolds` imply `MultiplierDensityHolds`.
* **all** `Breakdown.Coercive.modeDensityOfField_of_passage`: `ModeDensityPassageHolds` and
  `SmoothApproximationHolds` imply `ModeDensityOfFieldHolds`.
* **all** `Breakdown.Coercive.multiplierDensityHolds_of_nodes`: 21 hypotheses, node
  propositions and implications between them, imply `MultiplierDensityHolds`.
* **all** `Breakdown.Coercive.pieceMultiplierDensityHolds_of_nodes`, with
  `Breakdown.Coercive.pieceMultiplierDensity_of_field` and
  `Breakdown.Coercive.pieceDensityOfField_of_passage`: the same for piece weights, with the
  conclusion `PieceMultiplierDensityHolds`.
* **all** `Breakdown.Coercive.modeAzimuthalGainHolds_of_nodes`,
  `Breakdown.Coercive.stretchMeanBoundHolds_of_nodes`: the compositions that give
  `ModeAzimuthalGainHolds` and `StretchMeanBoundHolds`.
* **all** `Breakdown.Coercive.multiplierInequality_of_densityHolds`: let `d` be certificate
  data whose profile is twice continuously differentiable, periodic, divergence free and
  decaying, whose weight is bounded above and whose actuators are measurable, periodic and
  square integrable. Let `m p` be admissible mode weights with the constants `c`, `cμ`, and
  `b p` valid bounds, for `p` in the box. If `MultiplierDensityHolds` holds and the rest
  inequality `hrest` holds for every perturbation and every multiplier field, then
  `MultiplierInequality d c cμ t a K` holds with
  `a = √((1 + epsSup + epsGradSup/√w₀)²/c + ratio/cμ)` and `w₀ = d.weight`.
* **all** `Breakdown.Coercive.multiplierInequality_of_pieceDensityHolds`: the same for piece
  weights with harmonic bounds, from `PieceMultiplierDensityHolds`.

## Relations

The node propositions are defined in `NavierStokes.Unforced.Cert.CoerciveNodes` and
`NavierStokes.Unforced.Cert.Nodes`, and `Breakdown.MultiplierInequality` in
`NavierStokes.Unforced.Cert.CoerciveStatement`. `NavierStokes.Unforced.Cert.CoerciveMain`
supplies the proofs of the nodes (`Breakdown.Coercive.multiplierDensityHolds_proof`,
`Breakdown.Coercive.pieceMultiplierDensityHolds_proof`) and states the results in the form of
the headline theorems, among them `Breakdown.ModeWeights.multiplier_density_proved` and
`Breakdown.ModeWeights.multiplierInequality_of_density_proved`.
`Breakdown.coerciveClause_of_multiplierInequality` then gives the coercive clause.

## What stays open

The theorems are compositions; the nodes are proved elsewhere. The multiplier inequality is
derived for given weights: that the weights are admissible, that the bounds of the profile are
valid and that the rest inequality `hrest` holds for all perturbations are hypotheses, which
this module does not prove.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

theorem multiplierDensity_of_field (hF : ModeFieldExistsHolds) (hD : ModeDensityOfFieldHolds)
    (hY : ModeAbsorbStepHolds) : MultiplierDensityHolds := by
  intro C m P b w k Γ W act w₀ epsSup epsGradSup ratio hm hb hW hWp hWdiv hWdecay hwb hactm hactp
    hact2 v G H g hv κ F hFm hFp hF2 hR
  obtain ⟨hfin, M, hMF, hnorm⟩ := hF m P b w Γ hm hwb v G H g hv
  exact ⟨M, hMF, hfin, hnorm, hY m P b w Γ W hm hb hW hWp hWdiv hWdecay hwb v G H g hv _
    (hD m P b w Γ W act hm hb hW hWp hWdiv hWdecay hwb hactm hactp hact2 v G H g hv κ F hFm hFp hF2 hR M hMF)⟩

theorem pieceMultiplierDensity_of_field (hF : PieceFieldExistsHolds) (hD : PieceDensityOfFieldHolds)
    (hY : PieceAbsorbStepHolds) : PieceMultiplierDensityHolds := by
  intro C nE nM m P h w k Γ W act w₀ epsSup epsGradSup ratio hm hW hWp hWdiv hWdecay hwb hactm hactp
    hact2 v G H g hv κ F hFm hFp hF2 hR
  obtain ⟨hfin, M, hMF, hnorm⟩ := hF m P h w Γ W hm hwb v G H g hv
  exact ⟨M, hMF, hfin, hnorm, hY m P h w Γ W hm hW hWp hWdiv hWdecay hwb v G H g hv _
    (hD m P h w Γ W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2 v G H g hv κ F hFm hFp hF2 hR M hMF)⟩

theorem modeDensityOfField_of_passage (hP : ModeDensityPassageHolds) (hA : SmoothApproximationHolds) :
    ModeDensityOfFieldHolds := by
  intro C m P b w k Γ W act w₀ epsSup epsGradSup ratio hm hb hW hWp hWdiv hWdecay hwb hactm hactp hact2
    v G H g hv κ F hFm hFp hF2 hR M hMF
  obtain ⟨u, hu⟩ := hA Γ P v G H g hv
  exact hP m P b w Γ W act hm hb hW hWp hWdiv hWdecay hwb hactm hactp hact2 v G H g hv u hu κ F hFm hFp hF2 hR
    M hMF

theorem pieceDensityOfField_of_passage (hP : PieceDensityPassageHolds) (hA : SmoothApproximationHolds) :
    PieceDensityOfFieldHolds := by
  intro C nE nM m P h w k Γ W act w₀ epsSup epsGradSup ratio hm hW hWp hWdiv hWdecay hwb hactm hactp hact2
    v G H g hv κ F hFm hFp hF2 hR M hMF
  obtain ⟨u, hu⟩ := hA Γ P v G H g hv
  exact hP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2 v G H g hv u hu κ F hFm hFp hF2 hR
    M hMF

theorem multiplierDensityHolds_of_nodes
    (hRot : AxialRotationHolds) (hTorus : TorusSquareSumHolds)
    (hPars : TorusSquareSumHolds → AxialRotationHolds → ModeSquareSumHolds)
    (hDer : AxialRotationHolds → ModeDerivativeHolds)
    (hRotM : AxialRotationHolds → ModeRotationHolds)
    (hProj : Cert.ProjectionHolds) (hTest : Cert.TestPairingHolds)
    (hSolenoidal : Cert.ProjectionHolds → Cert.TestPairingHolds → AxialRotationHolds → SolenoidalModeHolds)
    (hSP : SmoothPerturbationIsPerturbationHolds)
    (hI1 : EnergyIdentitySmoothHolds) (hI4 : CurlWeightIdentityDecayHolds)
    (hSsp : WeightedSumSecondPartialsPairingHolds)
    (hBase : ModeSquareSumHolds → CurlWeightIdentityDecayHolds → BaseDensitySmoothHolds)
    (hSplit : ModeSquareSumHolds → ModeDerivativeHolds → SolenoidalModeHolds → SmoothPerturbationIsPerturbationHolds →
      ModePairingSplitSmoothHolds)
    (hEps : ModeSquareSumHolds → ModeDerivativeHolds → ModeRotationHolds → SmoothPerturbationIsPerturbationHolds →
      WeightedSumSecondPartialsPairingHolds → ModeEpsEstimateSmoothHolds)
    (hMu : ModeSquareSumHolds → ModeDerivativeHolds → ModeRotationHolds → SolenoidalModeHolds →
      SmoothPerturbationIsPerturbationHolds → WeightedSumSecondPartialsPairingHolds → ModeMuEstimateSmoothHolds)
    (hSmooth : ModePairingSplitSmoothHolds → EnergyIdentitySmoothHolds → BaseDensitySmoothHolds →
      ModeEpsEstimateSmoothHolds → ModeMuEstimateSmoothHolds → SolenoidalModeHolds → ModeDensitySmoothHolds)
    (hField : ModeSquareSumHolds → ModeDerivativeHolds → ModeRotationHolds → SolenoidalModeHolds → ModeFieldExistsHolds)
    (hApprox : SmoothApproximationHolds)
    (hPass : ModeDensitySmoothHolds → ModeSquareSumHolds → ModeDerivativeHolds → ModeRotationHolds →
      ModeFieldExistsHolds → SolenoidalModeHolds → SmoothPerturbationIsPerturbationHolds → ModeDensityPassageHolds)
    (hAbsorb : ModeSquareSumHolds → ModeAbsorbStepHolds) :
    MultiplierDensityHolds := by
  have p1 : ModeSquareSumHolds := hPars hTorus hRot
  have d1 : ModeDerivativeHolds := hDer hRot
  have r1 : ModeRotationHolds := hRotM hRot
  have l1 : SolenoidalModeHolds := hSolenoidal hProj hTest hRot
  have f1 : ModeFieldExistsHolds := hField p1 d1 r1 l1
  have s1 : ModeDensitySmoothHolds := hSmooth (hSplit p1 d1 l1 hSP) hI1 (hBase p1 hI4) (hEps p1 d1 r1 hSP hSsp)
    (hMu p1 d1 r1 l1 hSP hSsp) l1
  exact @multiplierDensity_of_field f1
    (modeDensityOfField_of_passage (hPass s1 p1 d1 r1 f1 l1 hSP) hApprox) (hAbsorb p1)

theorem pieceMultiplierDensityHolds_of_nodes
    (hRot : AxialRotationHolds) (hTorus : TorusSquareSumHolds)
    (hPars : TorusSquareSumHolds → AxialRotationHolds → ModeSquareSumHolds)
    (hDer : AxialRotationHolds → ModeDerivativeHolds)
    (hRotM : AxialRotationHolds → ModeRotationHolds)
    (hProj : Cert.ProjectionHolds) (hTest : Cert.TestPairingHolds)
    (hSolenoidal : Cert.ProjectionHolds → Cert.TestPairingHolds → AxialRotationHolds → SolenoidalModeHolds)
    (hSP : SmoothPerturbationIsPerturbationHolds)
    (hI1 : EnergyIdentitySmoothHolds) (hI4 : CurlWeightIdentityDecayHolds)
    (hSsp : WeightedSumSecondPartialsPairingHolds)
    (hBase : ModeSquareSumHolds → CurlWeightIdentityDecayHolds → BaseDensitySmoothHolds)
    (hSplit : ModeSquareSumHolds → ModeDerivativeHolds → SolenoidalModeHolds → SmoothPerturbationIsPerturbationHolds →
      PiecePairingSplitSmoothHolds)
    (hEps : ModeSquareSumHolds → ModeDerivativeHolds → ModeRotationHolds → SmoothPerturbationIsPerturbationHolds →
      WeightedSumSecondPartialsPairingHolds → PieceEpsEstimateSmoothHolds)
    (hMu : ModeSquareSumHolds → ModeDerivativeHolds → ModeRotationHolds → SolenoidalModeHolds →
      SmoothPerturbationIsPerturbationHolds → WeightedSumSecondPartialsPairingHolds → PieceMuEstimateSmoothHolds)
    (hSmooth : PiecePairingSplitSmoothHolds → EnergyIdentitySmoothHolds → BaseDensitySmoothHolds →
      PieceEpsEstimateSmoothHolds → PieceMuEstimateSmoothHolds → SolenoidalModeHolds → PieceDensitySmoothHolds)
    (hField : ModeSquareSumHolds → ModeDerivativeHolds → ModeRotationHolds → SolenoidalModeHolds → PieceFieldExistsHolds)
    (hApprox : SmoothApproximationHolds)
    (hPass : PieceDensitySmoothHolds → ModeSquareSumHolds → ModeDerivativeHolds → ModeRotationHolds →
      PieceFieldExistsHolds → SolenoidalModeHolds → SmoothPerturbationIsPerturbationHolds → PieceDensityPassageHolds)
    (hAbsorb : ModeSquareSumHolds → PieceAbsorbStepHolds) :
    PieceMultiplierDensityHolds := by
  have p1 : ModeSquareSumHolds := hPars hTorus hRot
  have d1 : ModeDerivativeHolds := hDer hRot
  have r1 : ModeRotationHolds := hRotM hRot
  have l1 : SolenoidalModeHolds := hSolenoidal hProj hTest hRot
  have f1 : PieceFieldExistsHolds := hField p1 d1 r1 l1
  have s1 : PieceDensitySmoothHolds := hSmooth (hSplit p1 d1 l1 hSP) hI1 (hBase p1 hI4) (hEps p1 d1 r1 hSP hSsp)
    (hMu p1 d1 r1 l1 hSP hSsp) l1
  exact @pieceMultiplierDensity_of_field f1
    (pieceDensityOfField_of_passage (hPass s1 p1 d1 r1 f1 l1 hSP) hApprox) (hAbsorb p1)

theorem modeAzimuthalGainHolds_of_nodes (hRot : AxialRotationHolds)
    (hDer : AxialRotationHolds → ModeDerivativeHolds) (hRotM : AxialRotationHolds → ModeRotationHolds)
    (hGain : AxialRotationHolds → ModeDerivativeHolds → ModeRotationHolds → ModeAzimuthalGainHolds) :
    ModeAzimuthalGainHolds :=
  hGain hRot (hDer hRot) (hRotM hRot)

theorem stretchMeanBoundHolds_of_nodes (hRot : AxialRotationHolds) (hTorus : TorusSquareSumHolds)
    (hStretch : TorusSquareSumHolds → AxialRotationHolds → StretchMeanBoundHolds) :
    StretchMeanBoundHolds :=
  hStretch hTorus hRot

theorem multiplierInequality_of_densityHolds (hD : MultiplierDensityHolds) {k : ℕ} {d : CertificateData k}
    (hrad : ∀ i, 0 ≤ d.radius i)
    (hsmooth : ContDiff ℝ 2 (fun q : (Fin k → ℝ) × ℝ × Space => d.profile q.1 q.2.1 q.2.2))
    (hper : ∀ p, IsTimePeriodic (d.profile p))
    (hdiv : ∀ p ∈ d.box, ∀ σ y, divergenceAt (d.profile p σ) y = 0)
    (hdecay : ∀ p ∈ d.box, ∀ σ y, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (d.profile p σ) y‖ ≤ d.decay / (1 + ‖y‖) ^ (j + 1))
    (hwup : ∀ y, d.weightFn y ≤ d.weightMax)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => d.actuator i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (d.actuator i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) < ⊤)
    {C : Type} (m : (Fin k → ℝ) → ModeWeights C) (b : (Fin k → ℝ) → FlowBounds C)
    {c cμ t K epsSup epsGradSup ratio : ℝ}
    (hc : ∀ p ∈ d.box, (m p).c = c) (hcμ : ∀ p ∈ d.box, (m p).cμ = cμ) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hm : ∀ p ∈ d.box, (m p).IsAdmissible (d.period p) (b p) d.weightFn d.weight epsSup epsGradSup ratio)
    (hb : ∀ p ∈ d.box, (b p).IsValid (m p) (d.profile p))
    (hrest : ∀ p ∈ d.box, ∀ v G H g, IsPerturbation d.symmetries (d.period p) v G H g →
      ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
        AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
        periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
        IsRightSide (d.profile p) d.actuator κ v G g F →
        ∀ M, (m p).IsMultiplierField v G H M →
          (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
              (m p).densityNeg (d.period p) (b p) d.weightFn v G H (d.profile p) σ y) < ⊤ ∧
          ENNReal.ofReal (c * ∑ i, κ i ^ 2 - ∑ i, κ i * periodPairing (d.actuator i) M
              - c * K ^ 2 * periodBallNorm d.ballRadius F ^ 2
              - t * vecNorm (fun i => pinValue (d.pin i) G) ^ 2)
            + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
              (m p).densityNeg (d.period p) (b p) d.weightFn v G H (d.profile p) σ y
          ≤ (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
              (m p).densityPos (d.period p) (b p) d.weightFn v G H (d.profile p) σ y)
            + ENNReal.ofReal (-(c * ∑ i, κ i ^ 2 - ∑ i, κ i * periodPairing (d.actuator i) M
              - c * K ^ 2 * periodBallNorm d.ballRadius F ^ 2
              - t * vecNorm (fun i => pinValue (d.pin i) G) ^ 2))) :
    MultiplierInequality d c cμ t
      (Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt d.weight) ^ 2 / c + ratio / cμ)) K := by
  have hcen : d.center ∈ d.box := by
    constructor <;> intro i <;> simp [hrad i]
  have hc0 : 0 < c := hc d.center hcen ▸ (hm d.center hcen).c_pos
  have hcμ0 : 0 < cμ := hcμ d.center hcen ▸ (hm d.center hcen).cμ_pos
  refine ⟨hc0, hcμ0.le, ht, Real.sqrt_nonneg _, hK, ?_⟩
  intro p hp v G H g hv κ F hFm hFp hF2 hR
  have hWs : ContDiff ℝ 2 (fun z : ℝ × Space => d.profile p z.1 z.2) :=
    hsmooth.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨M, hMF, hfin, hnorm, hdens⟩ := hD (m p) (d.period p) (b p) d.weightFn
    d.symmetries (d.profile p) d.actuator (hm p hp) (hb p hp) hWs (hper p)
    (hdiv p hp) ⟨d.decay, hdecay p hp⟩ ⟨d.weightMax, hwup⟩ hactm hactp hact2
    v G H g hv κ F hFm hFp hF2 hR
  obtain ⟨hneg, hbm⟩ := hrest p hp v G H g hv κ F hFm hFp hF2 hR M hMF
  set n2 := ((m p).frequencySeminormSq (d.period p) v).toReal with hn2
  have hn20 : 0 ≤ n2 := ENNReal.toReal_nonneg
  refine ⟨M, Real.sqrt n2, hMF.1, hMF.2.2.1, Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [Real.sq_sqrt hn20]
    have e : (m p).multiplierConstant d.weight epsSup epsGradSup ratio
        = Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt d.weight) ^ 2 / c + ratio / cμ) := by
      unfold ModeWeights.multiplierConstant
      rw [hc p hp, hcμ p hp]
    rw [← e, ← hc p hp, ← hcμ p hp]
    exact hnorm
  · rw [Real.sq_sqrt hn20]
    have key := ModeWeights.le_of_ennreal_bounds hneg hdens hbm
    unfold ModeWeights.multiplierGap at key
    rw [hc p hp, hcμ p hp] at key
    linarith


theorem multiplierInequality_of_pieceDensityHolds (hD : PieceMultiplierDensityHolds) {k : ℕ} {d : CertificateData k}
    (hrad : ∀ i, 0 ≤ d.radius i)
    (hsmooth : ContDiff ℝ 2 (fun q : (Fin k → ℝ) × ℝ × Space => d.profile q.1 q.2.1 q.2.2))
    (hper : ∀ p, IsTimePeriodic (d.profile p))
    (hdiv : ∀ p ∈ d.box, ∀ σ y, divergenceAt (d.profile p σ) y = 0)
    (hdecay : ∀ p ∈ d.box, ∀ σ y, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (d.profile p σ) y‖ ≤ d.decay / (1 + ‖y‖) ^ (j + 1))
    (hwup : ∀ y, d.weightFn y ≤ d.weightMax)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => d.actuator i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (d.actuator i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) < ⊤)
    {C : Type} {nE nM : ℕ} (m : (Fin k → ℝ) → PieceWeights C nE nM)
    (hs : (Fin k → ℝ) → HarmonicBounds)
    {c cμ t K epsSup epsGradSup ratio : ℝ}
    (hc : ∀ p ∈ d.box, (m p).c = c) (hcμ : ∀ p ∈ d.box, (m p).cμ = cμ) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hm : ∀ p ∈ d.box, (m p).IsAdmissible (d.period p) (hs p) d.weightFn (d.profile p)
      d.weight epsSup epsGradSup ratio)
    (hrest : ∀ p ∈ d.box, ∀ v G H g, IsPerturbation d.symmetries (d.period p) v G H g →
      ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
        AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
        periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
        IsRightSide (d.profile p) d.actuator κ v G g F →
        ∀ M, (m p).IsMultiplierField v G H M →
          (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
              (m p).densityNeg (d.period p) (hs p) d.weightFn v G H (d.profile p) σ y) < ⊤ ∧
          ENNReal.ofReal (c * ∑ i, κ i ^ 2 - ∑ i, κ i * periodPairing (d.actuator i) M
              - c * K ^ 2 * periodBallNorm d.ballRadius F ^ 2
              - t * vecNorm (fun i => pinValue (d.pin i) G) ^ 2)
            + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
              (m p).densityNeg (d.period p) (hs p) d.weightFn v G H (d.profile p) σ y
          ≤ (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
              (m p).densityPos (d.period p) (hs p) d.weightFn v G H (d.profile p) σ y)
            + ENNReal.ofReal (-(c * ∑ i, κ i ^ 2 - ∑ i, κ i * periodPairing (d.actuator i) M
              - c * K ^ 2 * periodBallNorm d.ballRadius F ^ 2
              - t * vecNorm (fun i => pinValue (d.pin i) G) ^ 2))) :
    MultiplierInequality d c cμ t
      (Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt d.weight) ^ 2 / c + ratio / cμ)) K := by
  have hcen : d.center ∈ d.box := by
    constructor <;> intro i <;> simp [hrad i]
  have hc0 : 0 < c := hc d.center hcen ▸ (hm d.center hcen).c_pos
  have hcμ0 : 0 < cμ := hcμ d.center hcen ▸ (hm d.center hcen).cμ_pos
  refine ⟨hc0, hcμ0.le, ht, Real.sqrt_nonneg _, hK, ?_⟩
  intro p hp v G H g hv κ F hFm hFp hF2 hR
  have hWs : ContDiff ℝ 2 (fun z : ℝ × Space => d.profile p z.1 z.2) :=
    hsmooth.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨M, hMF, hfin, hnorm, hdens⟩ := hD (m p) (d.period p) (hs p)
    d.weightFn d.symmetries (d.profile p) d.actuator (hm p hp) hWs (hper p)
    (hdiv p hp) ⟨d.decay, hdecay p hp⟩ ⟨d.weightMax, hwup⟩ hactm hactp hact2
    v G H g hv κ F hFm hFp hF2 hR
  obtain ⟨hneg, hbm⟩ := hrest p hp v G H g hv κ F hFm hFp hF2 hR M hMF
  set n2 := ((m p).seminormSq (d.period p) v).toReal with hn2
  have hn20 : 0 ≤ n2 := ENNReal.toReal_nonneg
  refine ⟨M, Real.sqrt n2, hMF.1, hMF.2.2.1, Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [Real.sq_sqrt hn20]
    rw [← hc p hp, ← hcμ p hp]
    exact hnorm
  · rw [Real.sq_sqrt hn20]
    have key := ModeWeights.le_of_ennreal_bounds hneg hdens hbm
    unfold PieceWeights.multiplierGap at key
    rw [hc p hp, hcμ p hp] at key
    linarith


end Coercive

end Breakdown
