/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveAssembly
public import NavierStokes.Unforced.Cert.CoerciveRotation
public import NavierStokes.Unforced.Cert.CoerciveTorus
public import NavierStokes.Unforced.Cert.CoerciveSquareSum
public import NavierStokes.Unforced.Cert.CoerciveModeDerivative
public import NavierStokes.Unforced.Cert.CoerciveModeRotation
public import NavierStokes.Unforced.Cert.CoerciveSolenoidal
public import NavierStokes.Unforced.Cert.CoerciveTestDensityProof
public import NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof
public import NavierStokes.Unforced.Cert.CoerciveSmoothIsPerturbation
public import NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentity
public import NavierStokes.Unforced.Cert.CoerciveSmoothCurlWeight
public import NavierStokes.Unforced.Cert.CoerciveSmoothSumSecondPartialsPairing
public import NavierStokes.Unforced.Cert.CoerciveSmoothEps
public import NavierStokes.Unforced.Cert.CoerciveSmoothMu
public import NavierStokes.Unforced.Cert.CoerciveField
public import NavierStokes.Unforced.Cert.CoerciveSmoothApprox
public import NavierStokes.Unforced.Cert.CoerciveDensityPassage
public import NavierStokes.Unforced.Cert.CoerciveAbsorb
public import NavierStokes.Unforced.Cert.CoerciveSmoothPiecePairingSplit
public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEps
public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceMu
public import NavierStokes.Unforced.Cert.CoercivePieceField
public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassage
public import NavierStokes.Unforced.Cert.CoercivePieceAbsorb
public import NavierStokes.Unforced.Cert.CoerciveGain
public import NavierStokes.Unforced.Cert.CoerciveStretch
public import NavierStokes.Unforced.Cert.ProjectionSpec
public import NavierStokes.Unforced.Cert.TestPairing
public import NavierStokes.Unforced.Cert.CoerciveSmoothBase
public import NavierStokes.Unforced.Cert.CoerciveSmoothPairingSplit
public import NavierStokes.Unforced.Cert.CoerciveSmoothDensity
public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceDensity
import PDE.Analysis.Complex.Definitions

/-!
# The coercive theorems for mode weights and for piece weights, with all nodes closed

The coercive estimate of a certificate is reduced here to inequalities for weights attached to
modes, with every node of the chain proved. `Breakdown.ModeWeights.multiplier_density_proved` says:
for admissible weights and valid bounds of the profile `W`, every perturbation with right side `F`
has a multiplier field `M` with `∫∫ densityPos + gap⁻ ≤ gap⁺ + ∫∫ densityNeg`. Here `gap` is
`multiplierGap`, `W` is `C²`, periodic, divergence free and decaying, and
`Breakdown.PieceWeights.piece_multiplier_density_proved` is the same for piece weights. The library
contains no weights, so these are implications, and `NavierStokes.Unforced.Solution` exports them.

## Motivation

The coercive estimate of a certificate is a statement about every perturbation of the
linearized equation. The coercive theorems reduce it to inequalities for weights attached to
modes (question `unforced`). This module is the end of that chain: it feeds the proofs of the
nodes into the assembly and states the theorems that the solution file exports. The coercive
and the cell chains reach it.

## The idea

Each lemma of the plan is a proposition named `...Holds` in
`NavierStokes.Unforced.Cert.CoerciveNodes`, and each proof module proves one of them from
others. The assembly theorem `multiplierDensityHolds_of_nodes` has twenty-one hypotheses of
this kind. Here they are supplied: the rotations about the axis, the sum of squares over the
modes, the modes of weak derivatives, the rule under rotations, the solenoidal part, the
identities and the estimates for smooth perturbations, the existence of the multiplier field,
the smooth approximation, the passage to the limit and the absorption step. The same is done
for weights made of finitely many pieces. The results are then stated again with explicit
hypotheses.

The main statement is the density inequality. Let the weights be admissible and the bounds of
the profile `W` valid. Then for every perturbation `v` with right side `F` and multipliers `κ`
there is a multiplier field `M`, equal to `-Δv` plus weighted sums over the modes, with
`‖M‖ ≤ C √(c E + cμ S)`, where `E` is the weighted energy and `S` the square of the frequency
seminorm, and `∫ D⁺ + gap⁻ ≤ gap⁺ + ∫ D⁻`. Here
`gap = ⟨F, M⟩ - c E - cμ S - Σ κᵢ ⟨actᵢ, M⟩`, and `D` is the sum over the modes of quadratic
forms in five mode amplitudes, plus the stretch form; `D⁺` and `D⁻` are the sums of the
positive and of the negative parts of its terms. When `∫ D⁻` is finite this implies
`gap ≥ ∫ D`.

## Main results

* **all** `Breakdown.ModeWeights.multiplier_density_proved`: the density inequality for mode
  weights. Hypotheses: `m.IsAdmissible`, `b.IsValid m W`, `W` twice continuously differentiable,
  of period one, divergence free, with `|∇ʲW| ≤ D/(1 + |y|)^(j+1)` for `j ≤ 2`; the weight `w`
  bounded; the actuators measurable, periodic and square integrable over a period.
* **all** `Breakdown.PieceWeights.piece_multiplier_density_proved`: the same for piece weights
  with `m.IsAdmissible P h w W`, with the seminorm `seminormSq`.
* **all** `Breakdown.ModeWeights.multiplierInequality_of_density_proved`,
  `Breakdown.PieceWeights.multiplierInequality_of_pieceDensity_proved`: for certificate data
  `d` whose profile, weight and actuators have the structural properties, with admissible
  weights for every parameter of the box and constants `c`, `cμ`, and with the hypothesis
  `hrest`, the structure `MultiplierInequality d c cμ t a K` holds with
  `a = √((1 + epsSup + epsGradSup/√w₀)²/c + ratio/cμ)`. The hypothesis `hrest` says, for every
  perturbation and multiplier field: `∫ D⁻` is finite and `∫ D` is at least
  `c Σκᵢ² - Σ κᵢ ⟨actᵢ, M⟩ - c K² ‖F‖²_ball - t |pins|²`.
* **all** `Breakdown.ModeWeights.mode_azimuthal_gain_proved`: for every perturbation and mode
  `(m, n)` with `|n| ≥ 2`, almost everywhere `(|n| - 1)²/r² |v_ι|² ≤ |G_ι|²` and
  `(|n| - 2)²/r² |G_ι|² ≤ |H_ι|²`.
* **all** `Breakdown.ModeWeights.stretch_mean_bound_proved`: let the bounds be valid for a
  twice continuously differentiable, divergence-free `W`, and let the length function `m.len`
  be positive. Then for every perturbation and almost every `y`, minus the integral of the
  stretch form over one period and over all rotations of `y` is at most `2π` times the sum
  over the modes of the positive parts of `stretchCharge` at the time zero.
* **all** `Breakdown.Coercive.multiplierDensityHolds_proof`,
  `Breakdown.Coercive.pieceMultiplierDensityHolds_proof`,
  `Breakdown.Coercive.modeAzimuthalGainHolds_proof`,
  `Breakdown.Coercive.stretchMeanBoundHolds_proof`: the four end propositions of the nodes.
* **all** `Breakdown.Coercive.modeSquareSumHolds_proved`,
  `Breakdown.Coercive.projectionHolds_of_spec`: the sum of squares over the modes, and the
  proposition `Cert.ProjectionHolds` (the projection `solProj` exists, has norm at most one,
  is adjoint to the inclusion `toPhysH` and inverts it), both without hypotheses.

## Relations

The module uses `Breakdown.Coercive.multiplierDensityHolds_of_nodes`,
`Breakdown.Coercive.pieceMultiplierDensityHolds_of_nodes` and
`Breakdown.Coercive.multiplierInequality_of_densityHolds` of
`NavierStokes.Unforced.Cert.CoerciveAssembly`, and one proof module for each node. The six
theorems named `..._proved` are the bodies of the theorems of the same names without the
suffix in `NavierStokes.Unforced.Solution`. `Breakdown.coerciveClause_of_multiplierInequality`
turns `MultiplierInequality` into the coercive clause of a certificate.
`NavierStokes.Unforced.CertCell.PinHalfPlane` uses `Breakdown.Coercive.modeSquareSumHolds_proved`.

## What stays open

These theorems do not prove the coercive estimate. They assume admissible weights, valid bounds
of the profile and the inequality `hrest`, which still quantifies over all perturbations. The
library proves no instance of `hrest` and contains no weights. For the second form of a
certificate the analogous rest clause is derived from a cell system in the cell layer.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

theorem projectionHolds_of_spec : Cert.ProjectionHolds :=
  ⟨Cert.exists_projSpec, Cert.norm_solProj_le, Cert.inner_solProj, Cert.solProj_toPhysH⟩

theorem modeSquareSumHolds_proved : ModeSquareSumHolds :=
  modeSquareSumHolds_of torusSquareSumHolds_proof axialRotationHolds_proof

theorem multiplierDensityHolds_proof : MultiplierDensityHolds :=
  multiplierDensityHolds_of_nodes axialRotationHolds_proof torusSquareSumHolds_proof
    modeSquareSumHolds_of
    (fun r => modeDerivativeHolds_of r perturbationLocalIntegrabilityHolds_proof)
    (fun r => modeRotationHolds_of r perturbationLocalIntegrabilityHolds_proof)
    projectionHolds_of_spec Cert.testPairingHolds_proof
    (fun _ _ r => solenoidalModeHolds_of r gradSolenoidalDensityHolds_proof)
    smoothPerturbationIsPerturbationHolds_proof energyIdentitySmoothHolds_proof
    curlWeightIdentityDecayHolds_proof weightedSumSecondPartialsPairingHolds_proof
    baseDensitySmoothHolds_of
    (fun p _ l _ => modePairingSplitSmoothHolds_of p l)
    (fun p _ _ s l => modeEpsEstimateSmoothHolds_of p s l)
    modeMuEstimateSmoothHolds_of
    (modeDensitySmoothHolds_of modeSquareSumHolds_proved)
    (fun p d r _ => modeFieldExistsHolds_of p d r perturbationLocalSquareIntegrabilityHolds_proof)
    smoothApproximationHolds_proof
    modeDensityPassageHolds_of
    modeAbsorbStepHolds_of

theorem pieceMultiplierDensityHolds_proof : PieceMultiplierDensityHolds :=
  pieceMultiplierDensityHolds_of_nodes axialRotationHolds_proof torusSquareSumHolds_proof
    modeSquareSumHolds_of
    (fun r => modeDerivativeHolds_of r perturbationLocalIntegrabilityHolds_proof)
    (fun r => modeRotationHolds_of r perturbationLocalIntegrabilityHolds_proof)
    projectionHolds_of_spec Cert.testPairingHolds_proof
    (fun _ _ r => solenoidalModeHolds_of r gradSolenoidalDensityHolds_proof)
    smoothPerturbationIsPerturbationHolds_proof energyIdentitySmoothHolds_proof
    curlWeightIdentityDecayHolds_proof weightedSumSecondPartialsPairingHolds_proof
    baseDensitySmoothHolds_of
    (fun p _ l _ => piecePairingSplitSmoothHolds_of p l)
    pieceEpsEstimateSmoothHolds_of
    pieceMuEstimateSmoothHolds_of
    (pieceDensitySmoothHolds_of modeSquareSumHolds_proved)
    (fun p d r _ => pieceFieldExistsHolds_of p d r)
    smoothApproximationHolds_proof
    pieceDensityPassageHolds_of
    (fun p => pieceAbsorbStepHolds_of p perturbationSecondDerivBoundHolds_proof
      perturbationLocalSquareIntegrabilityHolds_proof)

theorem modeAzimuthalGainHolds_proof : ModeAzimuthalGainHolds :=
  modeAzimuthalGainHolds_of_nodes axialRotationHolds_proof
    (fun r => modeDerivativeHolds_of r perturbationLocalIntegrabilityHolds_proof)
    (fun r => modeRotationHolds_of r perturbationLocalIntegrabilityHolds_proof)
    modeAzimuthalGainHolds_proof_of

theorem stretchMeanBoundHolds_proof : StretchMeanBoundHolds :=
  stretchMeanBoundHolds_of_nodes axialRotationHolds_proof torusSquareSumHolds_proof
    (fun t r => stretchMeanBoundHolds_proof_of t r perturbationLocalSquareIntegrabilityHolds_proof)

end Coercive

namespace ModeWeights

variable {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (w : Space → ℝ)

theorem multiplier_density_proved {k : ℕ} (Γ : Set Symmetry) (W : ℝ → Space → Space)
    (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P b w w₀ epsSup epsGradSup ratio) (hb : b.IsValid m W)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hwb : ∃ B, ∀ y, w y ≤ B)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (act i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤) :
    ∀ v G H g, IsPerturbation Γ P v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide W act κ v G g F →
      ∃ M, m.IsMultiplierField v G H M ∧
        m.frequencySeminormSq P v < ⊤ ∧
        periodNorm M ≤ m.multiplierConstant w₀ epsSup epsGradSup ratio
          * Real.sqrt (m.c * weightedEnergy w G H + m.cμ * (m.frequencySeminormSq P v).toReal) ∧
        (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, m.densityPos P b w v G H W σ y)
            + ENNReal.ofReal (-m.multiplierGap P w act v G H κ F M)
          ≤ ENNReal.ofReal (m.multiplierGap P w act v G H κ F M)
            + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, m.densityNeg P b w v G H W σ y := by
  exact Coercive.multiplierDensityHolds_proof m P b w Γ W act hm hb hW hWp hWdiv hWdecay hwb hactm hactp
    hact2

theorem mode_azimuthal_gain_proved (Γ : Set Symmetry) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (g : ℝ → Space → Space) (hv : IsPerturbation Γ P v G H g) (ι : ℤ × ℤ) (hk : 2 ≤ |ι.2|) :
    ∀ᵐ z : ℝ × Space,
      ((|ι.2| : ℝ) - 1) ^ 2 / cylRadius z.2 ^ 2 * cnormSq (modeVel ι v z.1 z.2)
          ≤ cnormSq (modeGrad ι G z.1 z.2) ∧
        ((|ι.2| : ℝ) - 2) ^ 2 / cylRadius z.2 ^ 2 * cnormSq (modeGrad ι G z.1 z.2)
          ≤ cnormSq (modeSecondDeriv ι H z.1 z.2) := by
  exact Coercive.modeAzimuthalGainHolds_proof P Γ v G H g hv ι hk

theorem stretch_mean_bound_proved (Γ : Set Symmetry) (W : ℝ → Space → Space) (hb : b.IsValid m W)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hlen : ∀ y, 0 < m.len y) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (g : ℝ → Space → Space) (hv : IsPerturbation Γ P v G H g) :
    ∀ᵐ y : Space,
      ENNReal.ofReal (-∫ σ in Set.Icc (0 : ℝ) 1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          stretchForm W v G σ (axialRot φ y))
        ≤ ENNReal.ofReal (2 * Real.pi) * ∑' ι : ℤ × ℤ, ENNReal.ofReal (m.stretchCharge b v G ι 0 y) := by
  exact Coercive.stretchMeanBoundHolds_proof m P b Γ W hb hW hWdiv hlen v G H g hv

theorem multiplierInequality_of_density_proved {k : ℕ} {d : CertificateData k}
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
  exact Coercive.multiplierInequality_of_densityHolds Coercive.multiplierDensityHolds_proof hrad hsmooth hper hdiv
    hdecay hwup hactm hactp hact2 m b hc hcμ ht hK hm hb hrest

end ModeWeights

namespace PieceWeights

variable {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
  (w : Space → ℝ)

theorem piece_multiplier_density_proved {k : ℕ} (Γ : Set Symmetry) (W : ℝ → Space → Space)
    (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hwb : ∃ B, ∀ y, w y ≤ B)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (act i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤) :
    ∀ v G H g, IsPerturbation Γ P v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide W act κ v G g F →
      ∃ M, m.IsMultiplierField v G H M ∧
        m.seminormSq P v < ⊤ ∧
        periodNorm M ≤ Real.sqrt ((1 + epsSup + epsGradSup / Real.sqrt w₀) ^ 2 / m.c + ratio / m.cμ)
          * Real.sqrt (m.c * weightedEnergy w G H + m.cμ * (m.seminormSq P v).toReal) ∧
        (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, m.densityPos P h w v G H W σ y)
            + ENNReal.ofReal (-m.multiplierGap P w act v G H κ F M)
          ≤ ENNReal.ofReal (m.multiplierGap P w act v G H κ F M)
            + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, m.densityNeg P h w v G H W σ y := by
  exact Coercive.pieceMultiplierDensityHolds_proof m P h w Γ W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2

theorem multiplierInequality_of_pieceDensity_proved {k : ℕ} {d : CertificateData k}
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
  exact Coercive.multiplierInequality_of_pieceDensityHolds Coercive.pieceMultiplierDensityHolds_proof hrad hsmooth
    hper hdiv hdecay hwup hactm hactp hact2 m hs hc hcμ ht hK hm hrest

end PieceWeights

end Breakdown
