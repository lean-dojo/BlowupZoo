/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassageRight
public import NavierStokes.Unforced.Cert.CoerciveDensityPassageEnergy
public import NavierStokes.Unforced.Cert.CoerciveDensityPassagePairing
public import NavierStokes.Unforced.Cert.CoerciveFrequencySeminormBound
public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassageMeasurable
public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassageRest
public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassageMultiplier
public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassageSubsequence

/-!
# The lower bound for piece weights passes from smooth perturbations to all perturbations

## Motivation

The split lower bound of the gap is known for smooth perturbations. A perturbation has only
weak derivatives. This module shows that the bound survives the limit along a smooth
approximation, which is the proposition `PieceDensityPassageHolds`. It serves the coercive
estimate of a certificate (question `unforced`), and it is the end of the family of modules on
the passage for piece weights; the coercive and cell chains reach it.

## The idea

Let `u_n` be a smooth approximation of the perturbation `v`: the gradients and the second
derivatives converge in `L²` over one period, the velocities in `L²` with the weight
`1/(1 + |y|)²`, and the transport fields in `L²`. Choose a multiplier field `M_n` for each
`u_n`. Three facts are combined.

1. The gaps converge. The right sides `F_n = smoothRight(u_n) + Σ κᵢ actᵢ` converge in `L²` to
   the right side computed from the weak fields of `v` (`rightSideLimit`), which pairs with `M`
   as `F` does. The multiplier fields converge, `‖M_n - M‖ → 0`. So `⟨F_n, M_n⟩ → ⟨F, M⟩` and
   `⟨actᵢ, M_n⟩ → ⟨actᵢ, M⟩`. The weighted energies and the seminorms converge as well.
2. Along a subsequence the integrals of the negative parts of the bound converge to a finite
   limit, and the positive parts satisfy `L(v) ≤ liminf L(u_n)` almost everywhere.
3. The lemma `isSplitLowerBound_of_liminf`, which is Fatou's lemma, gives the bound for `v`.

Each internal theorem of this module restates a result of another module of the family under
one common list of hypotheses.

## Main results

In all statements the piece weights are admissible for the profile `W`, which is twice
continuously differentiable, of period one, divergence free and decaying; the weight is
bounded; `v` is a perturbation with a smooth approximation `u`. The statements assume the
propositions `ModeSquareSumHolds`, `ModeDerivativeHolds`, `ModeRotationHolds`,
`PieceFieldExistsHolds`, `SolenoidalModeHolds` and `SmoothPerturbationIsPerturbationHolds`.

* **all** `Breakdown.Coercive.pieceDensityPassageHolds_of`: from these propositions and
  `PieceDensitySmoothHolds`, the proposition `PieceDensityPassageHolds`: for every right side
  `F` with multipliers `κ` and every multiplier field `M` of `v`,
  `IsSplitLowerBound (multiplierGap …) piecePos pieceRest pieceBlock (stretchForm W v G)`.
* **all** `Breakdown.Coercive.PieceDensityPassage.Internal.gap_tendsto`: for multiplier fields
  `M_n` of the approximants, the gaps of `u_n` converge to the gap of `v`.
* **all** `Breakdown.Coercive.PieceDensityPassage.Internal.right_pairing_tendsto`,
  `Breakdown.Coercive.PieceDensityPassage.Internal.action_pairing_tendsto`:
  `⟨F_n, M_n⟩ → ⟨F, M⟩` and `⟨actᵢ, M_n⟩ → ⟨actᵢ, M⟩`.
* **all** `Breakdown.Coercive.PieceDensityPassage.Internal.energy_tendsto`,
  `Breakdown.Coercive.PieceDensityPassage.Internal.seminorm_tendsto`: the weighted energies and
  the seminorms `seminormSq` of `u_n` converge to those of `v`.
* **all** `Breakdown.Coercive.PieceDensityPassage.Internal.smoothRight_tendsto`,
  `Breakdown.Coercive.PieceDensityPassage.Internal.rightSide_pairing_eq`,
  `Breakdown.Coercive.PieceDensityPassage.Internal.rightSideLimit_memL2`,
  `Breakdown.Coercive.PieceDensityPassage.Internal.smoothRight_memL2`: `F_n → rightSideLimit` in
  `L²` over one period; `⟨F, M⟩ = ⟨rightSideLimit, M⟩`; both right sides are measurable and
  square integrable.
* **all** `Breakdown.Coercive.PieceDensityPassage.Internal.left_measurable`: the measurability
  of the positive parts for a smooth perturbation.

## Relations

The module uses `Breakdown.Coercive.Internal.PassageLimit.isSplitLowerBound_of_liminf` of
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageLimit`,
`Breakdown.Coercive.Internal.PieceDensityPassageMultiplier.multiplier_tendsto_of`,
`Breakdown.Coercive.Internal.PieceDensityPassageSubsequence.subsequence_limits_of`,
`Breakdown.Coercive.Internal.PieceDensityPassageRest.right_finite_of`, and the modules
`NavierStokes.Unforced.Cert.CoerciveDensityPassageEnergy`,
`NavierStokes.Unforced.Cert.CoerciveDensityPassagePairing` and
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminormBound`.
`NavierStokes.Unforced.Cert.CoerciveMain` feeds `Breakdown.Coercive.pieceDensityPassageHolds_of`
into the assembly, together with a proof of `Breakdown.Coercive.SmoothApproximationHolds`.

## What stays open

The passage is for a given smooth approximation and given piece weights. That every
perturbation has a smooth approximation is proved in other modules. That the weights are
admissible is a hypothesis, which a certificate supplies.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

open Internal.PassageLimit

namespace PieceDensityPassage

namespace Internal

theorem rightSideLimit_memL2 (_hPars : ModeSquareSumHolds) (_hDer : ModeDerivativeHolds) (_hRot : ModeRotationHolds)
    (_hField : PieceFieldExistsHolds) (_hSolenoidal : SolenoidalModeHolds) (_hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (_hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (_hWp : IsTimePeriodic W)
    (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (_hwb : ∃ B, ∀ y, w y ≤ B)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (_hactp : ∀ i, IsTimePeriodic (act i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space) (hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u)
    (κ : Fin k → ℝ) (F M : ℝ → Space → Space)
    (_hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) (_hFp : IsTimePeriodic F)
    (_hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤) (_hR : IsRightSide W act κ v G g F)
    (_hMF : m.IsMultiplierField v G H M) :
    AEStronglyMeasurable (fun z : ℝ × Space => (rightSideLimit W act κ v G H g) z.1 z.2) volume ∧
      periodLIntegral (fun σ y => ‖(rightSideLimit W act κ v G H g) σ y‖ ^ 2) < ⊤ := by
  exact Breakdown.Coercive.Internal.PassageLimit.rightSideLimit_memL2 κ hv hW hWdecay hactm hact2 (weightedVelocity_lt_top hv hu)

theorem smoothRight_memL2 (_hPars : ModeSquareSumHolds) (_hDer : ModeDerivativeHolds) (_hRot : ModeRotationHolds)
    (_hField : PieceFieldExistsHolds) (_hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (_hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (_hWp : IsTimePeriodic W)
    (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (_hwb : ∃ B, ∀ y, w y ≤ B)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (_hactp : ∀ i, IsTimePeriodic (act i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space) (_hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u)
    (κ : Fin k → ℝ) (F M : ℝ → Space → Space)
    (_hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) (_hFp : IsTimePeriodic F)
    (_hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤) (_hR : IsRightSide W act κ v G g F)
    (_hMF : m.IsMultiplierField v G H M) (n : ℕ) :
    AEStronglyMeasurable (fun z : ℝ × Space => (fun σ y => smoothRight P W (u n) σ y + ∑ i, κ i • act i σ y) z.1 z.2) volume ∧
      periodLIntegral (fun σ y => ‖(fun σ y => smoothRight P W (u n) σ y + ∑ i, κ i • act i σ y) σ y‖ ^ 2) < ⊤ := by
  exact Breakdown.Coercive.Internal.PassageLimit.smoothRight_memL2 κ hSP (hu.1 n) hW hWdecay hactm hact2

theorem smoothRight_tendsto (_hPars : ModeSquareSumHolds) (_hDer : ModeDerivativeHolds) (_hRot : ModeRotationHolds)
    (_hField : PieceFieldExistsHolds) (_hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (_hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (_hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (_hWp : IsTimePeriodic W)
    (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (_hwb : ∃ B, ∀ y, w y ≤ B)
    (_hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (_hactp : ∀ i, IsTimePeriodic (act i))
    (_hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space) (hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u)
    (κ : Fin k → ℝ) (F M : ℝ → Space → Space)
    (_hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) (_hFp : IsTimePeriodic F)
    (_hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤) (_hR : IsRightSide W act κ v G g F)
    (_hMF : m.IsMultiplierField v G H M) :
    Tendsto (fun n => periodLIntegral (fun σ y => ‖(fun σ y => smoothRight P W (u n) σ y + ∑ i, κ i • act i σ y) σ y - (rightSideLimit W act κ v G H g) σ y‖ ^ 2)) atTop (𝓝 0) := by
  exact Breakdown.Coercive.Internal.PassageLimit.smoothRight_tendsto κ hSP hv hu hWdecay

theorem rightSide_pairing_eq (_hPars : ModeSquareSumHolds) (_hDer : ModeDerivativeHolds) (_hRot : ModeRotationHolds)
    (_hField : PieceFieldExistsHolds) (hSolenoidal : SolenoidalModeHolds) (_hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (_hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (_hwb : ∃ B, ∀ y, w y ≤ B)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (act i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space) (hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u)
    (κ : Fin k → ℝ) (F M : ℝ → Space → Space)
    (hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) (hFp : IsTimePeriodic F)
    (hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤) (hR : IsRightSide W act κ v G g F)
    (hMF : m.IsMultiplierField v G H M) :
    periodPairing F M = periodPairing (rightSideLimit W act κ v G H g) M := by
  exact Breakdown.Coercive.Internal.DensityPassage.pairing_rightSideLimit_eq hSolenoidal κ hv hW hWp hWdecay hactm hactp
    hact2 (Breakdown.Coercive.Internal.PassageLimit.weightedVelocity_lt_top hv hu) hFm hFp hF2 hR hMF.1 hMF.2.1 hMF.2.2.1 hMF.2.2.2.1

theorem energy_tendsto (_hPars : ModeSquareSumHolds) (_hDer : ModeDerivativeHolds) (_hRot : ModeRotationHolds)
    (_hField : PieceFieldExistsHolds) (_hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (_hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (_hWp : IsTimePeriodic W)
    (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (_hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hwb : ∃ B, ∀ y, w y ≤ B)
    (_hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (_hactp : ∀ i, IsTimePeriodic (act i))
    (_hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space) (hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u)
    (κ : Fin k → ℝ) (F M : ℝ → Space → Space)
    (_hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) (_hFp : IsTimePeriodic F)
    (_hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤) (_hR : IsRightSide W act κ v G g F)
    (_hMF : m.IsMultiplierField v G H M) :
    Tendsto (fun n => weightedEnergy w (gradField (u n)) (secondDerivField (u n))) atTop
      (𝓝 (weightedEnergy w G H)) := by
  obtain ⟨B, hB⟩ := hwb
  exact Breakdown.Coercive.weightedEnergy_tendsto (B := B) hm.weight_measurable
    (fun y => hm.weight_pos.le.trans (hm.weight_lower y)) hB hv.measurable_gradient hv.measurable_secondDeriv
    (fun n => (hSP P (u n) (hu.1 n)).measurable_gradient) (fun n => (hSP P (u n) (hu.1 n)).measurable_secondDeriv)
    hv.gradient_finite hv.sumSecondPartials_finite hu.2.1 hu.2.2.1

theorem seminorm_tendsto (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds) (hRot : ModeRotationHolds)
    (_hField : PieceFieldExistsHolds) (_hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (_hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (_hWp : IsTimePeriodic W)
    (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (_hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (_hwb : ∃ B, ∀ y, w y ≤ B)
    (_hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (_hactp : ∀ i, IsTimePeriodic (act i))
    (_hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space) (hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u)
    (κ : Fin k → ℝ) (F M : ℝ → Space → Space)
    (_hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) (_hFp : IsTimePeriodic F)
    (_hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤) (_hR : IsRightSide W act κ v G g F)
    (_hMF : m.IsMultiplierField v G H M) :
    Tendsto (fun n => (m.seminormSq P (u n)).toReal) atTop (𝓝 (m.seminormSq P v).toReal) := by
  obtain ⟨B, hB⟩ := hm.mu_decay
  exact (Breakdown.Coercive.FrequencyBound.pieceSeminormSq_tendsto_of_approximation m hPars hDer hRot hSP hv
    hm.period_pos hm.mu_wt_nonneg (fun β y => ⟨(hB β y).1, (hB β y).2.1⟩)
    (fun β => let ⟨_, hK⟩ := hm.mu_increment β; hK.continuous.measurable) hu).2

theorem right_pairing_tendsto (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds) (hRot : ModeRotationHolds)
    (hField : PieceFieldExistsHolds) (hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hwb : ∃ B, ∀ y, w y ≤ B)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (act i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space) (hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u)
    (κ : Fin k → ℝ) (F M : ℝ → Space → Space)
    (hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) (hFp : IsTimePeriodic F)
    (hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤) (hR : IsRightSide W act κ v G g F)
    (hMF : m.IsMultiplierField v G H M)
    (Mn : ℕ → ℝ → Space → Space)
    (hMn : ∀ n, m.IsMultiplierField (u n) (gradField (u n)) (secondDerivField (u n)) (Mn n)) :
    Tendsto (fun n => periodPairing (fun σ y => smoothRight P W (u n) σ y + ∑ i, κ i • act i σ y) (Mn n)) atTop (𝓝 (periodPairing F M)) := by
  rw [rightSide_pairing_eq hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2 v G H g u hv hu κ F M hFm hFp hF2 hR hMF]
  exact periodPairing_tendsto (fun n => (smoothRight_memL2 hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2 v G H g u hv hu κ F M hFm hFp hF2 hR hMF n).1)
    (fun n => (smoothRight_memL2 hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2 v G H g u hv hu κ F M hFm hFp hF2 hR hMF n).2)
    (rightSideLimit_memL2 hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2 v G H g u hv hu κ F M hFm hFp hF2 hR hMF).1 (rightSideLimit_memL2 hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2 v G H g u hv hu κ F M hFm hFp hF2 hR hMF).2
    (fun n => (hMn n).1) (fun n => (hMn n).2.2.1) hMF.1 hMF.2.2.1
    (smoothRight_tendsto hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2 v G H g u hv hu κ F M hFm hFp hF2 hR hMF) (Breakdown.Coercive.Internal.PieceDensityPassageMultiplier.multiplier_tendsto_of hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2 v G H g u hv hu κ F M hFm hFp hF2 hR hMF Mn hMn)

theorem action_pairing_tendsto (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds) (hRot : ModeRotationHolds)
    (hField : PieceFieldExistsHolds) (hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hwb : ∃ B, ∀ y, w y ≤ B)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (act i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space) (hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u)
    (κ : Fin k → ℝ) (F M : ℝ → Space → Space)
    (hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) (hFp : IsTimePeriodic F)
    (hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤) (hR : IsRightSide W act κ v G g F)
    (hMF : m.IsMultiplierField v G H M)
    (Mn : ℕ → ℝ → Space → Space)
    (hMn : ∀ n, m.IsMultiplierField (u n) (gradField (u n)) (secondDerivField (u n)) (Mn n)) (i : Fin k) :
    Tendsto (fun n => periodPairing (act i) (Mn n)) atTop (𝓝 (periodPairing (act i) M)) :=
  periodPairing_tendsto_right (hactm i) (hact2 i) (fun n => (hMn n).1) (fun n => (hMn n).2.2.1) hMF.1 hMF.2.2.1
    (Breakdown.Coercive.Internal.PieceDensityPassageMultiplier.multiplier_tendsto_of hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2 v G H g u hv hu κ F M hFm hFp hF2 hR hMF Mn hMn)

theorem gap_tendsto (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds) (hRot : ModeRotationHolds)
    (hField : PieceFieldExistsHolds) (hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hwb : ∃ B, ∀ y, w y ≤ B)
    (hactm : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => act i z.1 z.2) volume)
    (hactp : ∀ i, IsTimePeriodic (act i))
    (hact2 : ∀ i, periodLIntegral (fun σ y => ‖act i σ y‖ ^ 2) < ⊤)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space) (hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u)
    (κ : Fin k → ℝ) (F M : ℝ → Space → Space)
    (hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) (hFp : IsTimePeriodic F)
    (hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤) (hR : IsRightSide W act κ v G g F)
    (hMF : m.IsMultiplierField v G H M)
    (Mn : ℕ → ℝ → Space → Space)
    (hMn : ∀ n, m.IsMultiplierField (u n) (gradField (u n)) (secondDerivField (u n)) (Mn n)) :
    Tendsto (fun n => m.multiplierGap P w act (u n) (gradField (u n)) (secondDerivField (u n)) κ
        (fun σ y => smoothRight P W (u n) σ y + ∑ i, κ i • act i σ y) (Mn n)) atTop
      (𝓝 (m.multiplierGap P w act v G H κ F M)) := by
  unfold PieceWeights.multiplierGap
  exact (((right_pairing_tendsto hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2 v G H g u hv hu κ F M hFm hFp hF2 hR hMF Mn hMn).sub
    ((energy_tendsto hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2 v G H g u hv hu κ F M hFm hFp hF2 hR hMF).const_mul m.c)).sub ((seminorm_tendsto hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2 v G H g u hv hu κ F M hFm hFp hF2 hR hMF).const_mul m.cμ)).sub
    (tendsto_finsetSum _ fun i _ => (action_pairing_tendsto hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2 v G H g u hv hu κ F M hFm hFp hF2 hR hMF Mn hMn i).const_mul (κ i))

theorem left_measurable (_hPars : ModeSquareSumHolds) (_hDer : ModeDerivativeHolds) (_hRot : ModeRotationHolds)
    (_hField : PieceFieldExistsHolds) (_hSolenoidal : SolenoidalModeHolds) (_hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (_Γ : Set Symmetry) (W : ℝ → Space → Space) (_act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (_hWp : IsTimePeriodic W)
    (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (_hwb : ∃ B, ∀ y, w y ≤ B)
    (u₀ : ℝ → Space → Space) (hu₀ : IsSmoothPerturbation P u₀) :
    (∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      AEMeasurable (fun y => splitLeft (fun σ y ι => piecePos m P (u₀) (gradField (u₀)) ι σ y) (fun σ y ι => pieceRest m h w W (u₀) (gradField (u₀)) (secondDerivField (u₀)) ι σ y) (fun σ y => pieceBlock m W (u₀) (gradField (u₀)) (secondDerivField (u₀)) σ y) (stretchForm W (u₀) (gradField (u₀))) σ y) volume) ∧
    AEMeasurable (fun σ => ∫⁻ y, splitLeft (fun σ y ι => piecePos m P (u₀) (gradField (u₀)) ι σ y) (fun σ y ι => pieceRest m h w W (u₀) (gradField (u₀)) (secondDerivField (u₀)) ι σ y) (fun σ y => pieceBlock m W (u₀) (gradField (u₀)) (secondDerivField (u₀)) σ y) (stretchForm W (u₀) (gradField (u₀))) σ y)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  exact Breakdown.Coercive.Internal.PieceDensityPassageMeasure.pieceSplitLeft_aemeasurable hm hW hWdecay hu₀

end Internal

end PieceDensityPassage

open PieceDensityPassage.Internal in
theorem pieceDensityPassageHolds_of (hSmooth : PieceDensitySmoothHolds) (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds) (hRot : ModeRotationHolds)
    (hField : PieceFieldExistsHolds) (hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds) :
    PieceDensityPassageHolds := by
  intro C nE nM m P h w k Γ W act w₀ epsSup epsGradSup ratio hm hW hWp hWdiv hWdecay hwb hactm hactp hact2
    v G H g hv u hu κ F hFm hFp hF2 hR M hMF
  have hex : ∀ n, ∃ Mn, m.IsMultiplierField (u n) (gradField (u n)) (secondDerivField (u n)) Mn := fun n =>
    let ⟨_, Mn, hMn, _⟩ := hField m P h w ∅ W hm hwb (u n) (gradField (u n)) (secondDerivField (u n))
      (transportPart P (u n)) (hSP P (u n) (hu.1 n))
    ⟨Mn, hMn⟩
  choose Mn hMn using hex
  obtain ⟨φ, hφ, hN, hlow⟩ := Breakdown.Coercive.Internal.PieceDensityPassageSubsequence.subsequence_limits_of hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp
    hWdiv hWdecay hwb v G H g u hv hu
  have hgap := gap_tendsto hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2 v G H g u hv hu κ F M hFm hFp hF2 hR hMF Mn hMn
  exact isSplitLowerBound_of_liminf
    (fun n => hSmooth m P h w W act hm hW hWp hWdiv hWdecay hwb hactm hactp hact2 (u (φ n)) (hu.1 (φ n)) κ
      (Mn (φ n)) (hMn (φ n)))
    (hgap.comp hφ.tendsto_atTop) hN
    (Breakdown.Coercive.Internal.PieceDensityPassageRest.right_finite_of hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb v G H g u hv hu)
    (fun n => (left_measurable hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb
      (u (φ n)) (hu.1 (φ n))).1)
    (fun n => (left_measurable hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb
      (u (φ n)) (hu.1 (φ n))).2)
    hlow

end Coercive

end Breakdown
