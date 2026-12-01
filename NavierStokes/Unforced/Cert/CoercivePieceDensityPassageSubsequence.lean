/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassageRest
public import NavierStokes.Unforced.Cert.CoerciveDensityPassageLiminf
public import NavierStokes.Unforced.Cert.CoerciveSmoothDensityIntegrable
public import NavierStokes.Unforced.Cert.CoercivePieceAbsorbMeasure
public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassageSubsequenceModes
public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassageDiffBound
import PDE.Analysis.Topology.Series

/-!
# A subsequence along which both sides of the split lower bound pass to the limit

The limit lemma for split lower bounds asks that the integrals of `splitRight` converge and that
`splitLeft` satisfies a lower limit inequality almost everywhere. Under six node propositions,
`Breakdown.Coercive.Internal.PieceDensityPassageSubsequence.subsequence_limits_of` gives both for
admissible piece weights, along a subsequence of a smooth approximation of a perturbation. The
profile is `C²`, periodic and divergence free with decay, and the weight `w` is bounded.
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassage` applies the limit lemma to the result.

## Motivation

The limit lemma of the passage asks for two things about the terms of the bound: the integrals
of the negative parts must converge, and the positive parts must satisfy a lower limit
inequality almost everywhere. This module provides both for piece weights, along one
subsequence of a smooth approximation. It serves the coercive estimate of a certificate
(question `unforced`); the coercive and cell chains reach it.

## The idea

The rest terms and the block term are rest bounds: for every `t > 0`,
`Σ_ι |R(u_n)_ι - R(v)_ι| ≤ K (1 + 1/t) D_n + K t A`, where `A` is the total squared amplitude of
`v` and `D_n` that of the differences of the modes of `u_n` and `v`. The integral of `A` over
one period is finite and the integrals of `D_n` tend to zero, by the Parseval identity for the
modes. Letting `n → ∞` and then `t → 0` gives `∫₀¹∫ Σ_ι |R(u_n)_ι - R(v)_ι| → 0`. Convergence
in this sense implies that the integrals of the negative parts converge. The same holds for
the block term and, by the common module, for the stretch form. The three integrals add up to
the integral of `splitRight`.

For the positive side, a subsequence is chosen along which all modes and the fields converge
at almost every point. There the positive term and the rest term of every mode and the stretch
form converge. The block term is at most zero, so it does not enter the positive side. The
sum over the modes of positive parts is lower semicontinuous under convergence of each term,
which is Fatou's lemma for series. This gives `L(v) ≤ liminf L(u_n)` almost everywhere.

## Main results

In all statements the piece weights are admissible for a twice continuously differentiable,
periodic, divergence-free profile with the decay, the weight is bounded, and `v` is a
perturbation with a smooth approximation `u`. The six propositions on modes, fields and smooth
perturbations are hypotheses of each theorem.

* **all** `Breakdown.Coercive.Internal.PieceDensityPassageSubsequence.subsequence_limits_of`:
  there is a strictly increasing `φ` such that the integrals of `splitRight` of the terms of
  `u (φ n)` converge to that of `v`, and `splitLeft` of `v` is at most the lower limit of
  `splitLeft` of `u (φ n)` at almost every point.
* **all** `Breakdown.Coercive.Internal.PieceDensityPassageSubsequence.rest_abs_sub_tendsto`,
  `Breakdown.Coercive.Internal.PieceDensityPassageSubsequence.block_abs_sub_tendsto`:
  `∫₀¹∫ Σ_ι |pieceRest(u_n)_ι - pieceRest(v)_ι| → 0` and
  `∫₀¹∫ |pieceBlock(u_n) - pieceBlock(v)| → 0`.
* **all** `Breakdown.Coercive.Internal.PieceDensityPassageSubsequence.rest_negative_tendsto`,
  `Breakdown.Coercive.Internal.PieceDensityPassageSubsequence.block_negative_tendsto`: the
  integrals of the negative parts of the rest terms and of the block term of `u_n` converge to
  those of `v`.
* **all** `Breakdown.Coercive.Internal.PieceDensityPassageSubsequence.pieces_converge_ae`:
  along a subsequence, at almost every point, `piecePos` and `pieceRest` of every mode and the
  stretch form of `u (φ n)` converge to those of `v`.
* **all** `Breakdown.Coercive.Internal.PieceDensityPassageSubsequence.stretchForm_aemeasurable`:
  the stretch form of `v` is measurable on `[0, 1] × ℝ³`.
* **general lemma** `Breakdown.Coercive.Internal.PieceDensityPassageSubsequence.splitLeft_block_eq`,
  `Breakdown.Coercive.Internal.PieceDensityPassageSubsequence.splitRight_split`: if the block
  term is at most zero it can be replaced by zero in `splitLeft`; the integral of `splitRight`
  is the sum of the integrals of its three parts, for measurable rest and block parts.

## Relations

The module uses `Breakdown.Coercive.Internal.PiecePassageDiffBound.rest_diff_bound` and
`Breakdown.Coercive.Internal.PiecePassageDiffBound.block_diff_bound`,
`Breakdown.Coercive.Internal.PiecePassageModes.tendsto_of_absorb_bound` and
`Breakdown.Coercive.Internal.PiecePassageModes.ae_subseq_modes`,
`Breakdown.Coercive.Internal.PieceDensityPassageRest.rest_abs_finite`,
`Breakdown.Coercive.Internal.PassageCommon.stretchForm_tendsto`, and
`Breakdown.Coercive.Internal.DensityPassage.splitLeft_le_liminf` of
`NavierStokes.Unforced.Cert.CoerciveDensityPassageLiminf`. The main theorem is used in
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassage`; the two lemmas on `splitLeft` and
`splitRight` are used in `NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityPassage`.

## What stays open

The limits are for given piece weights and a given smooth approximation. Admissible weights
and the decay of the profile are hypotheses, which a certificate supplies.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.PieceDensityPassageSubsequence

open PairingSplitInternal (periodMeasure)

theorem rest_abs_sub_tendsto (hPars : ModeSquareSumHolds) (_hDer : ModeDerivativeHolds) (_hRot : ModeRotationHolds)
    (_hField : PieceFieldExistsHolds) (_hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (_act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (_hWp : IsTimePeriodic W)
    (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hwb : ∃ B, ∀ y, w y ≤ B)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space)
    (hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u) :
    Tendsto (fun n => ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ,
        ENNReal.ofReal |pieceRest m h w W (u n) (gradField (u n)) (secondDerivField (u n)) ι σ y
          - pieceRest m h w W v G H ι σ y|) atTop (𝓝 0) := by
  obtain ⟨K, -, -, hb⟩ := PiecePassageDiffBound.rest_diff_bound hm hW hWdecay hwb v G H
  have hpn := fun n => hSP P (u n) (hu.1 n)
  exact PiecePassageModes.tendsto_of_absorb_bound (K := K)
    (fun n => DensityPassageRest.diffTot_aemeasurable (hpn n).measurable_velocity (hpn n).measurable_gradient
      (hpn n).measurable_secondDeriv hv.measurable_velocity hv.measurable_gradient hv.measurable_secondDeriv)
    (DensityPassageRest.ampTot_aemeasurable hv.measurable_velocity hv.measurable_gradient hv.measurable_secondDeriv)
    (DensityPassageRest.ampTot_finite hPars hv hu) (DensityPassageRest.diffTot_tendsto hPars hSP hv hu)
    (fun t ht n σ y => hb t ht (u n) (gradField (u n)) (secondDerivField (u n)) σ y)

theorem block_abs_sub_tendsto (hPars : ModeSquareSumHolds) (_hDer : ModeDerivativeHolds) (_hRot : ModeRotationHolds)
    (_hField : PieceFieldExistsHolds) (_hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (_act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (_hWp : IsTimePeriodic W)
    (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (_hwb : ∃ B, ∀ y, w y ≤ B)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space)
    (hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u) :
    Tendsto (fun n => periodLIntegral (fun σ y =>
        |pieceBlock m W (u n) (gradField (u n)) (secondDerivField (u n)) σ y - pieceBlock m W v G H σ y|)) atTop (𝓝 0) := by
  obtain ⟨K, -, -, hb'⟩ := PiecePassageDiffBound.block_diff_bound hm hW hWdecay v G H
  have hb : ∀ t : ℝ, 0 < t → ∀ (u' : ℝ → Space → Space) (Gu : ℝ → Space → (Space →L[ℝ] Space))
      (Hu : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (σ : ℝ) (y : Space),
      ENNReal.ofReal |pieceBlock m W u' Gu Hu σ y - pieceBlock m W v G H σ y|
        ≤ ENNReal.ofReal (K * (1 + 1 / t)) * DensityPassageRestBound.diffTotal u' Gu Hu v G H σ y
          + ENNReal.ofReal (K * t) * DensityPassageRestBound.ampTotal v G H σ y := by
    intro t ht u' Gu Hu σ y
    have e := hb' t ht u' Gu Hu σ y
    simp only [PiecePassageDiffBound.atOrigin] at e
    rwa [tsum_ofReal_abs_ite_sub_ite_eq] at e
  unfold periodLIntegral
  have hpn := fun n => hSP P (u n) (hu.1 n)
  exact PiecePassageModes.tendsto_of_absorb_bound (K := K)
    (fun n => DensityPassageRest.diffTot_aemeasurable (hpn n).measurable_velocity (hpn n).measurable_gradient
      (hpn n).measurable_secondDeriv hv.measurable_velocity hv.measurable_gradient hv.measurable_secondDeriv)
    (DensityPassageRest.ampTot_aemeasurable hv.measurable_velocity hv.measurable_gradient hv.measurable_secondDeriv)
    (DensityPassageRest.ampTot_finite hPars hv hu) (DensityPassageRest.diffTot_tendsto hPars hSP hv hu)
    (fun t ht n σ y => hb t ht (u n) (gradField (u n)) (secondDerivField (u n)) σ y)

theorem rest_negative_tendsto (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds) (hRot : ModeRotationHolds)
    (hField : PieceFieldExistsHolds) (hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hwb : ∃ B, ∀ y, w y ≤ B)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space)
    (hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u) :
    Tendsto (fun n => ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ,
        ENNReal.ofReal (-pieceRest m h w W (u n) (gradField (u n)) (secondDerivField (u n)) ι σ y)) atTop
      (𝓝 (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (-pieceRest m h w W v G H ι σ y))) := by
  have hpn := fun n => hSP P (u n) (hu.1 n)
  have hm' : ∀ n, AEMeasurable (fun z : ℝ × Space => ∑' ι : ℤ × ℤ,
      ENNReal.ofReal |pieceRest m h w W (u n) (gradField (u n)) (secondDerivField (u n)) ι z.1 z.2
        - pieceRest m h w W v G H ι z.1 z.2|) periodMeasure := fun n => by
    rw [PairingSplitInternal.periodMeasure_eq]
    refine (AEMeasurable.tsum fun ι => ENNReal.measurable_ofReal.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable (AEMeasurable.sub ?_ ?_))).restrict
    · exact (PieceDensityPassageMeasure.piece_parts_aemeasurable_of hm hW (hpn n).measurable_velocity
        (hpn n).measurable_gradient (hpn n).measurable_secondDeriv ι).2
    · exact (PieceDensityPassageMeasure.piece_parts_aemeasurable_of hm hW hv.measurable_velocity
        hv.measurable_gradient hv.measurable_secondDeriv ι).2
  exact (DensityPassage.tsum_negPart_tendsto
    (R := fun n σ y ι => pieceRest m h w W (u n) (gradField (u n)) (secondDerivField (u n)) ι σ y)
    (R₀ := fun σ y ι => pieceRest m h w W v G H ι σ y) hm'
    (PieceDensityPassageRest.rest_abs_finite hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv
      hWdecay hwb v G H g u hv hu)
    (rest_abs_sub_tendsto hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb
      v G H g u hv hu)).2

theorem block_negative_tendsto (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds) (hRot : ModeRotationHolds)
    (hField : PieceFieldExistsHolds) (hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hwb : ∃ B, ∀ y, w y ≤ B)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space)
    (hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u) :
    Tendsto (fun n => ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
        ENNReal.ofReal (-pieceBlock m W (u n) (gradField (u n)) (secondDerivField (u n)) σ y)) atTop
      (𝓝 (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-pieceBlock m W v G H σ y))) := by
  have hpn := fun n => hSP P (u n) (hu.1 n)
  have hmn : ∀ n, AEMeasurable (fun z : ℝ × Space =>
      pieceBlock m W (u n) (gradField (u n)) (secondDerivField (u n)) z.1 z.2) periodMeasure := fun n => by
    rw [PairingSplitInternal.periodMeasure_eq]
    exact (PieceDensityPassageMeasure.pieceBlock_aemeasurable_of hm hW (hpn n).measurable_velocity
      (hpn n).measurable_gradient (hpn n).measurable_secondDeriv).restrict
  have hm0 : AEMeasurable (fun z : ℝ × Space => pieceBlock m W v G H z.1 z.2) periodMeasure := by
    rw [PairingSplitInternal.periodMeasure_eq]
    exact (PieceDensityPassageMeasure.pieceBlock_aemeasurable_of hm hW hv.measurable_velocity
      hv.measurable_gradient hv.measurable_secondDeriv).restrict
  exact (DensityPassage.negPart_tendsto hmn hm0
    (PieceDensityPassageRest.block_abs_finite hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv
      hWdecay hwb v G H g u hv hu)
    (block_abs_sub_tendsto hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb
      v G H g u hv hu)).2

theorem stretchForm_aemeasurable (_hPars : ModeSquareSumHolds) (_hDer : ModeDerivativeHolds) (_hRot : ModeRotationHolds)
    (_hField : PieceFieldExistsHolds) (_hSolenoidal : SolenoidalModeHolds) (_hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (_act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (_hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (_hWp : IsTimePeriodic W)
    (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (_hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (_hwb : ∃ B, ∀ y, w y ≤ B)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space)
    (hv : IsPerturbation Γ P v G H g) (_hu : IsSmoothApproximation P v G H g u) :
    AEMeasurable (fun z : ℝ × Space => stretchForm W v G z.1 z.2) periodMeasure := by
  rw [PairingSplitInternal.periodMeasure_eq]
  exact (Internal.PieceAbsorb.aem_stretchForm hW hv.measurable_velocity hv.measurable_gradient).restrict

theorem pieces_converge_ae (hPars : ModeSquareSumHolds) (_hDer : ModeDerivativeHolds) (_hRot : ModeRotationHolds)
    (_hField : PieceFieldExistsHolds) (_hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (_act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (_hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (_hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (_hWp : IsTimePeriodic W)
    (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (_hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (_hwb : ∃ B, ∀ y, w y ≤ B)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space)
    (hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ᵐ y,
      (∀ ι, Tendsto (fun n => piecePos m P (u (φ n)) (gradField (u (φ n))) ι σ y) atTop
        (𝓝 (piecePos m P v G ι σ y))) ∧
      (∀ ι, Tendsto (fun n => pieceRest m h w W (u (φ n)) (gradField (u (φ n))) (secondDerivField (u (φ n))) ι σ y)
        atTop (𝓝 (pieceRest m h w W v G H ι σ y))) ∧
      Tendsto (fun n => stretchForm W (u (φ n)) (gradField (u (φ n))) σ y) atTop (𝓝 (stretchForm W v G σ y)) := by
  obtain ⟨φ, hφ, hae⟩ := PiecePassageModes.ae_subseq_modes hPars hSP hv hu
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hae] with σ hσ
  filter_upwards [hσ] with y hy
  obtain ⟨hV, hG, hH, hu0, hg0⟩ := hy
  exact PiecePassageModes.piece_limits_of_modes m P h w W (U := fun n => u (φ n)) hV hG hH hu0 hg0

theorem splitLeft_block_eq (Pos Rest : ℝ → Space → ℤ × ℤ → ℝ) {Blk : ℝ → Space → ℝ} (J : ℝ → Space → ℝ)
    (hB : ∀ σ y, Blk σ y ≤ 0) (σ : ℝ) (y : Space) :
    splitLeft Pos Rest Blk J σ y = splitLeft Pos Rest (fun _ _ => 0) J σ y := by
  simp only [splitLeft, ENNReal.ofReal_of_nonpos (hB σ y), ENNReal.ofReal_zero]

theorem splitRight_split (Rest : ℝ → Space → ℤ × ℤ → ℝ) (Blk J : ℝ → Space → ℝ)
    (hR : AEMeasurable (fun z : ℝ × Space => ∑' ι : ℤ × ℤ, ENNReal.ofReal (-Rest z.1 z.2 ι)) periodMeasure)
    (hB : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (-Blk z.1 z.2)) periodMeasure) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, splitRight Rest Blk J σ y) =
      (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-J σ y)) +
        ((∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (-Rest σ y ι)) +
          ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-Blk σ y)) := by
  have e : ∀ σ y, splitRight Rest Blk J σ y =
      ENNReal.ofReal (-J σ y) + ((∑' ι : ℤ × ℤ, ENNReal.ofReal (-Rest σ y ι)) + ENNReal.ofReal (-Blk σ y)) :=
    fun σ y => by
      unfold splitRight
      rw [add_comm]
  simp only [e]
  rw [DensityPassage.iterated_lintegral_add_right _ (hR.add hB), DensityPassage.iterated_lintegral_add_right _ hB]

theorem subsequence_limits_of (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds) (hRot : ModeRotationHolds)
    (hField : PieceFieldExistsHolds) (hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hwb : ∃ B, ∀ y, w y ≤ B)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space)
    (hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
          splitRight (fun σ y ι => pieceRest m h w W (u (φ n)) (gradField (u (φ n))) (secondDerivField (u (φ n))) ι σ y) (fun σ y => pieceBlock m W (u (φ n)) (gradField (u (φ n))) (secondDerivField (u (φ n))) σ y) (stretchForm W (u (φ n)) (gradField (u (φ n)))) σ y) atTop
        (𝓝 (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, splitRight (fun σ y ι => pieceRest m h w W v G H ι σ y) (fun σ y => pieceBlock m W v G H σ y) (stretchForm W v G) σ y)) ∧
      ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ᵐ y, splitLeft (fun σ y ι => piecePos m P v G ι σ y) (fun σ y ι => pieceRest m h w W v G H ι σ y) (fun σ y => pieceBlock m W v G H σ y) (stretchForm W v G) σ y
        ≤ liminf (fun n => splitLeft (fun σ y ι => piecePos m P (u (φ n)) (gradField (u (φ n))) ι σ y) (fun σ y ι => pieceRest m h w W (u (φ n)) (gradField (u (φ n))) (secondDerivField (u (φ n))) ι σ y) (fun σ y => pieceBlock m W (u (φ n)) (gradField (u (φ n))) (secondDerivField (u (φ n))) σ y) (stretchForm W (u (φ n)) (gradField (u (φ n)))) σ y) atTop := by
  obtain ⟨φ, hφ, hae⟩ := pieces_converge_ae hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay
    hwb v G H g u hv hu
  have hpn := fun n => hSP P (u n) (hu.1 n)
  have hRm : ∀ (a : ℝ → Space → Space) (A : ℝ → Space → (Space →L[ℝ] Space))
      (B : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)),
      AEStronglyMeasurable (fun z : ℝ × Space => a z.1 z.2) volume →
      AEStronglyMeasurable (fun z : ℝ × Space => A z.1 z.2) volume →
      AEStronglyMeasurable (fun z : ℝ × Space => B z.1 z.2) volume →
      AEMeasurable (fun z : ℝ × Space => ∑' ι : ℤ × ℤ, ENNReal.ofReal (-pieceRest m h w W a A B ι z.1 z.2))
        periodMeasure ∧
      AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (-pieceBlock m W a A B z.1 z.2)) periodMeasure :=
    fun a A B ha hA hB => by
      rw [PairingSplitInternal.periodMeasure_eq]
      exact ⟨(AEMeasurable.tsum fun ι => ENNReal.measurable_ofReal.comp_aemeasurable
          (PieceDensityPassageMeasure.piece_parts_aemeasurable_of hm hW ha hA hB ι).2.neg).restrict,
        (ENNReal.measurable_ofReal.comp_aemeasurable
          (PieceDensityPassageMeasure.pieceBlock_aemeasurable_of hm hW ha hA hB).neg).restrict⟩
  have hv0 := hRm v G H hv.measurable_velocity hv.measurable_gradient hv.measurable_secondDeriv
  have hn := fun n => hRm (u n) (gradField (u n)) (secondDerivField (u n)) (hpn n).measurable_velocity
    (hpn n).measurable_gradient (hpn n).measurable_secondDeriv
  have hJm : ∀ n, AEMeasurable (fun z : ℝ × Space => stretchForm W (u n) (gradField (u n)) z.1 z.2) periodMeasure :=
    fun n => (Internal.SmoothDensity.stretch_integrable (hu.1 n) hW hWdecay).aestronglyMeasurable.aemeasurable
  have hJ := (DensityPassage.negPart_tendsto hJm
    (stretchForm_aemeasurable hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb
      v G H g u hv hu)
    (PassageCommon.stretchForm_finite hv hWdecay (PassageLimit.weightedVelocity_lt_top hv hu))
    (PassageCommon.stretchForm_tendsto hSP hv hu hWdecay)).2
  have hR := rest_negative_tendsto hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb
    v G H g u hv hu
  have hB := block_negative_tendsto hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb
    v G H g u hv hu
  have hall : Tendsto (fun n => ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
      splitRight (fun σ y ι => pieceRest m h w W (u n) (gradField (u n)) (secondDerivField (u n)) ι σ y)
        (fun σ y => pieceBlock m W (u n) (gradField (u n)) (secondDerivField (u n)) σ y)
        (stretchForm W (u n) (gradField (u n))) σ y) atTop
      (𝓝 (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, splitRight (fun σ y ι => pieceRest m h w W v G H ι σ y)
        (fun σ y => pieceBlock m W v G H σ y) (stretchForm W v G) σ y)) := by
    rw [splitRight_split _ _ _ hv0.1 hv0.2]
    refine (hJ.add (hR.add hB)).congr fun n => ?_
    exact (splitRight_split _ _ _ (hn n).1 (hn n).2).symm
  refine ⟨φ, hφ, hall.comp hφ.tendsto_atTop, ?_⟩
  filter_upwards [hae] with σ hσ
  filter_upwards [hσ] with y hy
  obtain ⟨hp, hr, hj⟩ := hy
  rw [splitLeft_block_eq _ _ _ (fun σ y => PieceDensityPassageMeasure.pieceBlock_nonpos hm.eps_wt_nonneg
    hm.mu_wt_nonneg _ _ σ y)]
  simp only [splitLeft_block_eq _ _ _ (fun σ y => PieceDensityPassageMeasure.pieceBlock_nonpos hm.eps_wt_nonneg
    hm.mu_wt_nonneg _ _ σ y)]
  exact DensityPassage.splitLeft_le_liminf (Pos := fun n σ y ι => piecePos m P (u (φ n)) (gradField (u (φ n))) ι σ y)
    (Rest := fun n σ y ι => pieceRest m h w W (u (φ n)) (gradField (u (φ n))) (secondDerivField (u (φ n))) ι σ y)
    (J := fun n => stretchForm W (u (φ n)) (gradField (u (φ n)))) hp hr hj

end Internal.PieceDensityPassageSubsequence

end Coercive

end Breakdown
