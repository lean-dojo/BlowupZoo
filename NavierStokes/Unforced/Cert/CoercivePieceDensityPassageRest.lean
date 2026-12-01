/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassageMeasurable
public import NavierStokes.Unforced.Cert.CoercivePassageCommon
public import NavierStokes.Unforced.Cert.CoerciveDensityPassageNegative
public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassageRestSum

/-!
# The rest and block terms of a perturbation have finite integrals over one period

## Motivation

The split lower bound contains the negative parts of the rest terms, of the block term and of
the stretch form on its right side. The limit lemma of the passage needs their integral over
one period to be finite for the limit perturbation. This module proves that finiteness for
piece weights. It serves the coercive estimate of a certificate (question `unforced`); the
coercive and cell chains reach it.

## The idea

At every point the sum over the modes of the absolute values of the rest terms, and the
absolute value of the block term, are at most a constant times the total squared amplitude
`ampTot`: the sum over the modes of the squares of the five amplitudes, with the velocity
amplitude divided by `1 + |y|`. This pointwise bound is proved in the module on the sums of
rest terms. The integral of `ampTot` over one period is finite for a perturbation: by the
Parseval identity for the modes it is bounded by the squared norms of the second derivative
and of the gradient and by `∫₀¹∫ |v|²/(1 + |y|)²`, and the last integral is finite because `v`
has a smooth approximation. The stretch form has a finite integral by the bound in the common
module. The three negative parts add up to `splitRight`.

## Main results

In all statements the piece weights are admissible for a twice continuously differentiable
profile with the decay, the weight is bounded, and `v` is a perturbation with a smooth
approximation. The statements carry the full list of hypotheses of the passage theorem.

* **all** `Breakdown.Coercive.Internal.PieceDensityPassageRest.rest_abs_finite`:
  `∫₀¹∫ Σ_ι |pieceRest_ι| < ∞`.
* **all** `Breakdown.Coercive.Internal.PieceDensityPassageRest.block_abs_finite`:
  `∫₀¹∫ |pieceBlock| < ∞`.
* **all** `Breakdown.Coercive.Internal.PieceDensityPassageRest.rest_negative_finite`,
  `Breakdown.Coercive.Internal.PieceDensityPassageRest.block_negative_finite`: the integrals of
  the negative parts of the rest terms and of the block term are finite.
* **all** `Breakdown.Coercive.Internal.PieceDensityPassageRest.right_finite_of`: the integral
  over one period of `splitRight pieceRest pieceBlock (stretchForm W v G)` is finite.

## Relations

The module uses `Breakdown.Coercive.Internal.PieceDensityPassageRestSum.rest_tsum_le` and
`Breakdown.Coercive.Internal.PieceDensityPassageRestSum.block_le`,
`Breakdown.Coercive.Internal.DensityPassageRest.ampTot_finite` of
`NavierStokes.Unforced.Cert.CoerciveDensityPassageRest`,
`Breakdown.Coercive.Internal.PassageCommon.stretchForm_finite`, and the measurability lemmas of
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageMeasurable`. Its results are used in
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassage`,
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageSubsequence` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityPassage`.

## What stays open

The finiteness is for given piece weights and a perturbation with a smooth approximation.
Admissible weights and the decay of the profile are hypotheses, which a certificate supplies.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.PieceDensityPassageRest

open PairingSplitInternal (periodMeasure)

theorem rest_abs_finite (hPars : ModeSquareSumHolds) (_hDer : ModeDerivativeHolds) (_hRot : ModeRotationHolds)
    (_hField : PieceFieldExistsHolds) (_hSolenoidal : SolenoidalModeHolds) (_hSP : SmoothPerturbationIsPerturbationHolds)
    {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) {k : ℕ}
    (Γ : Set Symmetry) (W : ℝ → Space → Space) (_act : Fin k → ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (_hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (_hWp : IsTimePeriodic W)
    (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hwb : ∃ B, ∀ y, w y ≤ B)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space) (u : ℕ → ℝ → Space → Space)
    (hv : IsPerturbation Γ P v G H g) (hu : IsSmoothApproximation P v G H g u) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal |pieceRest m h w W v G H ι σ y|) < ⊤ := by
  obtain ⟨K, hK, hb⟩ := PieceDensityPassageRestSum.rest_tsum_le m P h w W hm hWdecay hwb
  calc (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal |pieceRest m h w W v G H ι σ y|)
      ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, K * DensityPassageRest.ampTot v G H σ y :=
        lintegral_mono fun σ => lintegral_mono fun y => hb v G H σ y
    _ = K * ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, DensityPassageRest.ampTot v G H σ y := by
        rw [← lintegral_const_mul' _ _ hK]
        refine lintegral_congr fun σ => ?_
        rw [← lintegral_const_mul' _ _ hK]
    _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hK) (DensityPassageRest.ampTot_finite hPars hv hu)

theorem block_abs_finite (hPars : ModeSquareSumHolds) (_hDer : ModeDerivativeHolds) (_hRot : ModeRotationHolds)
    (_hField : PieceFieldExistsHolds) (_hSolenoidal : SolenoidalModeHolds) (_hSP : SmoothPerturbationIsPerturbationHolds)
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
    periodLIntegral (fun σ y => |pieceBlock m W v G H σ y|) < ⊤ := by
  obtain ⟨K, hK, hb⟩ := PieceDensityPassageRestSum.block_le m P h w W hm hW hWdecay
  unfold periodLIntegral
  calc (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal |pieceBlock m W v G H σ y|)
      ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, K * DensityPassageRest.ampTot v G H σ y :=
        lintegral_mono fun σ => lintegral_mono fun y => hb v G H σ y
    _ = K * ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, DensityPassageRest.ampTot v G H σ y := by
        rw [← lintegral_const_mul' _ _ hK]
        refine lintegral_congr fun σ => ?_
        rw [← lintegral_const_mul' _ _ hK]
    _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hK) (DensityPassageRest.ampTot_finite hPars hv hu)

theorem rest_negative_finite (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds) (hRot : ModeRotationHolds)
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
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (-pieceRest m h w W v G H ι σ y)) < ⊤ :=
  lt_of_le_of_lt (lintegral_mono fun _σ => lintegral_mono fun _y => tsum_le_tsum fun _ι =>
    ENNReal.ofReal_le_ofReal (neg_le_abs _))
    (rest_abs_finite hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb v G H g u hv hu)

theorem block_negative_finite (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds) (hRot : ModeRotationHolds)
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
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-pieceBlock m W v G H σ y)) < ⊤ :=
  lt_of_le_of_lt (lintegral_mono fun _σ => lintegral_mono fun _y => ENNReal.ofReal_le_ofReal (neg_le_abs _))
    (block_abs_finite hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb v G H g u hv hu)

theorem right_finite_of (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds) (hRot : ModeRotationHolds)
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
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, splitRight (fun σ y ι => pieceRest m h w W v G H ι σ y)
      (fun σ y => pieceBlock m W v G H σ y) (stretchForm W v G) σ y) < ⊤ := by
  have hR := rest_negative_finite hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb
    v G H g u hv hu
  have hB := block_negative_finite hPars hDer hRot hField hSolenoidal hSP m P h w Γ W act hm hW hWp hWdiv hWdecay hwb
    v G H g u hv hu
  have hJ := PassageCommon.stretchForm_finite hv hWdecay (PassageLimit.weightedVelocity_lt_top hv hu)
  have hJ' : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-stretchForm W v G σ y)) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun σ => lintegral_mono fun y => ENNReal.ofReal_le_ofReal (neg_le_abs _)) hJ
  have hRm : AEMeasurable (fun z : ℝ × Space =>
      ∑' ι : ℤ × ℤ, ENNReal.ofReal (-pieceRest m h w W v G H ι z.1 z.2)) periodMeasure := by
    rw [PairingSplitInternal.periodMeasure_eq]
    exact (AEMeasurable.tsum fun ι => ENNReal.measurable_ofReal.comp_aemeasurable
      (PieceDensityPassageMeasure.piece_parts_aemeasurable_of hm hW hv.measurable_velocity
        hv.measurable_gradient hv.measurable_secondDeriv ι).2.neg).restrict
  have hBm : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (-pieceBlock m W v G H z.1 z.2)) periodMeasure := by
    rw [PairingSplitInternal.periodMeasure_eq]
    exact (ENNReal.measurable_ofReal.comp_aemeasurable
      (PieceDensityPassageMeasure.pieceBlock_aemeasurable_of hm hW hv.measurable_velocity
        hv.measurable_gradient hv.measurable_secondDeriv).neg).restrict
  have e : ∀ σ y, splitRight (fun σ y ι => pieceRest m h w W v G H ι σ y)
      (fun σ y => pieceBlock m W v G H σ y) (stretchForm W v G) σ y =
        ENNReal.ofReal (-stretchForm W v G σ y) + ((∑' ι : ℤ × ℤ, ENNReal.ofReal (-pieceRest m h w W v G H ι σ y))
          + ENNReal.ofReal (-pieceBlock m W v G H σ y)) := fun σ y => by
    unfold splitRight
    rw [add_comm]
  simp only [e]
  rw [DensityPassage.iterated_lintegral_add_right _ (hRm.add hBm),
    DensityPassage.iterated_lintegral_add_right _ hBm]
  exact ENNReal.add_lt_top.2 ⟨hJ', ENNReal.add_lt_top.2 ⟨hR, hB⟩⟩

end Internal.PieceDensityPassageRest

end Coercive

end Breakdown
