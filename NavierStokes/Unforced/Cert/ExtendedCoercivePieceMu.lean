/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedCoercivePieceMuPressure
public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuNeg
public import NavierStokes.Unforced.Cert.ExtendedCoercivePieceMuReflect
public import NavierStokes.Unforced.Cert.ExtendedCoercivePieceMuTransport

/-!
# The estimate for the velocity part of the multiplier, with a weak second derivative

For each velocity piece of the weights, the multiplier paired with the solenoidal part `Q` of `L v`
must be bounded below by a positive term minus controlled losses.
`Breakdown.CoerciveWeak.pieceMuEstimateSmoothWeakHolds_of` derives this bound from six node
propositions, for admissible piece weights, a smooth perturbation and a model with only a weak
second derivative. It writes `Q = S + Y` with `S = L v - (v·∇)W` and `Y` the reflection of `(v·∇)W`
at the solenoidal fields, and bounds the two pairings separately.
`Breakdown.CoerciveWeak.pieceMultiplierDensityWeakHolds_proof` of
`NavierStokes.Unforced.Cert.ExtendedCoerciveMain` uses it.

## Motivation

The multiplier field has a part that acts on the velocity modes of a set of modes, one for
each velocity piece of the weights. Its pairing with the linearized operator must be bounded
from below by a positive term minus controlled losses. This module proves that bound for a
smooth perturbation when the model profile has only a weak second derivative. It is one of
the nodes of the density inequality in the coercive estimate of an extended certificate
(question `unforced`); the chains coercive and cell reach it.

## The idea

The multiplier field is orthogonal to gradients, so only the solenoidal part `Q` of `L v`
counts. Write `L v = S + (v·∇)W`, where `S` contains the time derivative, the scaling terms,
the Laplacian and the transport `(W·∇)v`. The field `S - (v·∇)W` is divergence free, so
`Q = S + Y` with `Y = 2 Q' - (v·∇)W`, where `Q'` is the solenoidal part of `(v·∇)W`. The
field `Y` is the reflection of `(v·∇)W` at the solenoidal fields, and its modes have the
same norms as the modes of `(v·∇)W`. The pairing with `S` is treated in the frame of the
piece: the time derivative and the rotation give the weight times `|f_ι| |v_ι|²` with the
frame frequency `f_ι`, and the transport and the Laplacian give edge sums and the block term.
The pairing with `Y` is bounded by the inequality of Young with the parameter `η` of the
piece. Subtracting `cμ` times the part of the seminorm leaves the factor `1 - cμ` on the
positive part.

## Main results

* **all** `Breakdown.CoerciveWeak.pieceMuEstimateSmoothWeakHolds_of`: from the propositions
  `ModeSquareSumHolds`, `ModeDerivativeHolds`, `ModeRotationHolds`, `SolenoidalModeHolds`,
  `SmoothPerturbationIsPerturbationHolds` and `WeightedSumSecondPartialsPairingHolds`, the
  proposition `PieceMuEstimateSmoothWeakHolds`. For admissible piece weights, a model with
  weak second derivative, a bounded weight function, a smooth perturbation `v`, the
  solenoidal part `Q` of `L v` and a velocity piece `β`: the pairing `muPairing` of `v` and
  `Q` with the signed weight of the piece, minus `cμ` times the part of the seminorm of the
  piece, satisfies `IsSplitLowerBound` with the positive part `pieceMuPos`, the rest term
  `pieceMuRestMode` and the block term `pieceMuBlock`.

The module has twelve private declarations besides this theorem.

## Relations

The module uses `Breakdown.CoerciveWeak.Internal.WeakPieceMuPressure.solenoidal_split`
(`NavierStokes.Unforced.Cert.ExtendedCoercivePieceMuPressure`),
`Breakdown.Coercive.Internal.WeakPieceMuReflect.reflected_pairing_bound_weak`
(`NavierStokes.Unforced.Cert.ExtendedCoercivePieceMuReflect`),
`Breakdown.Coercive.Internal.WeakPieceMuTransport.transport_bound`
(`NavierStokes.Unforced.Cert.ExtendedCoercivePieceMuTransport`) and the pointwise bounds of
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuNeg`. The proposition is stated in
`NavierStokes.Unforced.Cert.ExtendedCoerciveStatement`, is a hypothesis of
`Breakdown.CoerciveWeak.pieceDensitySmoothWeakHolds_of` and is closed in
`NavierStokes.Unforced.Cert.ExtendedCoerciveMain`.

## What stays open

The bound is for a smooth perturbation. It does not say that the positive part dominates the
losses: that is the content of the rest inequality, which the coercive theorem assumes. The
six propositions in the hypotheses are proved in other modules.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CoerciveWeak

namespace Internal.WeakPieceMu

open Coercive

variable {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ)
    (W : ℝ → Space → Space) (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (D : ℝ)
    {w₀ epsSup epsGradSup ratio : ℝ}

private theorem seminorm_eq (hm : IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio)
    (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (β : Fin nM) :
    pieceSeminormPart m P β v = (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) * (m.muP β).wt y
        * |PieceWeights.frameFreq P (m.muP β).frame ι| * velAmp v ι σ y ^ 2)) := by
  obtain ⟨K, hK⟩ := hm.mu_increment β
  have hpt : ∀ ι σ y, |PieceWeights.sgn (m.muP β).modes ι| * |PieceWeights.frameFreq P (m.muP β).frame ι|
      * (m.muP β).wt y * cnormSq (modeVel ι v σ y) = ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) * (m.muP β).wt y
        * |PieceWeights.frameFreq P (m.muP β).frame ι| * velAmp v ι σ y ^ 2 := by
    intro ι σ y
    have hs : |PieceWeights.sgn (m.muP β).modes ι| = ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) := by
      unfold PieceWeights.sgn ModeWeights.ind PieceWeights.inPiece
      by_cases h1 : ι ∈ (m.muP β).modes <;> by_cases h2 : -ι ∈ (m.muP β).modes <;> simp [h1, h2]
    have hc : velAmp v ι σ y ^ 2 = cnormSq (modeVel ι v σ y) :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hs, hc]
    ring
  unfold pieceSeminormPart
  simp only [hpt]
  have hac : ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space))
      ≪ (volume : Measure (ℝ × Space)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.AbsolutelyContinuous.prod (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      Measure.AbsolutelyContinuous.rfl
  have hvm : AEStronglyMeasurable (fun z : ℝ × Space => v z.1 z.2) volume :=
    hv.smooth.continuous.aestronglyMeasurable
  have hcn : Continuous (fun x : Fin 3 → ℂ => cnormSq x) :=
    continuous_finsetSum _ fun b _ => (continuous_norm.comp (continuous_apply b)).pow 2
  have hF : ∀ ι, AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) * (m.muP β).wt z.2
        * |PieceWeights.frameFreq P (m.muP β).frame ι| * velAmp v ι z.1 z.2 ^ 2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) := by
    intro ι
    have h1 : AEMeasurable (fun z : ℝ × Space => velAmp v ι z.1 z.2) volume :=
      Real.continuous_sqrt.measurable.comp_aemeasurable (hcn.measurable.comp_aemeasurable
        (aemeasurable_pi_iff.2 fun i => (Coercive.Internal.FieldModes.aestronglyMeasurable_modeVel hvm ι i).aemeasurable))
    have h2 : Measurable (fun z : ℝ × Space => (m.muP β).wt z.2) := hK.continuous.measurable.comp measurable_snd
    have h3 : AEMeasurable (fun z : ℝ × Space => ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) * (m.muP β).wt z.2
        * |PieceWeights.frameFreq P (m.muP β).frame ι| * velAmp v ι z.1 z.2 ^ 2) volume :=
      ((aemeasurable_const.mul h2.aemeasurable).mul aemeasurable_const).mul (h1.pow_const 2)
    exact (ENNReal.measurable_ofReal.comp_aemeasurable h3).mono_ac hac
  symm
  rw [show (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) * (m.muP β).wt y
        * |PieceWeights.frameFreq P (m.muP β).frame ι| * velAmp v ι σ y ^ 2)) = ∫⁻ z, ∑' ι : ℤ × ℤ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) * (m.muP β).wt z.2
        * |PieceWeights.frameFreq P (m.muP β).frame ι| * velAmp v ι z.1 z.2 ^ 2)
      ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) from
      (lintegral_prod _ (AEMeasurable.tsum hF)).symm, lintegral_tsum hF]
  exact tsum_congr fun ι => lintegral_prod _ (hF ι)

private theorem seminorm_finite (hm : IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio)
    (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (β : Fin nM) (hPars : ModeSquareSumHolds)
    (hDer : ModeDerivativeHolds) (hRotM : ModeRotationHolds) (hSP : SmoothPerturbationIsPerturbationHolds) :
    pieceSeminormPart m P β v < ⊤ := by
  have hp := hSP P v hv
  have hP0 : 0 < P := hm.period_pos
  obtain ⟨B, hB⟩ := hm.mu_decay
  have hwt0 : ∀ y, 0 ≤ (m.muP β).wt y := hm.mu_wt_nonneg β
  obtain ⟨K, hK⟩ := hm.mu_increment β
  have key := FrequencySeminorm.Internal.weightedFrequency_lt_top hPars hDer hRotM hp hP0 (m.muP β).wt hwt0
    hK.continuous ⟨B, fun y => ⟨(hB β y).1, (hB β y).2.1⟩⟩
  set c : ℝ := 2 * Real.pi / P + |(m.muP β).frame| with hc
  have hc0 : 0 ≤ c := add_nonneg (by positivity) (abs_nonneg _)
  have hpt : ∀ ι σ y, ENNReal.ofReal (|PieceWeights.sgn (m.muP β).modes ι|
      * |PieceWeights.frameFreq P (m.muP β).frame ι| * (m.muP β).wt y * cnormSq (modeVel ι v σ y))
      ≤ ENNReal.ofReal c * ENNReal.ofReal ((|(ι.1 : ℝ)| + |(ι.2 : ℝ)|) * (m.muP β).wt y
        * cnormSq (modeVel ι v σ y)) := by
    intro ι σ y
    rw [← ENNReal.ofReal_mul hc0]
    apply ENNReal.ofReal_le_ofReal
    have hs := abs_sgn_le (m.muP β).modes ι
    have hf := Coercive.Internal.SmoothPieceMuSeminorm.frameFreq_abs_le hP0 (m.muP β).frame ι
    have hx : 0 ≤ (m.muP β).wt y * cnormSq (modeVel ι v σ y) :=
      mul_nonneg (hwt0 y) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsf : |PieceWeights.sgn (m.muP β).modes ι| * |PieceWeights.frameFreq P (m.muP β).frame ι|
        ≤ c * (|(ι.1 : ℝ)| + |(ι.2 : ℝ)|) :=
      (mul_le_of_le_one_left (abs_nonneg _) hs).trans hf
    calc |PieceWeights.sgn (m.muP β).modes ι| * |PieceWeights.frameFreq P (m.muP β).frame ι|
          * (m.muP β).wt y * cnormSq (modeVel ι v σ y)
        = (|PieceWeights.sgn (m.muP β).modes ι| * |PieceWeights.frameFreq P (m.muP β).frame ι|)
          * ((m.muP β).wt y * cnormSq (modeVel ι v σ y)) := by ring
      _ ≤ (c * (|(ι.1 : ℝ)| + |(ι.2 : ℝ)|)) * ((m.muP β).wt y * cnormSq (modeVel ι v σ y)) :=
          mul_le_mul_of_nonneg_right hsf hx
      _ = c * ((|(ι.1 : ℝ)| + |(ι.2 : ℝ)|) * (m.muP β).wt y * cnormSq (modeVel ι v σ y)) := by ring
  unfold pieceSeminormPart
  calc _ ≤ ∑' ι : ℤ × ℤ, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal c
        * ENNReal.ofReal ((|(ι.1 : ℝ)| + |(ι.2 : ℝ)|) * (m.muP β).wt y * cnormSq (modeVel ι v σ y)) :=
        tsum_le_tsum fun ι => lintegral_mono fun σ => lintegral_mono fun y => hpt ι σ y
    _ = ENNReal.ofReal c * ∑' ι : ℤ × ℤ, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
        ENNReal.ofReal ((|(ι.1 : ℝ)| + |(ι.2 : ℝ)|) * (m.muP β).wt y * cnormSq (modeVel ι v σ y)) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun ι => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun σ => ?_
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top key

private theorem negPart_finite (hm : IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio)
    (hW : IsWeakSecondDerivState W HW D) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (β : Fin nM)
    (hPars : ModeSquareSumHolds) (hSP : SmoothPerturbationIsPerturbationHolds) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ((∑' ι : ℤ × ℤ, ENNReal.ofReal (-pieceMuRestMode m h W v (gradField v) β ι σ y))
        + ENNReal.ofReal (-pieceMuBlock m W v (gradField v) β σ y))) < ⊤ := by
  have hD := Internal.WeakPairingSplit.decay_iterated hW
  obtain ⟨B, Bg, hw⟩ : ∃ B Bg : ℝ, ∀ y, 0 ≤ (m.muP β).wt y ∧ (m.muP β).wt y ≤ B ∧ (m.muP β).wt y * (1 + ‖y‖) ^ 2 ≤ 4 * B
      ∧ PieceWeights.wtGrad (m.muP β).wt y * (1 + ‖y‖) ≤ Bg := by
    obtain ⟨B, hB⟩ := hm.mu_decay
    obtain ⟨K, hK⟩ := hm.mu_increment β
    refine ⟨B, (K : ℝ) + B, fun y => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hB β y
    have h0 := hm.mu_wt_nonneg β y
    have hg : PieceWeights.wtGrad (m.muP β).wt y ≤ K := by
      unfold PieceWeights.wtGrad
      exact norm_fderiv_le_of_lipschitz ℝ hK
    refine ⟨h0, h1, ?_, ?_⟩
    · nlinarith [mul_nonneg (sq_nonneg (‖y‖ - 1)) h0]
    · have e : PieceWeights.wtGrad (m.muP β).wt y * (1 + ‖y‖)
          = PieceWeights.wtGrad (m.muP β).wt y + ‖y‖ * PieceWeights.wtGrad (m.muP β).wt y := by ring
      linarith
  have hη := hm.mu_eta_pos β
  set K : ℝ≥0∞ := ENNReal.ofReal (B * (3 * D)) * ((h.harmonics.card : ℝ≥0∞) * 3)
    + ENNReal.ofReal ((h.harmonics.card : ℝ) * (81 * D ^ 2) / (2 * (m.muP β).eta)) * (h.harmonics.card : ℝ≥0∞)
    + ENNReal.ofReal ((1 / 2) * (m.muP β).eta * (4 * B) ^ 2)
    + 2 * ENNReal.ofReal (2 * (4 * B * (D + (1 / 2 + 2 * |(m.muP β).frame|)) + Bg + |(m.muP β).frame| * (4 * B)))
    with hK
  have hKt : K ≠ ⊤ := by
    rw [hK]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ENNReal.ofReal_ne_top⟩, ?_⟩
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by norm_num))
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
    · exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hpt : ∀ σ y, ((∑' ι : ℤ × ℤ, ENNReal.ofReal (-pieceMuRestMode m h W v (gradField v) β ι σ y))
        + ENNReal.ofReal (-pieceMuBlock m W v (gradField v) β σ y)) ≤
      K * (∑' ι : ℤ × ℤ, ENNReal.ofReal (vortAmp (gradField v) ι σ y ^ 2)
        + ∑' ι : ℤ × ℤ, ENNReal.ofReal (vortGradAmp (secondDerivField v) ι σ y ^ 2)
        + ∑' ι : ℤ × ℤ, ENNReal.ofReal (gradAmp (gradField v) ι σ y ^ 2)
        + ∑' ι : ℤ × ℤ, ENNReal.ofReal ((velAmp v ι σ y / (1 + ‖y‖)) ^ 2)) := by
    intro σ y
    obtain ⟨h0, h1, h4, hg⟩ := hw y
    have hE := Coercive.Internal.SmoothPieceMuNeg.edge_pointwise h W v hD (m.muP β).modes (m.muP β).wt σ y h0 h1
    have hP := Coercive.Internal.SmoothPieceMuNeg.press_pointwise h W v hD (m.muP β).modes (m.muP β).wt hη σ y h0 h4
    have hB := Coercive.Internal.SmoothPieceMuNeg.block_pointwise_mu m W v β hD σ y h0 h4 hg
    have hsplit : ∑' ι : ℤ × ℤ, ENNReal.ofReal (-pieceMuRestMode m h W v (gradField v) β ι σ y)
        = (∑' ι : ℤ × ℤ, ENNReal.ofReal ((m.muP β).wt y * velAmp v ι σ y
          * edgeSum h (m.muP β).modes (fun α => velAmp W α σ y) (fun κ => gradAmp (gradField v) κ σ y) ι))
        + ∑' ι : ℤ × ℤ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
          * ((∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y) ^ 2 / (2 * (m.muP β).eta)
            + (1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2 * velAmp v ι σ y ^ 2)) := by
      rw [← tsum_add]
      refine tsum_congr fun ι => ?_
      have hE0 : 0 ≤ (m.muP β).wt y * velAmp v ι σ y
          * edgeSum h (m.muP β).modes (fun α => velAmp W α σ y) (fun κ => gradAmp (gradField v) κ σ y) ι :=
        mul_nonneg (mul_nonneg (hm.mu_wt_nonneg β y) (Real.sqrt_nonneg _))
          (Coercive.edgeSum_nonneg _ _ _ _ (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) ι)
      rw [← ENNReal.ofReal_add hE0 (Coercive.Internal.SmoothPieceMuNeg.pressure_nonneg m h W v β hη ι σ y)]
      congr 1
      unfold pieceMuRestMode
      ring
    rw [hsplit]
    set A1 := ∑' ι : ℤ × ℤ, ENNReal.ofReal (vortAmp (gradField v) ι σ y ^ 2)
    set A2 := ∑' ι : ℤ × ℤ, ENNReal.ofReal (vortGradAmp (secondDerivField v) ι σ y ^ 2)
    set A3 := ∑' ι : ℤ × ℤ, ENNReal.ofReal (gradAmp (gradField v) ι σ y ^ 2)
    set A4 := ∑' ι : ℤ × ℤ, ENNReal.ofReal ((velAmp v ι σ y / (1 + ‖y‖)) ^ 2)
    have l3 : A3 ≤ A1 + A2 + A3 + A4 := le_trans le_add_self le_self_add
    have l4 : A4 ≤ A1 + A2 + A3 + A4 := le_add_self
    set A := A1 + A2 + A3 + A4 with hA
    calc _ ≤ ENNReal.ofReal (B * (3 * D)) * ((h.harmonics.card : ℝ≥0∞) * (A4 + 2 * A3))
          + (ENNReal.ofReal ((h.harmonics.card : ℝ) * (81 * D ^ 2) / (2 * (m.muP β).eta))
              * ((h.harmonics.card : ℝ≥0∞) * A4) + ENNReal.ofReal ((1 / 2) * (m.muP β).eta * (4 * B) ^ 2) * A4)
          + ENNReal.ofReal (2 * (4 * B * (D + (1 / 2 + 2 * |(m.muP β).frame|)) + Bg + |(m.muP β).frame| * (4 * B)))
            * (A3 + A4) := add_le_add (add_le_add hE hP) hB
      _ ≤ ENNReal.ofReal (B * (3 * D)) * ((h.harmonics.card : ℝ≥0∞) * (A + 2 * A))
          + (ENNReal.ofReal ((h.harmonics.card : ℝ) * (81 * D ^ 2) / (2 * (m.muP β).eta))
              * ((h.harmonics.card : ℝ≥0∞) * A) + ENNReal.ofReal ((1 / 2) * (m.muP β).eta * (4 * B) ^ 2) * A)
          + ENNReal.ofReal (2 * (4 * B * (D + (1 / 2 + 2 * |(m.muP β).frame|)) + Bg + |(m.muP β).frame| * (4 * B)))
            * (A + A) := by gcongr
      _ = K * A := by rw [hK]; ring
  calc _ ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, K * (∑' ι : ℤ × ℤ, ENNReal.ofReal (vortAmp (gradField v) ι σ y ^ 2)
        + ∑' ι : ℤ × ℤ, ENNReal.ofReal (vortGradAmp (secondDerivField v) ι σ y ^ 2)
        + ∑' ι : ℤ × ℤ, ENNReal.ofReal (gradAmp (gradField v) ι σ y ^ 2)
        + ∑' ι : ℤ × ℤ, ENNReal.ofReal ((velAmp v ι σ y / (1 + ‖y‖)) ^ 2)) :=
        lintegral_mono fun σ => lintegral_mono fun y => hpt σ y
    _ = K * (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
      (∑' ι : ℤ × ℤ, ENNReal.ofReal (vortAmp (gradField v) ι σ y ^ 2)
        + ∑' ι : ℤ × ℤ, ENNReal.ofReal (vortGradAmp (secondDerivField v) ι σ y ^ 2)
        + ∑' ι : ℤ × ℤ, ENNReal.ofReal (gradAmp (gradField v) ι σ y ^ 2)
        + ∑' ι : ℤ × ℤ, ENNReal.ofReal ((velAmp v ι σ y / (1 + ‖y‖)) ^ 2))) := by
        simp_rw [lintegral_const_mul' K _ hKt]
    _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hKt) (Coercive.Internal.SmoothPieceEps.amplitudeSeries_finite hPars hSP P v hv)

private theorem pairing_additive (hm : IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio)
    (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (β : Fin nM) (hPars : ModeSquareSumHolds)
    (Q : ℝ → Space → Space) (hQ : IsSolenoidalPartOf (smoothRight P W v) Q) (Y : ℝ → Space → Space)
    (hYm : AEStronglyMeasurable (fun z : ℝ × Space => Y z.1 z.2) volume) (hYp : IsTimePeriodic Y)
    (hY2 : periodLIntegral (fun σ y => ‖Y σ y‖ ^ 2) < ⊤)
    (hSm : AEStronglyMeasurable (fun z : ℝ × Space => smoothRight P W v z.1 z.2 - fderiv ℝ (W z.1) z.2 (v z.1 z.2)) volume)
    (hSp : IsTimePeriodic (fun σ y => smoothRight P W v σ y - fderiv ℝ (W σ) y (v σ y)))
    (hS2 : periodLIntegral (fun σ y => ‖smoothRight P W v σ y - fderiv ℝ (W σ) y (v σ y)‖ ^ 2) < ⊤)
    (hae : ∀ᵐ z : ℝ × Space, Q z.1 z.2 =
      (smoothRight P W v z.1 z.2 - fderiv ℝ (W z.1) z.2 (v z.1 z.2)) + Y z.1 z.2) :
    muPairing (fun ι y => PieceWeights.sgn (m.muP β).modes ι * (m.muP β).wt y) v Q = muPairing (fun ι y => PieceWeights.sgn (m.muP β).modes ι * (m.muP β).wt y) v (fun σ y => smoothRight P W v σ y - fderiv ℝ (W σ) y (v σ y)) + muPairing (fun ι y => PieceWeights.sgn (m.muP β).modes ι * (m.muP β).wt y) v Y := by
  obtain ⟨B, hB⟩ := Internal.WeakPairingSplit.muWeight_bound hm
  have hB' : ∀ ι y, |Coercive.Internal.SmoothPieceSplit.muWt m β ι y| ≤ B := hB β
  have hwm := Internal.WeakPairingSplit.muWeight_measurable hm β
  have hU := Coercive.Internal.SmoothWeightSplit.scaledField_square hv
  have hSs : ModeL2Internal.IsSquareField (fun σ y => smoothRight P W v σ y - fderiv ℝ (W σ) y (v σ y)) := ⟨hSm, hSp, hS2⟩
  have hYs : ModeL2Internal.IsSquareField Y := ⟨hYm, hYp, hY2⟩
  have e : ∀ X : ℝ → Space → Space, muPairing (fun ι y => PieceWeights.sgn (m.muP β).modes ι * (m.muP β).wt y) v X
      = ∑' ι, ModeL2Internal.weightedModeTerm (Coercive.Internal.SmoothPieceSplit.muWt m β)
        (scaledField v) X ι :=
    fun X => Coercive.Internal.SmoothPieceSplit.muPairing_eq_scaled _ v X
  obtain ⟨K, hK⟩ := ModeL2Internal.weightedMode_bound hPars (Coercive.Internal.SmoothPieceSplit.muWt m β) hwm hB' hU
  have hsS := (hK _ _ hSs hSs).1
  have hsY := (hK _ _ hYs hYs).1
  rw [e Q, e, e Y, ← hsS.tsum_add hsY]
  refine tsum_congr fun ι => ?_
  exact modeTerm_add_of_ae (Coercive.Internal.SmoothPieceSplit.muWt m β ι) (scaledField v) Q
    (fun σ y => smoothRight P W v σ y - fderiv ℝ (W σ) y (v σ y)) Y ι
    (modeVel_add_ae (X := fun σ y => smoothRight P W v σ y - fderiv ℝ (W σ) y (v σ y)) (Y := Y) (Z := Q) hPars
      hSm hSp hS2 hYm hYp hY2 hQ.1 hQ.2.1 hQ.2.2.1 hae ι)
    (ModeL2Internal.integrable_weightedMode hPars _ hwm hB' hU hSs ι)
    (ModeL2Internal.integrable_weightedMode hPars _ hwm hB' hU hYs ι)

/-- The pairing of the velocity modes of a piece with a reflected field `Y` is at least minus the
integral of the Young series. Here `Y` is measurable, periodic and square integrable, each of its
modes has the same integrated squared norm as the mode of `(v·∇)W`, and the series of Young's
inequality with the parameter `eta` of the piece has a finite integral. The proof is
`Coercive.Internal.WeakPieceMuReflect.reflected_pairing_bound_weak` for a model with
`IsWeakSecondDerivState`, which is continuously differentiable, periodic and divergence free. -/
private theorem reflected_pairing_bound (hm : IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio)
    (hW : IsWeakSecondDerivState W HW D) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (β : Fin nM)
    (hPars : ModeSquareSumHolds) (Y : ℝ → Space → Space)
    (hYm : AEStronglyMeasurable (fun z : ℝ × Space => Y z.1 z.2) volume) (hYp : IsTimePeriodic Y)
    (hY2 : periodLIntegral (fun σ y => ‖Y σ y‖ ^ 2) < ⊤)
    (hYmodes : ∀ ι : ℤ × ℤ, (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι Y σ y)))
      = ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι (fun σ y => fderiv ℝ (W σ) y (v σ y)) σ y)))
    (hPr : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
        * ((∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y) ^ 2 / (2 * (m.muP β).eta)
          + (1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2 * velAmp v ι σ y ^ 2))) < ⊤) :
    -(∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
        * ((∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y) ^ 2 / (2 * (m.muP β).eta)
          + (1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2 * velAmp v ι σ y ^ 2))).toReal
      ≤ muPairing (fun ι y => PieceWeights.sgn (m.muP β).modes ι * (m.muP β).wt y) v Y := by
  exact Coercive.Internal.WeakPieceMuReflect.reflected_pairing_bound_weak m P h w W HW hm hW.smooth hW.periodic
    hW.divergence_free v hv β hPars Y hYm hYp hY2 hYmodes hPr

/-- The frequency series minus the edge series and minus the block term is at most `muPairing` of
`v` and `L v - (v·∇)W`. The three integrals over a period and space are assumed finite, the model
has a weak second derivative, and the six propositions of `pieceMuEstimateSmoothWeakHolds_of` are
hypotheses. The proof is `Coercive.Internal.WeakPieceMuTransport.transport_bound`, with the decay of
the derivatives of `W` from `WeakPairingSplit.decay_iterated`. -/
private theorem transport_bound (hm : IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio)
    (hW : IsWeakSecondDerivState W HW D) (hwb : ∃ B, ∀ y, w y ≤ B) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (β : Fin nM)
    (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds) (hRotM : ModeRotationHolds)
    (hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds) (hSsp : WeightedSumSecondPartialsPairingHolds)
    (hA : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) * (m.muP β).wt y
        * |PieceWeights.frameFreq P (m.muP β).frame ι| * velAmp v ι σ y ^ 2)) < ⊤)
    (hE : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal ((m.muP β).wt y * velAmp v ι σ y
        * edgeSum h (m.muP β).modes (fun α => velAmp W α σ y) (fun κ => gradAmp (gradField v) κ σ y) ι)) < ⊤)
    (hBk : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-pieceMuBlock m W v (gradField v) β σ y)) < ⊤) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) * (m.muP β).wt y
        * |PieceWeights.frameFreq P (m.muP β).frame ι| * velAmp v ι σ y ^ 2)).toReal - (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal ((m.muP β).wt y * velAmp v ι σ y
        * edgeSum h (m.muP β).modes (fun α => velAmp W α σ y) (fun κ => gradAmp (gradField v) κ σ y) ι)).toReal - (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-pieceMuBlock m W v (gradField v) β σ y)).toReal ≤ muPairing (fun ι y => PieceWeights.sgn (m.muP β).modes ι * (m.muP β).wt y) v (fun σ y => smoothRight P W v σ y - fderiv ℝ (W σ) y (v σ y)) := by
  exact Coercive.Internal.WeakPieceMuTransport.transport_bound m P h w W HW hm hW.smooth hW.periodic
    hW.divergence_free ⟨D, Internal.WeakPairingSplit.decay_iterated hW⟩ hwb v hv β hPars hDer hRotM hSolenoidal hSP hSsp hA hE hBk

/-- The pairing with the solenoidal part `Q` of `L v` is at least the pairing with `L v - (v·∇)W`
minus the integral of the Young series. The pairing is `muPairing` with the signed weight of a
velocity piece, and the series is assumed to have a finite integral. The proof writes
`Q = (L v - (v·∇)W) + Y` almost everywhere with `WeakPieceMuPressure.solenoidal_split`, splits the
pairing with `pairing_additive`, and bounds the part of `Y` with `reflected_pairing_bound`, whose
hypothesis on modes comes from `solenoidal_reflection_modes`. -/
private theorem pressure_bound (hm : IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio)
    (hW : IsWeakSecondDerivState W HW D) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (β : Fin nM)
    (hPars : ModeSquareSumHolds) (hSolenoidal : SolenoidalModeHolds)
    (Q : ℝ → Space → Space) (hQ : IsSolenoidalPartOf (smoothRight P W v) Q)
    (hPr : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
        * ((∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y) ^ 2 / (2 * (m.muP β).eta)
          + (1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2 * velAmp v ι σ y ^ 2))) < ⊤) :
    muPairing (fun ι y => PieceWeights.sgn (m.muP β).modes ι * (m.muP β).wt y) v (fun σ y => smoothRight P W v σ y - fderiv ℝ (W σ) y (v σ y)) - (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
        * ((∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y) ^ 2 / (2 * (m.muP β).eta)
          + (1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2 * velAmp v ι σ y ^ 2))).toReal ≤ muPairing (fun ι y => PieceWeights.sgn (m.muP β).modes ι * (m.muP β).wt y) v Q := by
  obtain ⟨hFm, hFp, hF2, hSm, hSp, hS2, Q', hQ', hae⟩ :=
    Internal.WeakPieceMuPressure.solenoidal_split hSolenoidal hW hv Q hQ
  obtain ⟨hYm, hYp, hY2, hYmodes⟩ :=
    solenoidal_reflection_modes hPars hSolenoidal (fun σ y => fderiv ℝ (W σ) y (v σ y)) Q' hFm hFp hF2 hQ'
  have hadd := pairing_additive m P h w W HW hm v hv β hPars Q hQ _ hYm hYp hY2 hSm hSp hS2 hae
  have hb := reflected_pairing_bound m P h w W HW D hm hW v hv β hPars _ hYm hYp hY2 hYmodes hPr
  linarith

end Internal.WeakPieceMu

open Coercive Internal.WeakPieceMu in
/-- The velocity estimate `PieceMuEstimateSmoothWeakHolds` follows from the six propositions in the
hypotheses. It gives, for admissible piece weights, a model with weak second derivative, a bounded
weight function, a smooth perturbation `v`, the solenoidal part `Q` of `L v` and a velocity piece,
the bound `IsSplitLowerBound` for `muPairing` of `v` and `Q` minus `cμ` times the part of the
seminorm of the piece. The proof adds `pressure_bound` and `transport_bound`, identifies the part of
the seminorm with the frequency series by `seminorm_eq`, and concludes with
`Coercive.splitLowerBound_of_nonpos`. -/
theorem pieceMuEstimateSmoothWeakHolds_of (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds)
    (hRotM : ModeRotationHolds) (hSolenoidal : SolenoidalModeHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    (hSsp : WeightedSumSecondPartialsPairingHolds) : PieceMuEstimateSmoothWeakHolds := by
  intro C nE nM m P h w W HW D w₀ epsSup epsGradSup ratio hm hW hwb v hv Q hQ β
  have hcμ : 0 ≤ 1 - m.cμ := by linarith [hm.cμ_lt_one]
  have hη : 0 < (m.muP β).eta := hm.mu_eta_pos β
  have hφ : ∀ y, 0 ≤ (m.muP β).wt y := hm.mu_wt_nonneg β
  have hvel : ∀ (X : ℝ → Space → Space) ι σ y, 0 ≤ velAmp X ι σ y := fun _ _ _ _ => Real.sqrt_nonneg _
  have hgr : ∀ (G : ℝ → Space → (Space →L[ℝ] Space)) ι σ y, 0 ≤ gradAmp G ι σ y :=
    fun _ _ _ _ => Real.sqrt_nonneg _
  have hE0 : ∀ σ y ι, 0 ≤ (m.muP β).wt y * velAmp v ι σ y
        * edgeSum h (m.muP β).modes (fun α => velAmp W α σ y) (fun κ => gradAmp (gradField v) κ σ y) ι := fun σ y ι =>
    mul_nonneg (mul_nonneg (hφ y) (hvel _ _ _ _))
      (Coercive.edgeSum_nonneg _ _ _ _ (fun _ => hvel _ _ _ _) (fun _ => hgr _ _ _ _) ι)
  have hP0 : ∀ σ y ι, 0 ≤ ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
        * ((∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y) ^ 2 / (2 * (m.muP β).eta)
          + (1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2 * velAmp v ι σ y ^ 2) := fun σ y ι =>
    mul_nonneg (Coercive.Internal.PieceAbsorb.ind_nonneg _) (add_nonneg (div_nonneg (sq_nonneg _) (by linarith))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hη.le) (sq_nonneg _)) (sq_nonneg _)))
  have hRestEq : ∀ σ y ι, -pieceMuRestMode m h W v (gradField v) β ι σ y = (m.muP β).wt y * velAmp v ι σ y
        * edgeSum h (m.muP β).modes (fun α => velAmp W α σ y) (fun κ => gradAmp (gradField v) κ σ y) ι + ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
        * ((∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y) ^ 2 / (2 * (m.muP β).eta)
          + (1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2 * velAmp v ι σ y ^ 2) := by
    intro σ y ι
    unfold pieceMuRestMode
    ring
  have hR : ∀ σ y ι, pieceMuRestMode m h W v (gradField v) β ι σ y ≤ 0 := by
    intro σ y ι
    have := hRestEq σ y ι
    linarith [hE0 σ y ι, hP0 σ y ι]
  have hB : ∀ σ y, pieceMuBlock m W v (gradField v) β σ y ≤ 0 := by
    intro σ y
    unfold pieceMuBlock
    have h1 := hφ y
    have h2 := Breakdown.Coercive.Internal.SmoothPieceEps.frameSpeedSup_nonneg W (m.muP β).frame y
    have h3 : 0 ≤ PieceWeights.wtGrad (m.muP β).wt y := norm_nonneg _
    have h4 := Breakdown.Coercive.Internal.SmoothPieceEps.pieceNorm_nonneg' (m.muP β).modes (fun κ => gradAmp (gradField v) κ σ y)
    have h5 := Breakdown.Coercive.Internal.SmoothPieceEps.pieceNorm_nonneg' (m.muP β).modes (fun κ => velAmp v κ σ y)
    have e1 := mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg h1 h2) h3) h4) h5
    have e2 := mul_nonneg (mul_nonneg h1 (abs_nonneg (m.muP β).frame))
      (sq_nonneg (pieceNorm (m.muP β).modes (fun κ => velAmp v κ σ y)))
    linarith
  have hPosEq : ∀ σ y ι, ENNReal.ofReal (pieceMuPos m P v β ι σ y)
      = ENNReal.ofReal (1 - m.cμ) * ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) * (m.muP β).wt y
        * |PieceWeights.frameFreq P (m.muP β).frame ι| * velAmp v ι σ y ^ 2) := by
    intro σ y ι
    rw [← ENNReal.ofReal_mul hcμ]
    congr 1
    unfold pieceMuPos
    ring
  have hA : ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (pieceMuPos m P v β ι σ y)
      = ENNReal.ofReal (1 - m.cμ) * (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) * (m.muP β).wt y
        * |PieceWeights.frameFreq P (m.muP β).frame ι| * velAmp v ι σ y ^ 2)) := by
    simp only [hPosEq, ENNReal.tsum_mul_left]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext σ
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hNeq : ∀ σ y, ((∑' ι : ℤ × ℤ, ENNReal.ofReal (-pieceMuRestMode m h W v (gradField v) β ι σ y))
        + ENNReal.ofReal (-pieceMuBlock m W v (gradField v) β σ y))
      = (∑' ι : ℤ × ℤ, ENNReal.ofReal ((m.muP β).wt y * velAmp v ι σ y
        * edgeSum h (m.muP β).modes (fun α => velAmp W α σ y) (fun κ => gradAmp (gradField v) κ σ y) ι)) + (∑' ι : ℤ × ℤ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
        * ((∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y) ^ 2 / (2 * (m.muP β).eta)
          + (1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2 * velAmp v ι σ y ^ 2)))
        + ENNReal.ofReal (-pieceMuBlock m W v (gradField v) β σ y) := by
    intro σ y
    rw [← tsum_add]
    congr 1
    refine tsum_congr fun ι => ?_
    rw [hRestEq, ENNReal.ofReal_add (hE0 σ y ι) (hP0 σ y ι)]
  have hsup : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal ((m.muP β).wt y * velAmp v ι σ y
        * edgeSum h (m.muP β).modes (fun α => velAmp W α σ y) (fun κ => gradAmp (gradField v) κ σ y) ι)) + (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
        * ((∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y) ^ 2 / (2 * (m.muP β).eta)
          + (1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2 * velAmp v ι σ y ^ 2))) + (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-pieceMuBlock m W v (gradField v) β σ y)) ≤ (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ((∑' ι : ℤ × ℤ, ENNReal.ofReal (-pieceMuRestMode m h W v (gradField v) β ι σ y))
        + ENNReal.ofReal (-pieceMuBlock m W v (gradField v) β σ y))) := by
    refine ((add_le_add (le_lintegral_add _ _) le_rfl).trans (le_lintegral_add _ _)).trans ?_
    refine lintegral_mono fun σ => ?_
    refine ((add_le_add (le_lintegral_add _ _) le_rfl).trans (le_lintegral_add _ _)).trans ?_
    exact le_of_eq (lintegral_congr fun y => (hNeq σ y).symm)
  have hN := negPart_finite m P h w W HW D hm hW v hv β hPars hSP
  have hSem := seminorm_eq m P h w W HW hm v hv β
  have hSemF := seminorm_finite m P h w W HW hm v hv β hPars hDer hRotM hSP
  rw [hSem] at hSemF
  have hEf : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal ((m.muP β).wt y * velAmp v ι σ y
        * edgeSum h (m.muP β).modes (fun α => velAmp W α σ y) (fun κ => gradAmp (gradField v) κ σ y) ι)) < ⊤ := ((le_self_add.trans le_self_add).trans hsup).trans_lt hN
  have hPf : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
        * ((∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y) ^ 2 / (2 * (m.muP β).eta)
          + (1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2 * velAmp v ι σ y ^ 2))) < ⊤ := ((le_add_self.trans le_self_add).trans hsup).trans_lt hN
  have hPr := pressure_bound m P h w W HW D hm hW v hv β hPars hSolenoidal Q hQ hPf
  have hBf : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-pieceMuBlock m W v (gradField v) β σ y)) < ⊤ := (le_add_self.trans hsup).trans_lt hN
  have hTr := transport_bound m P h w W HW D hm hW hwb v hv β hPars hDer hRotM hSolenoidal hSP hSsp hSemF hEf hBf
  have hsum := ENNReal.toReal_mono hN.ne hsup
  rw [ENNReal.toReal_add (ENNReal.add_lt_top.2 ⟨hEf, hPf⟩).ne hBf.ne,
    ENNReal.toReal_add hEf.ne hPf.ne] at hsum
  refine Coercive.splitLowerBound_of_nonpos _ _ _ _ hR hB ?_ hN ?_
  · rw [hA]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSemF
  · rw [hA, ENNReal.toReal_mul, ENNReal.toReal_ofReal hcμ, hSem]
    nlinarith [hm.cμ_pos]

end CoerciveWeak

end Breakdown
