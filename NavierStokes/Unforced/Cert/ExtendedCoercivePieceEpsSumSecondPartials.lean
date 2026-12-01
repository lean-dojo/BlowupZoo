/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCore
public import NavierStokes.Unforced.Cert.ExtendedCoerciveStatement

/-!
# The Laplacian term of the vorticity estimate

In the vorticity estimate, the pairing of `-Δv` with the vorticity modes of a piece is at least
minus a term with the gradient of the weight.
`Breakdown.CoerciveWeak.Internal.ExtendedPieceEpsSumSecondPartials.weakSumSecondPartialsLower`
derives from four node propositions that this term plus the summed pairing terms of a smooth `v`
with `-Δv` has a nonnegative integral over a period.
`Breakdown.CoerciveWeak.Internal.ExtendedPieceEpsSumSecondPartials.weakPairingExchange` exchanges
the sum over the modes with the integral in `epsPairing`, and both results assume admissible piece
weights. `NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps` uses both.

## Motivation

The linearized operator contains `-Δv`. In the vorticity estimate its pairing with the
vorticity modes of a piece, weighted by `i` times the signed weight, must be bounded from
below. This module shows that the pairing is at least minus a term with the gradient of the
weight. It also exchanges the sum over the modes with the integral in the pairing. It serves
the vorticity estimate in the coercive estimate of an extended certificate (question
`unforced`).

## The idea

For one mode `ω_ι` of the vorticity and a real weight `a(y)`, the real part of
`i a ⟨ω_ι, -Δω_ι⟩` is `a` times a difference of two terms of the form `⟨Δp, q⟩`, with the
real and imaginary parts of the mode. Integration by parts moves one derivative: the terms
with `a |∇ω_ι|²` cancel, and what remains is a term with `∇a`, at most
`|∇a| |∇ω_ι| |ω_ι|`. Summing over the modes of the piece and using the inequality of Cauchy
and Schwarz gives the quantity `gradPart`: the norm of the gradient of the weight times the
norms of the modes of `∇ω` and of `ω` on the piece. The exchange of sum and integral uses
that the squared amplitudes of the gradient modes are summable with integrable sum.

## Main results

* **all**
  `Breakdown.CoerciveWeak.Internal.ExtendedPieceEpsSumSecondPartials.weakSumSecondPartialsLower`:
  for admissible piece weights, a smooth perturbation `v` and a vorticity piece, the pairing
  terms of `v` with `-Δv` are summable over the modes at almost every point, the function
  `gradPart` plus their sum is integrable over a period, and its integral is nonnegative.
* **all** `Breakdown.CoerciveWeak.Internal.ExtendedPieceEpsSumSecondPartials.weakPairingExchange`:
  for a field `F` whose gradient is measurable, periodic and square integrable over a period,
  the pairing terms of `v` with `F` are summable at almost every point, their sum is
  integrable over a period, and `epsPairing` of `v` and `F` is the integral of the sum.
* **all**
  `Breakdown.CoerciveWeak.Internal.ExtendedPieceEpsSumSecondPartials.weakGradPartIntegrable`:
  the function `gradPart` of the piece is integrable over a period.

And 1 further lemma: the integral of `gradPart` plus `epsPairing` of `v` and `-Δv` is
nonnegative. The module also has three private lemmas.

## Relations

The module uses the proposition `Breakdown.Coercive.WeightedSumSecondPartialsPairingHolds`
of `NavierStokes.Unforced.Cert.CoerciveNodes`, an integration by parts with a Lipschitz
weight, and the pairing terms of `NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCore`.
Its results are used by `NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsRotation`.

## What stays open

Nothing beyond the hypotheses: the statements do not involve the model profile, only the
weights and the smooth perturbation. The propositions in the hypotheses are proved in other
modules.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CoerciveWeak

namespace Internal.ExtendedPieceEpsSumSecondPartials

open Coercive Internal.SmoothPieceEpsCore Internal.PieceAbsorb

section Parts

variable {C : Type} {nE nM : ℕ} {m : PieceWeights C nE nM} {P : ℝ} {h : HarmonicBounds} {w : Space → ℝ}
  {W : ℝ → Space → Space} {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
  {w₀ epsSup epsGradSup ratio : ℝ} {v : ℝ → Space → Space}

/-- If `ModeSquareSumHolds` and `SmoothPerturbationIsPerturbationHolds`, the sum over the modes and
the integral over a period exchange in `epsPairing`. Let the piece weights be admissible, `v` a
smooth perturbation and `F` a field whose gradient is measurable, periodic and square integrable
over a period. Then for each vorticity piece the pairing terms `pieceTerm` of `v` with `F` are
summable at almost every point, their sum is integrable over a period, and `epsPairing` of `v` and
`F` with the signed weight of the piece is the integral of the sum. -/
theorem weakPairingExchange (hPars : ModeSquareSumHolds) (hSP : SmoothPerturbationIsPerturbationHolds)
    (hm : IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio) (hv : IsSmoothPerturbation P v) (β : Fin nE) {F : ℝ → Space → Space}
    (hFm : AEStronglyMeasurable (fun z : ℝ × Space => gradField F z.1 z.2) volume)
    (hFp : IsTimePeriodic (gradField F))
    (hF2 : periodLIntegral (fun σ y => matSq (gradField F σ y)) < ⊤) :
    (∀ᵐ z ∂slabMeasure, Summable (fun ι : ℤ × ℤ =>
        pieceTerm (m.epsP β).modes (m.epsP β).wt v F ι z.1 z.2)) ∧
      Integrable (fun z : ℝ × Space => ∑' ι : ℤ × ℤ,
        pieceTerm (m.epsP β).modes (m.epsP β).wt v F ι z.1 z.2) slabMeasure ∧
      epsPairing (fun ι y => PieceWeights.sgn (m.epsP β).modes ι * (m.epsP β).wt y) v F
        = ∫ z, (∑' ι : ℤ × ℤ,
          pieceTerm (m.epsP β).modes (m.epsP β).wt v F ι z.1 z.2) ∂slabMeasure := by
  have hp := hSP P v hv
  obtain ⟨K, hK⟩ := hm.eps_increment β
  have hwc : Continuous (m.epsP β).wt := hK.continuous
  have hwt0 : ∀ y, 0 ≤ (m.epsP β).wt y := hm.eps_wt_nonneg β
  have hwtB : ∀ y, (m.epsP β).wt y ≤ epsSup := fun y =>
    le_trans (Finset.single_le_sum (f := fun b => (m.epsP b).wt y) (fun b _ => hm.eps_wt_nonneg b y)
      (Finset.mem_univ β)) (hm.eps_sum_le y)
  set T := (m.epsP β).modes
  set wt := (m.epsP β).wt
  have hc : ∀ ι y, |PieceWeights.sgn T ι * wt y| ≤ epsSup := fun ι y => by
    rw [abs_mul, abs_of_nonneg (hwt0 y)]
    exact le_trans (mul_le_of_le_one_left (hwt0 y) (abs_sgn_le T ι)) (hwtB y)
  have hA := Internal.FieldModes.integrable_cnormSq_modeGrad hPars hp.measurable_gradient
    hp.periodic_gradient hp.gradient_finite
  have hB := Internal.FieldModes.integrable_cnormSq_modeGrad hPars hFm hFp hF2
  have sA := Internal.FieldModes.summable_integral_cnormSq_modeGrad hPars hp.measurable_gradient
    hp.periodic_gradient hp.gradient_finite
  have sB := Internal.FieldModes.summable_integral_cnormSq_modeGrad hPars hFm hFp hF2
  have hfm : ∀ ι, AEStronglyMeasurable (fun z : ℝ × Space => pieceTerm T wt v F ι z.1 z.2) slabMeasure := by
    intro ι
    have hΦ : Continuous (fun q : Space × (Fin 3 × Fin 3 → ℂ) × (Fin 3 × Fin 3 → ℂ) =>
        (Complex.I * ((PieceWeights.sgn T ι * wt q.1 : ℝ) : ℂ) * cdot (curlOfGrad q.2.1) (curlOfGrad q.2.2)).re) := by
      unfold cdot curlOfGrad
      fun_prop
    have hq : AEMeasurable (fun z : ℝ × Space =>
        (z.2, modeGrad ι (gradField v) z.1 z.2, modeGrad ι (gradField F) z.1 z.2)) slabMeasure :=
      measurable_snd.aemeasurable.prodMk ((Internal.FieldModes.aemeasurable_modeGrad hp.measurable_gradient ι).prodMk
        (Internal.FieldModes.aemeasurable_modeGrad hFm ι))
    exact (hΦ.measurable.comp_aemeasurable hq).aestronglyMeasurable
  have hbound : ∀ (ι : ℤ × ℤ) (z : ℝ × Space), |pieceTerm T wt v F ι z.1 z.2| ≤ epsSup *
      (cnormSq (modeGrad ι (gradField v) z.1 z.2) + cnormSq (modeGrad ι (gradField F) z.1 z.2)) := fun ι z =>
    (Internal.FieldModes.abs_curlTerm_le _ _ _).trans (mul_le_mul_of_nonneg_right (hc ι z.2)
      (add_nonneg (cnorm_nonneg _) (cnorm_nonneg _)))
  have hfi : ∀ ι, Integrable (fun z : ℝ × Space => pieceTerm T wt v F ι z.1 z.2) slabMeasure := fun ι =>
    Integrable.mono' (((hA ι).add (hB ι)).const_mul epsSup) (hfm ι)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hbound ι z)
  have hbd : ∀ ι, ∫⁻ z, ENNReal.ofReal |pieceTerm T wt v F ι z.1 z.2| ∂slabMeasure ≤
      ENNReal.ofReal (epsSup * ((∫ z, cnormSq (modeGrad ι (gradField v) z.1 z.2) ∂slabMeasure)
        + ∫ z, cnormSq (modeGrad ι (gradField F) z.1 z.2) ∂slabMeasure)) := by
    intro ι
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi ι).abs (ae_of_all _ fun _ => abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (∫ z, |pieceTerm T wt v F ι z.1 z.2| ∂slabMeasure)
        ≤ ∫ z, epsSup * (cnormSq (modeGrad ι (gradField v) z.1 z.2)
          + cnormSq (modeGrad ι (gradField F) z.1 z.2)) ∂slabMeasure :=
          integral_mono (hfi ι).abs (((hA ι).add (hB ι)).const_mul _) (fun z => hbound ι z)
      _ = _ := by rw [integral_const_mul, integral_add (hA ι) (hB ι)]
  have hs : Summable (fun ι : ℤ × ℤ => epsSup * ((∫ z, cnormSq (modeGrad ι (gradField v) z.1 z.2) ∂slabMeasure)
        + ∫ z, cnormSq (modeGrad ι (gradField F) z.1 z.2) ∂slabMeasure)) := (sA.add sB).mul_left epsSup
  have hs0 : ∀ ι : ℤ × ℤ, 0 ≤ epsSup * ((∫ z, cnormSq (modeGrad ι (gradField v) z.1 z.2) ∂slabMeasure)
        + ∫ z, cnormSq (modeGrad ι (gradField F) z.1 z.2) ∂slabMeasure) := fun ι =>
    mul_nonneg (le_trans (hwt0 0) (hwtB 0)) (add_nonneg
      (integral_nonneg fun _ => cnorm_nonneg _)
      (integral_nonneg fun _ => cnorm_nonneg _))
  have hfin : ∑' ι, ∫⁻ z, ENNReal.ofReal |pieceTerm T wt v F ι z.1 z.2| ∂slabMeasure ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbd)
    rw [← ENNReal.ofReal_tsum_of_nonneg hs0 hs]
    exact ENNReal.ofReal_ne_top
  obtain ⟨h1, h2, h3⟩ := exchange_of_bound (f := fun ι z => pieceTerm T wt v F ι z.1 z.2) hfm hfin
  refine ⟨h1, h2, ?_⟩
  rw [epsPairing_eq_tsum, ← h3]
  exact tsum_congr fun ι => (integral_prod _ (hfi ι)).symm


/-- If `ModeSquareSumHolds`, `ModeDerivativeHolds` and `SmoothPerturbationIsPerturbationHolds`,
`gradPart` of a vorticity piece is integrable over a period. Here the piece weights are admissible,
`v` is a smooth perturbation, and `gradPart` is the norm of the gradient of the weight times the
norms over the piece of the modes of `∇ω` and of `ω`, with `ω = curl v`. -/
theorem weakGradPartIntegrable (hPars : ModeSquareSumHolds) (_hDer : ModeDerivativeHolds)
    (hSP : SmoothPerturbationIsPerturbationHolds)
    (hm : IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio) (hv : IsSmoothPerturbation P v) (β : Fin nE) :
    Integrable (fun z : ℝ × Space => gradPart (m.epsP β).modes (m.epsP β).wt v z.1 z.2) slabMeasure := by
  have hp := hSP P v hv
  obtain ⟨K, hK⟩ := hm.eps_increment β
  have hG := hp.measurable_gradient
  have hH := hp.measurable_secondDeriv
  have hgm : AEMeasurable (fun z : ℝ × Space => PieceWeights.wtGrad (m.epsP β).wt z.2) volume :=
    ((measurable_fderiv ℝ (m.epsP β).wt).norm.comp measurable_snd).aemeasurable
  have n1 := aem_pieceNorm (m.epsP β).modes (g := fun z κ => vortGradAmp (secondDerivField v) κ z.1 z.2)
    (fun κ => Coercive.aem_vortGradAmp hH κ)
  have n2 := aem_pieceNorm (m.epsP β).modes (g := fun z κ => vortAmp (gradField v) κ z.1 z.2)
    (fun κ => Coercive.aem_vortAmp hG κ)
  have hmeas : AEStronglyMeasurable (fun z : ℝ × Space => gradPart (m.epsP β).modes (m.epsP β).wt v z.1 z.2)
      slabMeasure := by
    rw [slabMeasure_eq]
    unfold gradPart
    exact ((hgm.mul n1).mul n2).aestronglyMeasurable.restrict
  have hpn : ∀ (g : ℤ × ℤ → ℝ), ENNReal.ofReal (pieceNorm (m.epsP β).modes g ^ 2)
      ≤ ∑' κ, ENNReal.ofReal (g κ ^ 2) := by
    intro g
    have h0 : ∀ κ, 0 ≤ ModeWeights.ind (PieceWeights.inPiece (m.epsP β).modes κ) * g κ ^ 2 := fun κ =>
      mul_nonneg (by unfold ModeWeights.ind; split_ifs <;> norm_num) (sq_nonneg _)
    have hle : ∀ κ, ENNReal.ofReal (ModeWeights.ind (PieceWeights.inPiece (m.epsP β).modes κ) * g κ ^ 2)
        ≤ ENNReal.ofReal (g κ ^ 2) := fun κ => by
      refine ENNReal.ofReal_le_ofReal ?_
      have : ModeWeights.ind (PieceWeights.inPiece (m.epsP β).modes κ) ≤ 1 := by
        unfold ModeWeights.ind; split_ifs <;> norm_num
      nlinarith [sq_nonneg (g κ)]
    unfold pieceNorm
    rw [Real.sq_sqrt (tsum_nonneg h0)]
    by_cases hs : Summable (fun κ => ModeWeights.ind (PieceWeights.inPiece (m.epsP β).modes κ) * g κ ^ 2)
    · rw [ENNReal.ofReal_tsum_of_nonneg h0 hs]
      exact tsum_le_tsum hle
    · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
      exact zero_le
  have hwg : ∀ y, PieceWeights.wtGrad (m.epsP β).wt y ≤ K := fun y => norm_fderiv_le_of_lipschitz ℝ hK
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hpt : ∀ z : ℝ × Space, ‖gradPart (m.epsP β).modes (m.epsP β).wt v z.1 z.2‖ₑ ≤
      ENNReal.ofReal (K / 2) * ((∑' ι : ℤ × ℤ, ENNReal.ofReal (vortAmp (gradField v) ι z.1 z.2 ^ 2)
        + ∑' ι : ℤ × ℤ, ENNReal.ofReal (vortGradAmp (secondDerivField v) ι z.1 z.2 ^ 2)
        + ∑' ι : ℤ × ℤ, ENNReal.ofReal (gradAmp (gradField v) ι z.1 z.2 ^ 2)
        + ∑' ι : ℤ × ℤ, ENNReal.ofReal ((velAmp v ι z.1 z.2 / (1 + ‖z.2‖)) ^ 2))) := by
    intro z
    set p1 := pieceNorm (m.epsP β).modes (fun κ => vortGradAmp (secondDerivField v) κ z.1 z.2)
    set p2 := pieceNorm (m.epsP β).modes (fun κ => vortAmp (gradField v) κ z.1 z.2)
    have hp1 : 0 ≤ p1 := Real.sqrt_nonneg _
    have hp2 : 0 ≤ p2 := Real.sqrt_nonneg _
    have hw0 : 0 ≤ PieceWeights.wtGrad (m.epsP β).wt z.2 := norm_nonneg _
    have hgp : 0 ≤ gradPart (m.epsP β).modes (m.epsP β).wt v z.1 z.2 := by
      unfold gradPart; exact mul_nonneg (mul_nonneg hw0 hp1) hp2
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hgp]
    have hb : gradPart (m.epsP β).modes (m.epsP β).wt v z.1 z.2 ≤ K / 2 * p1 ^ 2 + K / 2 * p2 ^ 2 := by
      unfold gradPart
      have h1 : PieceWeights.wtGrad (m.epsP β).wt z.2 * p1 * p2 ≤ K * p1 * p2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hwg z.2) hp1) hp2
      nlinarith [sq_nonneg (p1 - p2), mul_nonneg hK0 (sq_nonneg (p1 - p2))]
    calc ENNReal.ofReal (gradPart (m.epsP β).modes (m.epsP β).wt v z.1 z.2)
        ≤ ENNReal.ofReal (K / 2 * p1 ^ 2 + K / 2 * p2 ^ 2) := ENNReal.ofReal_le_ofReal hb
      _ = ENNReal.ofReal (K / 2) * (ENNReal.ofReal (p2 ^ 2) + ENNReal.ofReal (p1 ^ 2)) := by
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left
          (le_trans (add_le_add (hpn _) (hpn _)) (le_trans le_self_add le_self_add)) zero_le
  refine ⟨hmeas, ?_⟩
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (lintegral_prod_le _) ?_)
  exact Internal.SmoothPieceEps.amplitudeSeries_finite hPars hSP P v hv

/-- The integral of `SmoothPieceEpsCore.gradPart` over a period plus `epsPairing` of `v` and `-Δv`
with the signed weight is nonnegative. It holds for admissible piece weights and a smooth
perturbation `v`, under `ModeSquareSumHolds`, `ModeDerivativeHolds`,
`SmoothPerturbationIsPerturbationHolds` and `WeightedSumSecondPartialsPairingHolds`. The proof
bounds each mode from below by minus `|∇(sgn · wt)| |∇ω_ι| |ω_ι|` with
`SmoothEpsSumSecondPartials.mode_lower`, sums over the modes, and bounds the sum by `gradPart` with
`SmoothPieceEpsCore.piece_sum_mul_le`. -/
theorem weakSumSecondPartialsPairingLower (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds)
    (hSP : SmoothPerturbationIsPerturbationHolds) (hSsp : WeightedSumSecondPartialsPairingHolds)
    (hm : IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio) (hv : IsSmoothPerturbation P v) (β : Fin nE) :
    0 ≤ (∫ z, gradPart (m.epsP β).modes (m.epsP β).wt v z.1 z.2 ∂slabMeasure)
      + epsPairing (fun ι y => PieceWeights.sgn (m.epsP β).modes ι * (m.epsP β).wt y) v (negSumSecondPartials v) := by
  -- Setup: `v` is a perturbation (`hp`), the weight `wt` of the piece is Lipschitz with constant
  -- `K`, and `|PieceWeights.sgn T ι * wt y| ≤ epsSup`.
  have hp := hSP P v hv
  obtain ⟨K, hK⟩ := hm.eps_increment β
  have hwt0 : ∀ y, 0 ≤ (m.epsP β).wt y := hm.eps_wt_nonneg β
  have hwtB : ∀ y, (m.epsP β).wt y ≤ epsSup := fun y =>
    le_trans (Finset.single_le_sum (f := fun b => (m.epsP b).wt y) (fun b _ => hm.eps_wt_nonneg b y)
      (Finset.mem_univ β)) (hm.eps_sum_le y)
  set T := (m.epsP β).modes
  set wt := (m.epsP β).wt
  have hc : ∀ ι y, |PieceWeights.sgn T ι * wt y| ≤ epsSup := fun ι y => by
    rw [abs_mul, abs_of_nonneg (hwt0 y)]
    exact le_trans (mul_le_of_le_one_left (hwt0 y) (abs_sgn_le T ι)) (hwtB y)
  -- The squared gradient modes of `v` and of `negSumSecondPartials v` are integrable on the slab,
  -- with summable integrals (`hA`, `hB`, `sA`, `sB`).
  obtain ⟨hFm, hFp, hF2⟩ := negSumSecondPartials_gradient_finite hv
  have hA := Internal.FieldModes.integrable_cnormSq_modeGrad hPars hp.measurable_gradient
    hp.periodic_gradient hp.gradient_finite
  have hB := Internal.FieldModes.integrable_cnormSq_modeGrad hPars hFm hFp hF2
  have sA := Internal.FieldModes.summable_integral_cnormSq_modeGrad hPars hp.measurable_gradient
    hp.periodic_gradient hp.gradient_finite
  have sB := Internal.FieldModes.summable_integral_cnormSq_modeGrad hPars hFm hFp hF2
  -- So each pairing term `pieceTerm T wt v (negSumSecondPartials v) ι` is integrable (`hfi`), and
  -- the integrals are summable in `ι` (`sF`).
  have hfm : ∀ ι, AEStronglyMeasurable (fun z : ℝ × Space =>
      pieceTerm T wt v (negSumSecondPartials v) ι z.1 z.2) slabMeasure := by
    intro ι
    have hΦ : Continuous (fun q : Space × (Fin 3 × Fin 3 → ℂ) × (Fin 3 × Fin 3 → ℂ) =>
        (Complex.I * ((PieceWeights.sgn T ι * wt q.1 : ℝ) : ℂ) * cdot (curlOfGrad q.2.1) (curlOfGrad q.2.2)).re) := by
      have hwc : Continuous wt := hK.continuous
      unfold cdot curlOfGrad
      fun_prop
    have hq : AEMeasurable (fun z : ℝ × Space =>
        (z.2, modeGrad ι (gradField v) z.1 z.2, modeGrad ι (gradField (negSumSecondPartials v)) z.1 z.2)) slabMeasure :=
      measurable_snd.aemeasurable.prodMk ((Internal.FieldModes.aemeasurable_modeGrad hp.measurable_gradient ι).prodMk
        (Internal.FieldModes.aemeasurable_modeGrad hFm ι))
    exact (hΦ.measurable.comp_aemeasurable hq).aestronglyMeasurable
  have hbound : ∀ (ι : ℤ × ℤ) (z : ℝ × Space), |pieceTerm T wt v (negSumSecondPartials v) ι z.1 z.2| ≤ epsSup *
      (cnormSq (modeGrad ι (gradField v) z.1 z.2) + cnormSq (modeGrad ι (gradField (negSumSecondPartials v)) z.1 z.2)) :=
    fun ι z => (Internal.FieldModes.abs_curlTerm_le _ _ _).trans (mul_le_mul_of_nonneg_right (hc ι z.2)
      (add_nonneg (cnorm_nonneg _) (cnorm_nonneg _)))
  have hfi : ∀ ι, Integrable (fun z : ℝ × Space => pieceTerm T wt v (negSumSecondPartials v) ι z.1 z.2) slabMeasure :=
    fun ι => Integrable.mono' (((hA ι).add (hB ι)).const_mul epsSup) (hfm ι)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hbound ι z)
  have sF : Summable (fun ι => ∫ z, pieceTerm T wt v (negSumSecondPartials v) ι z.1 z.2 ∂slabMeasure) := by
    refine Summable.of_norm_bounded ((sA.add sB).mul_left epsSup) fun ι => ?_
    refine (norm_integral_le_of_norm_le (((hA ι).add (hB ι)).const_mul epsSup)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hbound ι z)).trans (le_of_eq ?_)
    rw [integral_const_mul]
    congr 1
    exact integral_add (hA ι) (hB ι)
  -- Here `g ι z` is the norm of the gradient of `PieceWeights.sgn T ι * wt y` times the amplitudes
  -- `vortGradAmp` and `vortAmp` of mode `ι`.
  set g : ℤ × ℤ → ℝ × Space → ℝ := fun ι z =>
    ‖fderiv ℝ (fun y => PieceWeights.sgn T ι * wt y) z.2‖ * vortGradAmp (secondDerivField v) ι z.1 z.2
      * vortAmp (gradField v) ι z.1 z.2 with hgdef
  have hg0 : ∀ ι z, 0 ≤ g ι z := fun ι z => by
    simp only [hgdef]
    unfold vortGradAmp vortAmp
    positivity
  have hgm : ∀ ι, AEStronglyMeasurable (g ι) slabMeasure := by
    intro ι
    rw [slabMeasure_eq]
    exact ((((measurable_fderiv ℝ (fun y => PieceWeights.sgn T ι * wt y)).norm.comp measurable_snd).aemeasurable.mul
      (Coercive.aem_vortGradAmp hp.measurable_secondDeriv ι)).mul (Coercive.aem_vortAmp hp.measurable_gradient ι)).aestronglyMeasurable.restrict
  have hAm : AEMeasurable (fun z : ℝ × Space =>
      ∑' κ : ℤ × ℤ, ENNReal.ofReal (vortAmp (gradField v) κ z.1 z.2 ^ 2)) slabMeasure :=
    Coercive.Internal.PieceAbsorb.aem_slab (AEMeasurable.tsum fun κ =>
      ((Coercive.aem_vortAmp hp.measurable_gradient κ).pow_const 2).ennreal_ofReal)
  have hBm : AEMeasurable (fun z : ℝ × Space =>
      ∑' κ : ℤ × ℤ, ENNReal.ofReal (vortGradAmp (secondDerivField v) κ z.1 z.2 ^ 2)) slabMeasure :=
    Coercive.Internal.PieceAbsorb.aem_slab (AEMeasurable.tsum fun κ =>
      ((Coercive.aem_vortGradAmp hp.measurable_secondDeriv κ).pow_const 2).ennreal_ofReal)
  have hAfin : ∫⁻ z, ∑' κ : ℤ × ℤ, ENNReal.ofReal (vortAmp (gradField v) κ z.1 z.2 ^ 2) ∂slabMeasure < ⊤ := by
    refine lt_of_le_of_lt (lintegral_prod_le _) (lt_of_le_of_lt
      (lintegral_mono fun σ => lintegral_mono fun y => ?_)
      (Internal.SmoothPieceEps.amplitudeSeries_finite hPars hSP P v hv))
    exact le_trans (le_trans le_self_add le_self_add) le_self_add
  have hBfin : ∫⁻ z, ∑' κ : ℤ × ℤ, ENNReal.ofReal (vortGradAmp (secondDerivField v) κ z.1 z.2 ^ 2) ∂slabMeasure < ⊤ := by
    refine lt_of_le_of_lt (lintegral_prod_le _) (lt_of_le_of_lt
      (lintegral_mono fun σ => lintegral_mono fun y => ?_)
      (Internal.SmoothPieceEps.amplitudeSeries_finite hPars hSP P v hv))
    exact le_trans (le_trans le_add_self le_self_add) le_self_add
  -- At almost every `z` the `g ι z` are summable in `ι`, with sum at most `gradPart T wt v z.1 z.2`
  -- (`hCst`, by `piece_sum_mul_le`).
  have hCst : ∀ᵐ z ∂slabMeasure, Summable (fun ι => g ι z) ∧
      ∑' ι, g ι z ≤ gradPart T wt v z.1 z.2 := by
    filter_upwards [ae_lt_top' hAm hAfin.ne, ae_lt_top' hBm hBfin.ne] with z hzA hzB
    have sA2 : Summable (fun κ => vortAmp (gradField v) κ z.1 z.2 ^ 2) := by
      have := ENNReal.summable_toReal hzA.ne
      simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using this
    have sB2 : Summable (fun κ => vortGradAmp (secondDerivField v) κ z.1 z.2 ^ 2) := by
      have := ENNReal.summable_toReal hzB.ne
      simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using this
    obtain ⟨hs, hle⟩ := Breakdown.Coercive.Internal.SmoothPieceEpsCore.piece_sum_mul_le T (norm_nonneg (fderiv ℝ wt z.2))
      (fun κ => vortGradAmp (secondDerivField v) κ z.1 z.2) (fun κ => vortAmp (gradField v) κ z.1 z.2)
      (fun κ => Real.sqrt_nonneg _) (fun κ => Real.sqrt_nonneg _) sB2 sA2
    have hgle : ∀ ι, g ι z ≤ ModeWeights.ind (PieceWeights.inPiece T ι) * ‖fderiv ℝ wt z.2‖
        * vortGradAmp (secondDerivField v) ι z.1 z.2 * vortAmp (gradField v) ι z.1 z.2 := by
      intro ι
      have h1 := Breakdown.Coercive.Internal.SmoothPieceEpsCore.norm_fderiv_const_mul_le (PieceWeights.sgn T ι) wt z.2
      rw [abs_sgn_eq_ind] at h1
      simp only [hgdef]
      have hv1 : 0 ≤ vortGradAmp (secondDerivField v) ι z.1 z.2 := Real.sqrt_nonneg _
      have hv2 : 0 ≤ vortAmp (gradField v) ι z.1 z.2 := Real.sqrt_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hv1) hv2
    have sg : Summable (fun ι => g ι z) := hs.of_nonneg_of_le (fun ι => hg0 ι z) hgle
    exact ⟨sg, (sg.tsum_le_tsum hgle hs).trans hle⟩
  -- Since `gradPart` is integrable (`hGP`), each `g ι` is integrable and the sum over `ι` exchanges
  -- with the integral (`exchange_of_bound`).
  have hGP := weakGradPartIntegrable hPars hDer hSP hm hv β
  have hgi : ∀ ι, Integrable (g ι) slabMeasure := fun ι =>
    hGP.mono' (hgm ι) (by
      filter_upwards [hCst] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 ι z)]
      exact (hz.1.le_tsum ι fun j _ => hg0 j z).trans hz.2)
  have hfinG : ∑' ι, ∫⁻ z, ENNReal.ofReal |g ι z| ∂slabMeasure ≠ ⊤ := by
    rw [← lintegral_tsum fun ι => (hgm ι).aemeasurable.abs.ennreal_ofReal]
    refine ne_top_of_le_ne_top hGP.lintegral_lt_top.ne (lintegral_mono_ae ?_)
    filter_upwards [hCst] with z hz
    simp_rw [abs_of_nonneg (hg0 _ z)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun ι => hg0 ι z) hz.1]
    exact ENNReal.ofReal_le_ofReal hz.2
  obtain ⟨-, hGi, hGeq⟩ := exchange_of_bound hgm hfinG
  have sG : Summable (fun ι => ∫ z, g ι z ∂slabMeasure) := by
    have e : ∀ ι, ∫ z, g ι z ∂slabMeasure = (∫⁻ z, ENNReal.ofReal |g ι z| ∂slabMeasure).toReal := by
      intro ι
      simp_rw [abs_of_nonneg (hg0 ι _)]
      exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hg0 ι)) (hgm ι)
    simp_rw [e]
    exact ENNReal.summable_toReal hfinG
  -- Mode by mode, minus the integral of `g ι` is at most the integral of the pairing term (`hper`),
  -- by `mode_lower` at each time `σ`.
  have hper : ∀ ι, -(∫ z, g ι z ∂slabMeasure)
      ≤ ∫ z, pieceTerm T wt v (negSumSecondPartials v) ι z.1 z.2 ∂slabMeasure := by
    intro ι
    have hincr : LipschitzWith (‖PieceWeights.sgn T ι‖₊ * K) (fun y => PieceWeights.sgn T ι * wt y) :=
      (lipschitzWith_smul (PieceWeights.sgn T ι)).comp hK
    have hgB : ∀ y, ‖fderiv ℝ (fun y => PieceWeights.sgn T ι * wt y) y‖ ≤ (K : ℝ) := fun y =>
      (Breakdown.Coercive.Internal.SmoothPieceEpsCore.norm_fderiv_const_mul_le _ _ y).trans (le_trans (mul_le_mul (abs_sgn_le T ι)
        (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg _) zero_le_one) (le_of_eq (one_mul _)))
    rw [integral_prod _ (hgi ι), integral_prod _ (hfi ι), ← integral_neg]
    refine integral_mono (hgi ι).integral_prod_left.neg (hfi ι).integral_prod_left fun σ => ?_
    exact Internal.SmoothEpsSumSecondPartials.mode_lower hSsp hv hincr (hc ι) hgB ι σ
  -- Conclusion: `epsPairing` is the sum over `ι` of these integrals, hence at least minus the
  -- integral of the sum of the `g ι z`, which `gradPart` bounds.
  have e2 : ∀ ι, ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, pieceTerm T wt v (negSumSecondPartials v) ι σ y
      = ∫ z, pieceTerm T wt v (negSumSecondPartials v) ι z.1 z.2 ∂slabMeasure := fun ι => (integral_prod _ (hfi ι)).symm
  rw [epsPairing_eq_tsum, tsum_congr e2]
  have h1 : ∑' ι, -(∫ z, g ι z ∂slabMeasure)
      ≤ ∑' ι, ∫ z, pieceTerm T wt v (negSumSecondPartials v) ι z.1 z.2 ∂slabMeasure := sG.neg.tsum_le_tsum hper sF
  rw [tsum_neg, hGeq] at h1
  have h2 : ∫ z, ∑' ι, g ι z ∂slabMeasure ≤ ∫ z, gradPart T wt v z.1 z.2 ∂slabMeasure :=
    integral_mono_ae hGi hGP (hCst.mono fun z hz => hz.2)
  linarith

/-- The sum of `SmoothPieceEpsCore.gradPart` and the pairing terms of `v` with `-Δv` is integrable
over a period, with nonnegative integral. The pairing terms are summable over the modes at almost
every point, and the hypotheses are those of `weakSumSecondPartialsPairingLower`. The proof takes
summability, integrability and the exchange of sum and integral from `weakPairingExchange` with
`F = -Δv`, the integrability of `gradPart` from `weakGradPartIntegrable`, and the sign from
`weakSumSecondPartialsPairingLower`. -/
theorem weakSumSecondPartialsLower (hPars : ModeSquareSumHolds) (hDer : ModeDerivativeHolds)
    (hSP : SmoothPerturbationIsPerturbationHolds) (hSsp : WeightedSumSecondPartialsPairingHolds)
    (hm : IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio) (hv : IsSmoothPerturbation P v) (β : Fin nE) :
    (∀ᵐ z ∂slabMeasure, Summable (fun ι : ℤ × ℤ =>
        pieceTerm (m.epsP β).modes (m.epsP β).wt v (negSumSecondPartials v) ι z.1 z.2)) ∧
      Integrable (fun z : ℝ × Space => gradPart (m.epsP β).modes (m.epsP β).wt v z.1 z.2
        + ∑' ι : ℤ × ℤ, pieceTerm (m.epsP β).modes (m.epsP β).wt v (negSumSecondPartials v) ι z.1 z.2) slabMeasure ∧
      0 ≤ ∫ z, (gradPart (m.epsP β).modes (m.epsP β).wt v z.1 z.2
        + ∑' ι : ℤ × ℤ, pieceTerm (m.epsP β).modes (m.epsP β).wt v (negSumSecondPartials v) ι z.1 z.2) ∂slabMeasure := by
  obtain ⟨hFm, hFp, hF2⟩ := negSumSecondPartials_gradient_finite hv
  obtain ⟨h1, h2, h3⟩ := weakPairingExchange hPars hSP hm hv β hFm hFp hF2
  have hg := weakGradPartIntegrable hPars hDer hSP hm hv β
  have hl := weakSumSecondPartialsPairingLower hPars hDer hSP hSsp hm hv β
  refine ⟨h1, hg.add h2, ?_⟩
  rw [integral_add hg h2, ← h3]
  exact hl


end Parts

end Internal.ExtendedPieceEpsSumSecondPartials

end CoerciveWeak

end Breakdown
