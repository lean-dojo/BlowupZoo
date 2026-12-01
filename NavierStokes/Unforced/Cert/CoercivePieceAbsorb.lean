/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoercivePieceAbsorbEps
public import NavierStokes.Unforced.Cert.CoercivePieceAbsorbMu
public import NavierStokes.Unforced.Cert.CoercivePieceAbsorbMeasure
public import PDE.Analysis.Topology.Series

/-!
# The absorption step for piece weights: from the split lower bound to the density inequality

For piece weights the gap `X` is first bounded from below in a split form: a positive term for each
mode, rest terms that couple modes, a block term for each piece, and the stretch form.
`Breakdown.Coercive.pieceAbsorbStepHolds_of` turns this into the inequality
`∫ densityPos + X⁻ ≤ X⁺ + ∫ densityNeg` of the coercive theorem, for admissible piece weights and
under three node propositions. `Breakdown.Coercive.pieceMultiplierDensityHolds_proof` of
`NavierStokes.Unforced.Cert.CoerciveMain` feeds it into the assembly.

## Motivation

The estimates for smooth perturbations and the passage to the limit bound the gap `X` from
below in a split form: a positive term for each mode, rest terms that couple different modes,
a block term for each piece, and the stretch form. The coercive theorem is stated with one
quadratic form for each mode. This module shows that the split bound implies the stated one,
the proposition `PieceAbsorbStepHolds`. It serves the coercive estimate of a certificate
(question `unforced`); the coercive and cell chains reach it.

## The idea

Call `(σ, y)` a good point if the squares of the five amplitudes of the modes of `v`, `G` and
`H` are summable over the modes. Almost every point of `[0, 1] × ℝ³` is good. At a good point
`Σ_ι (modeTerm_ι - piecePos_ι) ≤ Σ_ι pieceRest_ι + pieceBlock`. To see it, write the quadratic
form of a mode as the base density plus the densities of the `eps` pieces and of the `mu`
pieces (`modeDensity_split`). The base density occurs on both sides. For each piece the
inequality is a sum of Young inequalities, proved in the modules for `eps` and for `mu`
pieces. The coefficients of the quadratic form are what remains after these inequalities.

The pointwise inequality is then written with positive and negative parts, so that no
difference of infinite quantities occurs, and integrated: if `Dp + N ≤ Ap + Dn` almost
everywhere, `∫ N < ∞` and `∫ (Ap + Jp) + X⁻ ≤ X⁺ + ∫ (N + Jn)`, then
`∫ (Dp + Jp) + X⁻ ≤ X⁺ + ∫ (Dn + Jn)` (`transfer`). Here `Jp` and `Jn` are the two parts of the
stretch form, which passes through unchanged.

## Main results

* **all** `Breakdown.Coercive.pieceAbsorbStepHolds_of`: from `ModeSquareSumHolds`,
  `PerturbationSecondDerivBoundHolds` and `PerturbationLocalSquareIntegrabilityHolds`, the
  proposition `PieceAbsorbStepHolds`. Let the piece weights be admissible, the profile `W`
  twice continuously differentiable, of period one, divergence free and decaying, and the
  weight bounded. For every perturbation and every real `X`: if
  `IsSplitLowerBound X piecePos pieceRest pieceBlock (stretchForm W v G)` holds, then
  `∫ densityPos + X⁻ ≤ X⁺ + ∫ densityNeg`.
* **all** `Breakdown.Coercive.Internal.PieceAbsorb.real_step`,
  `Breakdown.Coercive.Internal.PieceAbsorb.pointwise_step`: for admissible piece weights and a
  good point, the pointwise inequality above with the summability of both sides, in real
  numbers and with positive and negative parts.
* **general lemma** `Breakdown.Coercive.Internal.PieceAbsorb.transfer`: the integration lemma above,
  for measurable functions with values in `[0, ∞]`.
* **general lemma** `Breakdown.Coercive.Internal.PieceAbsorb.modeDensity_split`: the quadratic form
  `modeDensity` of piece weights is `baseDensity` plus the sums of `pieceEpsDensity` and of
  `pieceMuDensity` over the pieces.
* **general lemma** `Breakdown.Coercive.Internal.PieceAbsorb.lintegral_add_iter`,
  `Breakdown.iter_add_le` (in `NavierStokes.Unforced.Space.Measure`): the iterated integral over one
  period and `ℝ³` of a sum is the sum of the integrals when one summand is measurable, and is at
  least that sum in general.

There are 5 further lemmas on sums of positive parts.

## Relations

The module uses `Breakdown.Coercive.Internal.PieceAbsorb.eps_piece_le` of
`NavierStokes.Unforced.Cert.CoercivePieceAbsorbEps`,
`Breakdown.Coercive.Internal.PieceAbsorb.mu_piece_le` of
`NavierStokes.Unforced.Cert.CoercivePieceAbsorbMu`, and
`Breakdown.Coercive.Internal.PieceAbsorb.ae_goodPoint` with the measurability lemmas of
`NavierStokes.Unforced.Cert.CoercivePieceAbsorbMeasure`.
`NavierStokes.Unforced.Cert.CoerciveMain` feeds `Breakdown.Coercive.pieceAbsorbStepHolds_of`
into the assembly. The integration lemma is used again in
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceDensity` and
`NavierStokes.Unforced.Cert.ExtendedCoerciveAbsorbStep`.

The module uses the shared lemmas `PDE.Analysis.tsum_ofReal_le_of_tsum_sub_le` of
`PDE.Analysis.Topology.Series`.

## What stays open

The step is for given piece weights. That the weights are admissible is a hypothesis, which a
certificate supplies. The three propositions that the theorem assumes are proved in other
modules.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.PieceAbsorb

theorem lintegral_add_iter {f g : ℝ → Space → ℝ≥0∞}
    (hg : AEMeasurable (fun z : ℝ × Space => g z.1 z.2) slabMeasure) :
    ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, (f σ y + g σ y)
      = (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, f σ y) + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, g σ y := by
  obtain ⟨g', hg'm, hgg'⟩ := hg
  have hae : ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ᵐ y ∂(volume : Measure Space),
      g σ y = g' (σ, y) := Measure.ae_ae_of_ae_prod hgg'
  have h1 : ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∫⁻ y, (f σ y + g σ y) = (∫⁻ y, f σ y) + ∫⁻ y, g' (σ, y) := by
    filter_upwards [hae] with σ hσ
    have hc : (fun y => f σ y + g σ y) =ᵐ[volume] fun y => f σ y + g' (σ, y) :=
      hσ.mono fun y hy => by simp only [hy]
    rw [lintegral_congr_ae hc]
    exact lintegral_add_right (fun y => f σ y) (hg'm.comp measurable_prodMk_left)
  have h2 : ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∫⁻ y, g σ y = ∫⁻ y, g' (σ, y) := by
    filter_upwards [hae] with σ hσ
    exact lintegral_congr_ae hσ
  rw [lintegral_congr_ae h1, lintegral_congr_ae h2]
  exact lintegral_add_right _ hg'm.lintegral_prod_right'

/-- If `Dp + N ≤ Ap + Dn` almost everywhere, `∫ N < ∞` and `∫ (Ap + Jp) + X⁻ ≤ X⁺ + ∫ (N + Jn)`,
then `∫ (Dp + Jp) + X⁻ ≤ X⁺ + ∫ (Dn + Jn)`. The functions have values in `[0, ∞]`, the integrals are
over one period and `ℝ³`, and `X⁺` and `X⁻` are the positive and negative parts of the real `X`. The
functions `Ap + Jp` and `Jn` are measurable up to a null set. -/
theorem transfer {X : ℝ} {Dp Dn Ap N Jp Jn : ℝ → Space → ℝ≥0∞}
    (hA : AEMeasurable (fun z : ℝ × Space => Ap z.1 z.2 + Jp z.1 z.2) slabMeasure)
    (hJ : AEMeasurable (fun z : ℝ × Space => Jn z.1 z.2) slabMeasure)
    (hpt : ∀ᵐ z ∂slabMeasure, Dp z.1 z.2 + N z.1 z.2 ≤ Ap z.1 z.2 + Dn z.1 z.2)
    (hN : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, N σ y) < ⊤)
    (hX : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, (Ap σ y + Jp σ y)) + ENNReal.ofReal (-X)
      ≤ ENNReal.ofReal X + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, (N σ y + Jn σ y)) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, (Dp σ y + Jp σ y)) + ENNReal.ofReal (-X)
      ≤ ENNReal.ofReal X + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, (Dn σ y + Jn σ y) := by
  set iP := ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, (Dp σ y + Jp σ y) with hiP
  set iD := ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, (Dn σ y + Jn σ y) with hiD
  set iA := ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, (Ap σ y + Jp σ y) with hiA
  set iN := ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, (N σ y + Jn σ y) with hiN
  by_cases hJt : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, Jn σ y) = ⊤
  · have hD : iD = ⊤ := by
      refine top_le_iff.1 (hJt ▸ ?_)
      exact lintegral_mono fun σ => lintegral_mono fun y => le_add_self
    rw [hD, add_top]
    exact le_top
  have hNJ : iN ≠ ⊤ := by
    rw [hiN, lintegral_add_iter hJ]
    exact ENNReal.add_ne_top.2 ⟨hN.ne, hJt⟩
  have hae := Measure.ae_ae_of_ae_prod hpt
  have step : iP + iN ≤ iD + iA := by
    refine (iter_add_le _ _).trans ?_
    rw [hiD, hiA, ← lintegral_add_iter (f := fun σ y => Dn σ y + Jn σ y) hA]
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with σ hσ
    refine lintegral_mono_ae ?_
    filter_upwards [hσ] with y hy
    calc Dp σ y + Jp σ y + (N σ y + Jn σ y) = (Dp σ y + N σ y) + (Jp σ y + Jn σ y) := by ring
      _ ≤ (Ap σ y + Dn σ y) + (Jp σ y + Jn σ y) := add_le_add hy le_rfl
      _ = Dn σ y + Jn σ y + (Ap σ y + Jp σ y) := by ring
  have key : (iP + ENNReal.ofReal (-X)) + iN ≤ (ENNReal.ofReal X + iD) + iN := by
    calc (iP + ENNReal.ofReal (-X)) + iN = (iP + iN) + ENNReal.ofReal (-X) := by ring
      _ ≤ (iD + iA) + ENNReal.ofReal (-X) := add_le_add step le_rfl
      _ = iD + (iA + ENNReal.ofReal (-X)) := by ring
      _ ≤ iD + (ENNReal.ofReal X + iN) := add_le_add le_rfl hX
      _ = (ENNReal.ofReal X + iD) + iN := by ring
  exact (ENNReal.add_le_add_iff_right hNJ).1 key


section Main

variable {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ)
  (W v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
  (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))

/-- The quadratic form `modeDensity` of piece weights is `baseDensity` plus the sums of
`pieceEpsDensity` and of `pieceMuDensity` over the pieces. -/
theorem modeDensity_split (ι : ℤ × ℤ) (y : Space) (x2 xc x1 xo x0 : ℝ) :
    m.modeDensity P h w ι y x2 xc x1 xo x0 =
      baseDensity m.convD m.convZ (m.classOf ι) m.c w y x2 xc x1 xo x0
        + ∑ β : Fin nE, pieceEpsDensity m P h β ι y xc xo x1 x0
        + ∑ β : Fin nM, pieceMuDensity m P h β ι y x1 x0 := by
  unfold PieceWeights.modeDensity baseDensity pieceEpsDensity pieceMuDensity PieceWeights.shareHat
    PieceWeights.coefA PieceWeights.coefAA PieceWeights.coefB
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
  ring

theorem real_step {w₀ epsSup epsGradSup ratio : ℝ} (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (σ : ℝ) (y : Space) (hg : IsGoodPoint v G H σ y) :
    Summable (fun ι => m.modeTerm P h w v G H ι σ y - piecePos m P v G ι σ y) ∧
      Summable (fun ι => pieceRest m h w W v G H ι σ y) ∧
      ∑' ι, (m.modeTerm P h w v G H ι σ y - piecePos m P v G ι σ y)
        ≤ ∑' ι, pieceRest m h w W v G H ι σ y + pieceBlock m W v G H σ y := by
  set bs := fun ι => modeVals v G H ι σ y (baseDensity m.convD m.convZ (m.classOf ι) m.c w y) with hbs
  set eD := fun (β : Fin nE) ι => pieceEpsDensity m P h β ι y (vortGradAmp H ι σ y) (vortAmp G ι σ y)
    (gradAmp G ι σ y) (velAmp v ι σ y) - pieceEpsPos m P G β ι σ y with heD
  set mD := fun (β : Fin nM) ι => pieceMuDensity m P h β ι y (gradAmp G ι σ y) (velAmp v ι σ y)
    - pieceMuPos m P v β ι σ y with hmD
  set eR := fun (β : Fin nE) ι => pieceEpsRestMode m h W v G H β ι σ y with heR
  set mR := fun (β : Fin nM) ι => pieceMuRestMode m h W v G β ι σ y with hmR
  have hsplit : ∀ ι, m.modeTerm P h w v G H ι σ y - piecePos m P v G ι σ y
      = bs ι + ∑ β, eD β ι + ∑ β, mD β ι := by
    intro ι
    simp only [hbs, heD, hmD, PieceWeights.modeTerm, piecePos, modeDensity_split, modeVals, secondDerivAmp, vortGradAmp,
      gradAmp, vortAmp, velAmp, Finset.sum_sub_distrib]
    ring
  have hrest : ∀ ι, pieceRest m h w W v G H ι σ y = bs ι + ∑ β, eR β ι + ∑ β, mR β ι := fun ι => rfl
  have hB : pieceBlock m W v G H σ y = ∑ β, pieceEpsBlock m W v G H β σ y + ∑ β, pieceMuBlock m W v G β σ y := rfl
  have hb := base_summable m w v G H σ y hm.finite_classes hg
  have he := fun β => eps_piece_le m P h w W v G H hm β σ y hg
  have hmu := fun β => mu_piece_le m P h w W v G H hm β σ y hg
  have sE : Summable fun ι => ∑ β, eD β ι := summable_sum fun β _ => (he β).1
  have sM : Summable fun ι => ∑ β, mD β ι := summable_sum fun β _ => (hmu β).1
  have sER : Summable fun ι => ∑ β, eR β ι := summable_sum fun β _ => (he β).2.1
  have sMR : Summable fun ι => ∑ β, mR β ι := summable_sum fun β _ => (hmu β).2.1
  simp only [hsplit, hrest, hB]
  refine ⟨(hb.add sE).add sM, (hb.add sER).add sMR, ?_⟩
  rw [(hb.add sE).tsum_add sM, hb.tsum_add sE, (hb.add sER).tsum_add sMR, hb.tsum_add sER,
    Summable.tsum_finsetSum fun β _ => (he β).1, Summable.tsum_finsetSum fun β _ => (hmu β).1, Summable.tsum_finsetSum fun β _ => (he β).2.1,
    Summable.tsum_finsetSum fun β _ => (hmu β).2.1]
  have i1 : ∑ β, ∑' ι, eD β ι ≤ ∑ β, (∑' ι, eR β ι + pieceEpsBlock m W v G H β σ y) :=
    Finset.sum_le_sum fun β _ => (he β).2.2
  have i2 : ∑ β, ∑' ι, mD β ι ≤ ∑ β, (∑' ι, mR β ι + pieceMuBlock m W v G β σ y) :=
    Finset.sum_le_sum fun β _ => (hmu β).2.2
  rw [Finset.sum_add_distrib] at i1 i2
  linarith

theorem pointwise_step {w₀ epsSup epsGradSup ratio : ℝ} (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (σ : ℝ) (y : Space) (hg : IsGoodPoint v G H σ y) :
    (∑' ι, ENNReal.ofReal (m.modeTerm P h w v G H ι σ y))
        + ((∑' ι, ENNReal.ofReal (-pieceRest m h w W v G H ι σ y)) + ENNReal.ofReal (-pieceBlock m W v G H σ y))
      ≤ ((∑' ι, ENNReal.ofReal (piecePos m P v G ι σ y)) + (∑' ι, ENNReal.ofReal (pieceRest m h w W v G H ι σ y))
          + ENNReal.ofReal (pieceBlock m W v G H σ y))
        + ∑' ι, ENNReal.ofReal (-m.modeTerm P h w v G H ι σ y) := by
  obtain ⟨he, hr, hle⟩ := real_step m P h w W v G H hm σ y hg
  refine tsum_ofReal_le_of_tsum_sub_le (fun ι => ?_) he hr hle
  unfold piecePos pieceEpsPos pieceMuPos
  refine add_nonneg (Finset.sum_nonneg fun β _ => ?_) (Finset.sum_nonneg fun β _ => ?_)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (ind_nonneg _) (hm.eps_wt_nonneg β y)) (abs_nonneg _)) (sq_nonneg _)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ind_nonneg _) (sub_nonneg.2 hm.cμ_lt_one.le))
      (hm.mu_wt_nonneg β y)) (abs_nonneg _)) (sq_nonneg _)

end Main

end Internal.PieceAbsorb

open Internal.PieceAbsorb in
theorem pieceAbsorbStepHolds_of (hPar : ModeSquareSumHolds) (hSecondDeriv : PerturbationSecondDerivBoundHolds)
    (hL2 : PerturbationLocalSquareIntegrabilityHolds) : PieceAbsorbStepHolds := by
  intro C nE nM m P h w Γ W w₀ epsSup epsGradSup ratio hm hW _hWp _hWdiv _hWdecay _hwb v G H g hv X hX
  obtain ⟨hN, hle⟩ := hX
  have hpt : ∀ᵐ z ∂slabMeasure,
      (∑' ι, ENNReal.ofReal (m.modeTerm P h w v G H ι z.1 z.2))
        + ((∑' ι, ENNReal.ofReal (-pieceRest m h w W v G H ι z.1 z.2))
          + ENNReal.ofReal (-pieceBlock m W v G H z.1 z.2))
      ≤ ((∑' ι, ENNReal.ofReal (piecePos m P v G ι z.1 z.2))
          + (∑' ι, ENNReal.ofReal (pieceRest m h w W v G H ι z.1 z.2))
          + ENNReal.ofReal (pieceBlock m W v G H z.1 z.2))
        + ∑' ι, ENNReal.ofReal (-m.modeTerm P h w v G H ι z.1 z.2) := by
    filter_upwards [ae_goodPoint P v G H hPar hSecondDeriv hL2 hv] with z hz
    exact pointwise_step m P h w W v G H hm z.1 z.2 hz
  exact transfer (aemeasurable_hypothesisSide m P h w W v G H hm hW hv)
    (aemeasurable_stretchNeg P W v G H hW hv) hpt hN hle


end Coercive

end Breakdown
