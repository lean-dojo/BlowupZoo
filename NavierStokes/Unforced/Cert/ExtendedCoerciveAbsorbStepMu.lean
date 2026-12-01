/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoercivePieceAbsorb
public import NavierStokes.Unforced.Cert.ExtendedCoerciveStatement
import PDE.Analysis.Topology.Series

/-!
# The absorption step for one velocity-weighted piece

For a velocity-weighted piece `β`, the absorption step compares two sums over the modes at a point
`(σ, y)` with summable squared amplitudes.
`Breakdown.CoerciveWeak.Internal.AbsorbStep.mu_piece_le_weak` proves it for weights with
`IsAdmissibleWeak`: the series of `pieceMuDensity - pieceMuPos` and of `pieceMuRestMode` converge,
and the first sum is at most the second plus `pieceMuBlock`.
`Breakdown.CoerciveWeak.Internal.AbsorbStep.real_step_weak` of
`NavierStokes.Unforced.Cert.ExtendedCoerciveAbsorbStep` adds this inequality to those of the
curl-weighted pieces.

## Motivation

The absorption step treats each piece of the weights by itself. This module does it for a
piece of the weight `muW`, which acts on the velocity modes; the pieces of the weight on the
curls are treated in the importing module. It serves the coercive estimate of an extended
certificate (question `unforced`), in the chains coercive and cell.

## The idea

Fix a piece with its set of modes, at a point where the series of the squared amplitudes
converge. The rest term of a mode has two parts. The edge part multiplies the velocity
amplitude of the mode by gradient amplitudes of modes outside the piece, shifted by the
harmonics of the model; Young's inequality with the free function `t4` of the piece bounds
it. The pressure part is a square of a sum over the harmonics of gradient amplitudes of the
model times velocity amplitudes; it is bounded by squared velocity amplitudes, with
coefficients made of the bounds of the harmonics and the parameter `eta`. The block term, a
product of sums over the piece with the speed of the model in the frame of the piece, is
bounded with the function `share`. With a minus sign, the sum of these bounds is the density
of the piece minus its positive term.

## Main results

* **all** `Breakdown.CoerciveWeak.Internal.AbsorbStep.mu_piece_le_weak`: for weights with
  `IsAdmissibleWeak`, a piece `β` of the weight on velocities and a good point `(σ, y)`, the
  series over the modes of `pieceMuDensity - pieceMuPos` and of `pieceMuRestMode` converge,
  and the first sum is at most the second plus `pieceMuBlock`.

The other 10 declarations of the module are private.

## Relations

The module uses the edge lemma of `NavierStokes.Unforced.Cert.CoercivePieceAbsorbEdge`,
through `NavierStokes.Unforced.Cert.CoercivePieceAbsorb`, and the definitions of
`NavierStokes.Unforced.Cert.ExtendedCoerciveStatement`; the bound of the pressure part is a
private lemma of this module. The pieces
`Breakdown.Coercive.pieceMuPos`, `Breakdown.Coercive.pieceMuRestMode` and
`Breakdown.Coercive.pieceMuBlock` are defined in
`NavierStokes.Unforced.Cert.ExtendedCoerciveDefs`. The result is used by
`Breakdown.CoerciveWeak.Internal.AbsorbStep.real_step_weak` of
`NavierStokes.Unforced.Cert.ExtendedCoerciveAbsorbStep`.

## What stays open

The inequality is for weights that satisfy `Breakdown.CoerciveWeak.IsAdmissibleWeak`. That
such weights exist for a given model is not shown here.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CoerciveWeak

namespace Internal.AbsorbStep

open Coercive Coercive.Internal.PieceAbsorb



section Pieces

variable {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ)
  (W v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
  (H HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))

open Classical in
/-- At a good point, the sum over the modes of `pieceMuDensity - pieceMuPos` is at most that of
`pieceMuRestMode` plus `pieceMuBlock`. It holds for weights with `IsAdmissibleWeak`, every piece `β`
of the weight on velocities and every `(σ, y)` with `IsGoodPoint v G H σ y`. Both series over the
modes converge. -/
theorem mu_piece_le_weak {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : IsAdmissibleWeak m P h w W HW w₀ epsSup epsGradSup ratio)
    (β : Fin nM) (σ : ℝ) (y : Space) (hg : IsGoodPoint v G H σ y) :
    Summable (fun ι => pieceMuDensity m P h β ι y (gradAmp G ι σ y) (velAmp v ι σ y)
        - pieceMuPos m P v β ι σ y) ∧
      Summable (fun ι => pieceMuRestMode m h W v G β ι σ y) ∧
      ∑' ι, (pieceMuDensity m P h β ι y (gradAmp G ι σ y) (velAmp v ι σ y) - pieceMuPos m P v β ι σ y)
        ≤ ∑' ι, pieceMuRestMode m h W v G β ι σ y + pieceMuBlock m W v G β σ y := by
  obtain ⟨-, -, hx1, -, hx0⟩ := hg
  have ha : 0 ≤ (m.muP β).wt y := hm.mu_wt_nonneg β y
  have ha' : 0 ≤ PieceWeights.wtGrad (m.muP β).wt y := norm_nonneg _
  obtain ⟨hsh, ht4⟩ := hm.mu_free_pos β y
  have heta := hm.mu_eta_pos β
  have hT : ∀ ι, ι ∈ (m.muP β).modes → -ι ∉ (m.muP β).modes := by
    obtain ⟨Ω, hΩ, hΩT⟩ := hm.mu_oneSided β
    intro ι h1 h2
    have e1 := hΩT ι h1
    have e2 := hΩT (-ι) h2
    rw [frameFreq_neg] at e2
    linarith
  have hX0 : ∀ α ∈ h.harmonics, 0 ≤ velAmp W α σ y := fun _ _ => Real.sqrt_nonneg _
  have hXB : ∀ α ∈ h.harmonics, velAmp W α σ y ≤ h.ampW α y := fun α hα => hm.ampW_ge α hα σ y
  have hY0 : ∀ α ∈ h.harmonics, 0 ≤ gradAmp (gradField W) α σ y := fun _ _ => Real.sqrt_nonneg _
  have hYB : ∀ α ∈ h.harmonics, gradAmp (gradField W) α σ y ≤ h.ampGradW α y :=
    fun α hα => hm.ampGradW_ge α hα σ y
  have hYs : ∀ α ∈ h.harmonics, gradAmp (gradField W) (-α) σ y = gradAmp (gradField W) α σ y :=
    fun α _ => Breakdown.Coercive.Internal.PieceAbsorb.gradAmp_neg _ α σ y
  have hA0 : 0 ≤ (m.muP β).t4 y * (m.muP β).wt y / 2 := div_nonneg (mul_nonneg ht4.le ha) two_pos.le
  have hB0 : 0 ≤ (m.muP β).wt y / (2 * (m.muP β).t4 y) := div_nonneg ha (by positivity)
  have hcE : (m.muP β).wt y ^ 2 ≤ 4 * ((m.muP β).t4 y * (m.muP β).wt y / 2) * ((m.muP β).wt y / (2 * (m.muP β).t4 y)) :=
    le_of_eq (by field_simp; ring)
  obtain ⟨sE, iE⟩ := edge_le h (m.muP β).modes (fun α => velAmp W α σ y) h.ampW y hX0 hXB
    (fun ι => velAmp v ι σ y) (fun ι => gradAmp G ι σ y) hx0 hx1 hA0 hB0 hcE
  obtain ⟨sL, sR, iP⟩ := Breakdown.Coercive.Internal.PieceAbsorb.pressure_le h (m.muP β).modes hT (fun α => gradAmp (gradField W) α σ y) h.ampGradW y
    hY0 hYB hYs hm.harmonics_neg (fun ι => velAmp v ι σ y) hx0
  have hD : ∀ ι, pieceMuDensity m P h β ι y (gradAmp G ι σ y) (velAmp v ι σ y) - pieceMuPos m P v β ι σ y
      = -(ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) * ((m.muP β).t4 y * (m.muP β).wt y / 2)
            * PieceWeights.inward h (m.muP β).modes h.ampW ι y * velAmp v ι σ y ^ 2
          + (m.muP β).wt y / (2 * (m.muP β).t4 y) * PieceWeights.outward h (m.muP β).modes h.ampW ι y
            * gradAmp G ι σ y ^ 2)
        + -((ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) * (∑ α ∈ h.harmonics, h.ampGradW α y)
              * (∑ α ∈ h.harmonics, h.ampGradW α y - PieceWeights.inward h (m.muP β).modes h.ampGradW ι y)
              + (∑ α ∈ h.harmonics, h.ampGradW α y) * PieceWeights.outward h (m.muP β).modes h.ampGradW ι y)
            * velAmp v ι σ y ^ 2) / (2 * (m.muP β).eta)
        + -(ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
            * ((1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2) * velAmp v ι σ y ^ 2)
        + -(ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
              * (ModeWeights.ind (0 < (m.muP β).wt y + PieceWeights.wtGrad (m.muP β).wt y) * (m.muP β).share y)
              * gradAmp G ι σ y ^ 2
            + ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
              * (((m.muP β).wt y * (m.muP β).speed y + PieceWeights.wtGrad (m.muP β).wt y) ^ 2
                / (4 * (m.muP β).share y) + (m.muP β).wt y * |(m.muP β).frame|) * velAmp v ι σ y ^ 2) := by
    intro ι
    unfold pieceMuDensity pieceMuPos PieceWeights.harmonicSum
    ring
  have hR : ∀ ι, pieceMuRestMode m h W v G β ι σ y
      = -((m.muP β).wt y * velAmp v ι σ y
          * edgeSum h (m.muP β).modes (fun α => velAmp W α σ y) (fun κ => gradAmp G κ σ y) ι)
        + -(ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
            * (∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y) ^ 2) / (2 * (m.muP β).eta)
        + -(ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
            * ((1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2) * velAmp v ι σ y ^ 2) := by
    intro ι
    unfold pieceMuRestMode
    ring
  have kW := abs_inward_le h (m.muP β).modes h.ampW
  have kW' := abs_outward_le h (m.muP β).modes h.ampW
  have s1 : Summable fun ι => ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
      * ((m.muP β).t4 y * (m.muP β).wt y / 2) * PieceWeights.inward h (m.muP β).modes h.ampW ι y
      * velAmp v ι σ y ^ 2 := by
    refine summable_mul_sq_of_abs_le (K := |(m.muP β).t4 y * (m.muP β).wt y / 2| * ∑ α ∈ h.harmonics, |h.ampW α y|)
      (fun ι => ?_) hx0
    rw [mul_assoc, abs_mul, abs_mul]
    calc _ ≤ 1 * (|(m.muP β).t4 y * (m.muP β).wt y / 2| * |PieceWeights.inward h (m.muP β).modes h.ampW ι y|) :=
          mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg (ind_nonneg _)]; exact ModeWeights.ind_le_one _) (by positivity)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (kW ι y) (abs_nonneg _)
  have s2 : Summable fun ι => (m.muP β).wt y / (2 * (m.muP β).t4 y)
      * PieceWeights.outward h (m.muP β).modes h.ampW ι y * gradAmp G ι σ y ^ 2 := by
    refine summable_mul_sq_of_abs_le (K := |(m.muP β).wt y / (2 * (m.muP β).t4 y)| * (2 * ∑ α ∈ h.harmonics, |h.ampW α y|))
      (fun ι => ?_) hx1
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (kW' ι y) (abs_nonneg _)
  have s3 := (sR.neg).div_const (2 * (m.muP β).eta)
  have s4 : Summable fun ι => ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
      * ((1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2) * velAmp v ι σ y ^ 2 :=
    summable_mul_sq_of_abs_le (K := |(1 / 2) * (m.muP β).eta * (m.muP β).wt y ^ 2|) (fun ι => Breakdown.Coercive.Internal.PieceAbsorb.abs_ind_mul_le _ _) hx0
  have s5 : Summable fun ι => ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
      * (ModeWeights.ind (0 < (m.muP β).wt y + PieceWeights.wtGrad (m.muP β).wt y) * (m.muP β).share y)
      * gradAmp G ι σ y ^ 2 :=
    summable_mul_sq_of_abs_le (fun ι => Breakdown.Coercive.Internal.PieceAbsorb.abs_ind_mul_le _ _) hx1
  have s6 : Summable fun ι => ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
      * (((m.muP β).wt y * (m.muP β).speed y + PieceWeights.wtGrad (m.muP β).wt y) ^ 2
        / (4 * (m.muP β).share y) + (m.muP β).wt y * |(m.muP β).frame|) * velAmp v ι σ y ^ 2 :=
    summable_mul_sq_of_abs_le (fun ι => Breakdown.Coercive.Internal.PieceAbsorb.abs_ind_mul_le _ _) hx0
  have s7 := (sL.neg).div_const (2 * (m.muP β).eta)
  have sQ := (((s1.add s2).neg.add s3).add s4.neg).add (s5.add s6).neg
  have sRr := ((sE.neg).add s7).add s4.neg
  refine ⟨sQ.congr fun ι => (hD ι).symm, sRr.congr fun ι => (hR ι).symm, ?_⟩
  rw [tsum_congr hD, tsum_congr hR]
  have HL := ((((s1.hasSum.add s2.hasSum).neg.add (sR.hasSum.neg.div_const (2 * (m.muP β).eta))).add
    s4.hasSum.neg).add (s5.hasSum.add s6.hasSum).neg)
  have HR := ((sE.hasSum.neg.add (sL.hasSum.neg.div_const (2 * (m.muP β).eta))).add s4.hasSum.neg)
  have hFS : frameSpeedSup W (m.muP β).frame y ≤ (m.muP β).speed y :=
    ciSup_le fun p => hm.muSpeed_ge β p.1 p.2 y
  have hS1 : 0 ≤ pieceNorm (m.muP β).modes (fun κ => gradAmp G κ σ y) := Real.sqrt_nonneg _
  have hS0 : 0 ≤ pieceNorm (m.muP β).modes (fun κ => velAmp v κ σ y) := Real.sqrt_nonneg _
  have hAb : 0 ≤ ModeWeights.ind (0 < (m.muP β).wt y + PieceWeights.wtGrad (m.muP β).wt y) * (m.muP β).share y :=
    mul_nonneg (ind_nonneg _) hsh.le
  have hBb : 0 ≤ ((m.muP β).wt y * (m.muP β).speed y + PieceWeights.wtGrad (m.muP β).wt y) ^ 2
      / (4 * (m.muP β).share y) := div_nonneg (sq_nonneg _) (by linarith)
  have hcb : ((m.muP β).wt y * (m.muP β).speed y + PieceWeights.wtGrad (m.muP β).wt y) ^ 2
      ≤ 4 * (ModeWeights.ind (0 < (m.muP β).wt y + PieceWeights.wtGrad (m.muP β).wt y) * (m.muP β).share y)
        * (((m.muP β).wt y * (m.muP β).speed y + PieceWeights.wtGrad (m.muP β).wt y) ^ 2
          / (4 * (m.muP β).share y)) := by
    by_cases hp : 0 < (m.muP β).wt y + PieceWeights.wtGrad (m.muP β).wt y
    · have hi : ModeWeights.ind (0 < (m.muP β).wt y + PieceWeights.wtGrad (m.muP β).wt y) = 1 := by
        unfold ModeWeights.ind
        simp [hp]
      rw [hi]
      exact le_of_eq (by field_simp)
    · have a0 : (m.muP β).wt y = 0 := by linarith [not_lt.1 hp]
      have a0' : PieceWeights.wtGrad (m.muP β).wt y = 0 := by linarith [not_lt.1 hp]
      rw [a0, a0']
      simp
  have iB := block_le (m.muP β).modes (fun κ => gradAmp G κ σ y) (fun κ => velAmp v κ σ y) hx1 hx0 hAb hBb hcb
  have hsq := pieceNorm_sq (m.muP β).modes (fun κ => velAmp v κ σ y) hx0
  beta_reduce at iB hsq
  have hb1 : ∑' ι, ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
      * (ModeWeights.ind (0 < (m.muP β).wt y + PieceWeights.wtGrad (m.muP β).wt y) * (m.muP β).share y)
      * gradAmp G ι σ y ^ 2
      = (ModeWeights.ind (0 < (m.muP β).wt y + PieceWeights.wtGrad (m.muP β).wt y) * (m.muP β).share y)
        * ∑' ι, ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) * gradAmp G ι σ y ^ 2 := by
    rw [← tsum_mul_left]
    exact tsum_congr fun ι => by ring
  have hb2 : ∑' ι, ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
      * (((m.muP β).wt y * (m.muP β).speed y + PieceWeights.wtGrad (m.muP β).wt y) ^ 2
        / (4 * (m.muP β).share y) + (m.muP β).wt y * |(m.muP β).frame|) * velAmp v ι σ y ^ 2
      = (((m.muP β).wt y * (m.muP β).speed y + PieceWeights.wtGrad (m.muP β).wt y) ^ 2
        / (4 * (m.muP β).share y) + (m.muP β).wt y * |(m.muP β).frame|)
        * ∑' ι, ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) * velAmp v ι σ y ^ 2 := by
    rw [← tsum_mul_left]
    exact tsum_congr fun ι => by ring
  have hmono : ((m.muP β).wt y * frameSpeedSup W (m.muP β).frame y + PieceWeights.wtGrad (m.muP β).wt y)
      * pieceNorm (m.muP β).modes (fun κ => gradAmp G κ σ y) * pieceNorm (m.muP β).modes (fun κ => velAmp v κ σ y)
      ≤ ((m.muP β).wt y * (m.muP β).speed y + PieceWeights.wtGrad (m.muP β).wt y)
      * pieceNorm (m.muP β).modes (fun κ => gradAmp G κ σ y) * pieceNorm (m.muP β).modes (fun κ => velAmp v κ σ y) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hS1) hS0
    linarith [mul_le_mul_of_nonneg_left hFS ha]
  have hPdiv : -(∑' ι, (ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι) * (∑ α ∈ h.harmonics, h.ampGradW α y)
          * (∑ α ∈ h.harmonics, h.ampGradW α y - PieceWeights.inward h (m.muP β).modes h.ampGradW ι y)
          + (∑ α ∈ h.harmonics, h.ampGradW α y) * PieceWeights.outward h (m.muP β).modes h.ampGradW ι y)
          * velAmp v ι σ y ^ 2) / (2 * (m.muP β).eta)
      ≤ -(∑' ι, ModeWeights.ind (PieceWeights.inPiece (m.muP β).modes ι)
          * (∑ α ∈ h.harmonics, gradAmp (gradField W) α σ y * velAmp v (ι - α) σ y) ^ 2) / (2 * (m.muP β).eta) := by
    rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right iP (mul_pos two_pos heta).le)
  have hblk : pieceMuBlock m W v G β σ y = -(((m.muP β).wt y * frameSpeedSup W (m.muP β).frame y
      + PieceWeights.wtGrad (m.muP β).wt y) * pieceNorm (m.muP β).modes (fun κ => gradAmp G κ σ y)
      * pieceNorm (m.muP β).modes (fun κ => velAmp v κ σ y))
      - (m.muP β).wt y * |(m.muP β).frame| * pieceNorm (m.muP β).modes (fun κ => velAmp v κ σ y) ^ 2 := rfl
  have hsq' := congrArg (fun t => (m.muP β).wt y * |(m.muP β).frame| * t) hsq
  beta_reduce at hsq'
  rw [HL.tsum_eq, HR.tsum_eq, hblk]
  linarith [iE, hPdiv, iB, hb1, hb2, hmono, hsq']

end Pieces

end Internal.AbsorbStep

end CoerciveWeak

end Breakdown
