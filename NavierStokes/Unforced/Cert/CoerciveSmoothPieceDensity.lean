/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveNodes
public import NavierStokes.Unforced.Cert.CoercivePieceAbsorb
public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceDensityMeasure
public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceDensityEnergy
public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceDensityBase
public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceDensityPairing
public import PDE.Analysis.ENNReal.Basic

/-!
# The density inequality for a smooth perturbation and weights given piece by piece

For a smooth perturbation and admissible piece weights, the multiplier gap has a split lower bound
with the base density, the positive, rest and block terms of the pieces, and the stretch form.
`Breakdown.Coercive.pieceDensitySmoothHolds_of` derives this node, `PieceDensitySmoothHolds`, from
seven others, among them the pairing split, the energy identity and the estimates of the pieces.
`NavierStokes.Unforced.Cert.CoerciveMain` passes it to the assembly of the coercive theorem for
piece weights.

## Motivation

The coercive theorem for piece weights needs a lower bound of the multiplier gap by the
integral of a density. This module proves it for smooth perturbations. It adds the energy
identity, the base density, the estimates of the eps pieces and the estimates of the mu
pieces: the node `PieceDensitySmoothHolds` of the coercive theorems (chains coercive and cell;
question `unforced`).

## The idea

Let `v` be a smooth perturbation with the right side `F + Σ κᵢ actᵢ`, `F = smoothRight P W v`,
and let `M` be a multiplier field of `v`. The pairing is linear, so the multiplier gap is
`⟨F, M⟩ - c E - cμ S`, with the weighted energy `E` and the seminorm `S` of the mu pieces. The
pairing split writes `⟨F, M⟩` as `∫∫ F · (-Δv)` plus the curl pairings of the eps pieces plus
the velocity pairings of the mu pieces. The energy identity turns the first term into the
vorticity energy plus the integral of the stretch form. Four kinds of lower bounds are then
added: the base density bounds the vorticity energy minus `c E`, each eps piece and each mu
piece has its estimate, and the stretch form is kept as a term. The sum is
`IsSplitLowerBound gap piecePos pieceRest pieceBlock stretchForm`. The addition is made in
`[0, ∞]` with positive and negative parts. It needs that every negative part has a finite
integral and that all terms are measurable.

## Main results

* **all** `Breakdown.Coercive.pieceDensitySmoothHolds_of`: the propositions
  `ModeSquareSumHolds`, `PiecePairingSplitSmoothHolds`, `EnergyIdentitySmoothHolds`,
  `BaseDensitySmoothHolds`, `PieceEpsEstimateSmoothHolds`, `PieceMuEstimateSmoothHolds` and
  `SolenoidalModeHolds` imply `PieceDensitySmoothHolds`. That is: for admissible piece weights
  `m`, a `C²`, time periodic, divergence-free `W` with decay, a bounded weight `w`, measurable,
  time periodic, square integrable actuators, every smooth perturbation `v`, all `κ` and every
  multiplier field `M` of `v`, the split lower bound above holds for the multiplier gap.
* **general lemma** `Breakdown.Coercive.Internal.SmoothPieceDensity.assemble`: the addition in
  abstract form. From split lower bounds of numbers `Xe β` and `Xm β`, a density lower bound
  of `Xb`, a finite negative part of the base, measurable terms, a function `S` whose positive
  and negative parts have finite integrals, and `X = Xb + (∫∫ S⁺ - ∫∫ S⁻) + Σ Xe + Σ Xm`, it
  derives the split lower bound of `X` with the summed terms and `S`.
* **all** `Breakdown.Coercive.Internal.SmoothPieceDensity.epsRest_nonpos`,
  `Breakdown.Coercive.Internal.SmoothPieceDensity.muRest_nonpos`,
  `Breakdown.Coercive.Internal.SmoothPieceDensity.epsBlock_nonpos`,
  `Breakdown.Coercive.Internal.SmoothPieceDensity.muBlock_nonpos`: the rest terms and the block
  terms of the pieces are nonpositive when the weights of the pieces are nonnegative (and the
  numbers `eta` of the mu pieces are positive).

and 5 further lemmas on sums in `[0, ∞]`.

## Relations

The module uses `Breakdown.Coercive.Internal.SmoothPieceDensity.energy_split`,
`Breakdown.Coercive.Internal.SmoothPieceDensity.parts_measurable`,
`Breakdown.Coercive.Internal.SmoothPieceDensity.part_finite`,
`Breakdown.Coercive.Internal.SmoothPieceDensity.pairing_linear`,
`Breakdown.Coercive.Internal.SmoothPieceDensity.right_side_sq` and
`Breakdown.Coercive.Internal.SmoothPieceDensity.base_neg_finite_of_mode_sums` of its five
companion modules. `NavierStokes.Unforced.Cert.CoerciveMain` passes the theorem to
`Breakdown.Coercive.pieceMultiplierDensityHolds_of_nodes`, the assembly behind
`Breakdown.PieceWeights.piece_multiplier_density_proved`.
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensity` uses the abstract addition again.

The module uses the shared lemmas `Breakdown.Coercive.edgeSum_nonneg` of
`NavierStokes.Unforced.Cert.ExtendedCoerciveDefsLemmas`.

The module uses the shared lemmas `PDE.Analysis.add_add_ofReal_neg_add_le`,
`PDE.Analysis.sum_add_ofReal_neg_sum_le` and `PDE.Analysis.add_ofReal_neg_le_iff_toReal_le` of
`PDE.Analysis.ENNReal.Basic`.

## What stays open

The theorem is an implication from seven propositions; `NavierStokes.Unforced.Cert.CoerciveMain`
supplies their proofs. It is for smooth perturbations;
`Breakdown.Coercive.pieceDensityPassageHolds_of` passes to all perturbations. That the piece
weights are admissible for `W` is a hypothesis.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothPieceDensity

open Internal.PieceAbsorb

theorem dbl_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → Space → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (fun z : ℝ × Space => f i z.1 z.2) slabMeasure) :
    ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑ i ∈ s, f i σ y
      = ∑ i ∈ s, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, f i σ y := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro i s hi ih hf
    simp only [Finset.sum_insert hi]
    rw [lintegral_add_iter (f := fun σ y => f i σ y) (g := fun σ y => ∑ j ∈ s, f j σ y)
      (Finset.aemeasurable_fun_sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]


/-- Split lower bounds of finitely many numbers and a density lower bound add up to a split lower
bound of their sum. From `IsSplitLowerBound` for the numbers `Xe β` and `Xm β`, with nonnegative
positive terms and nonpositive rest and block terms, `IsDensityLowerBound Xb b`, a finite negative
part of `b`, measurable terms, a function `S` whose positive and negative parts have finite
integrals, and `X = Xb + (∫∫ S⁺ - ∫∫ S⁻) + Σ Xe + Σ Xm`, it derives the split lower bound of `X`.
The terms of `X` are the summed terms, with `b` added to the rest terms, and `S`. -/
theorem assemble {nE nM : ℕ} {X Xb sJ : ℝ} {Xe : Fin nE → ℝ} {Xm : Fin nM → ℝ}
    (b : ℝ → Space → ℤ × ℤ → ℝ) (ep er : Fin nE → ℝ → Space → ℤ × ℤ → ℝ) (eb : Fin nE → ℝ → Space → ℝ)
    (mp mr : Fin nM → ℝ → Space → ℤ × ℤ → ℝ) (mb : Fin nM → ℝ → Space → ℝ) (S : ℝ → Space → ℝ)
    (hep : ∀ β σ y ι, 0 ≤ ep β σ y ι) (her : ∀ β σ y ι, er β σ y ι ≤ 0) (heb : ∀ β σ y, eb β σ y ≤ 0)
    (hmp : ∀ β σ y ι, 0 ≤ mp β σ y ι) (hmr : ∀ β σ y ι, mr β σ y ι ≤ 0) (hmb : ∀ β σ y, mb β σ y ≤ 0)
    (hE : ∀ β, IsSplitLowerBound (Xe β) (ep β) (er β) (eb β) (fun _ _ => 0))
    (hM : ∀ β, IsSplitLowerBound (Xm β) (mp β) (mr β) (mb β) (fun _ _ => 0))
    (hB : IsDensityLowerBound Xb b)
    (hbn : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι, ENNReal.ofReal (-b σ y ι)) < ⊤)
    (mEp : ∀ β, AEMeasurable (fun z : ℝ × Space => ∑' ι, ENNReal.ofReal (ep β z.1 z.2 ι)) slabMeasure)
    (mMp : ∀ β, AEMeasurable (fun z : ℝ × Space => ∑' ι, ENNReal.ofReal (mp β z.1 z.2 ι)) slabMeasure)
    (mBp : AEMeasurable (fun z : ℝ × Space => ∑' ι, ENNReal.ofReal (b z.1 z.2 ι)) slabMeasure)
    (mEn : ∀ β, AEMeasurable (fun z : ℝ × Space =>
      (∑' ι, ENNReal.ofReal (-er β z.1 z.2 ι)) + ENNReal.ofReal (-eb β z.1 z.2)) slabMeasure)
    (mMn : ∀ β, AEMeasurable (fun z : ℝ × Space =>
      (∑' ι, ENNReal.ofReal (-mr β z.1 z.2 ι)) + ENNReal.ofReal (-mb β z.1 z.2)) slabMeasure)
    (mSp : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (S z.1 z.2)) slabMeasure)
    (mSn : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (-S z.1 z.2)) slabMeasure)
    (hSp : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (S σ y)) < ⊤)
    (hSn : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-S σ y)) < ⊤)
    (hsJ : sJ = (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (S σ y)).toReal
      - (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-S σ y)).toReal)
    (hX : X = Xb + sJ + ∑ β, Xe β + ∑ β, Xm β) :
    IsSplitLowerBound X (fun σ y ι => ∑ β, ep β σ y ι + ∑ β, mp β σ y ι)
      (fun σ y ι => b σ y ι + ∑ β, er β σ y ι + ∑ β, mr β σ y ι)
      (fun σ y => ∑ β, eb β σ y + ∑ β, mb β σ y) S := by
  have cE : ∀ β, (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι, ENNReal.ofReal (ep β σ y ι)) + ENNReal.ofReal (-Xe β)
      ≤ ENNReal.ofReal (Xe β) + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
        ((∑' ι, ENNReal.ofReal (-er β σ y ι)) + ENNReal.ofReal (-eb β σ y)) := by
    intro β
    have h2 := (hE β).2
    have z1 : ∀ σ y ι, ENNReal.ofReal (er β σ y ι) = 0 := fun σ y ι => ENNReal.ofReal_of_nonpos (her β σ y ι)
    have z2 : ∀ σ y, ENNReal.ofReal (eb β σ y) = 0 := fun σ y => ENNReal.ofReal_of_nonpos (heb β σ y)
    simpa only [z1, z2, tsum_zero, add_zero, neg_zero, ENNReal.ofReal_zero] using h2
  have cM : ∀ β, (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι, ENNReal.ofReal (mp β σ y ι)) + ENNReal.ofReal (-Xm β)
      ≤ ENNReal.ofReal (Xm β) + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
        ((∑' ι, ENNReal.ofReal (-mr β σ y ι)) + ENNReal.ofReal (-mb β σ y)) := by
    intro β
    have h2 := (hM β).2
    have z1 : ∀ σ y ι, ENNReal.ofReal (mr β σ y ι) = 0 := fun σ y ι => ENNReal.ofReal_of_nonpos (hmr β σ y ι)
    have z2 : ∀ σ y, ENNReal.ofReal (mb β σ y) = 0 := fun σ y => ENNReal.ofReal_of_nonpos (hmb β σ y)
    simpa only [z1, z2, tsum_zero, add_zero, neg_zero, ENNReal.ofReal_zero] using h2
  have fE := fun β => (hE β).1
  have fM := fun β => (hM β).1
  have sE := sum_add_ofReal_neg_sum_le Finset.univ (fun β _ => cE β) (fun β _ => (fE β).ne)
  have sM := sum_add_ofReal_neg_sum_le Finset.univ (fun β _ => cM β) (fun β _ => (fM β).ne)
  have sS : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (S σ y)) + ENNReal.ofReal (-sJ)
      ≤ ENNReal.ofReal sJ + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-S σ y) := by
    rw [add_ofReal_neg_le_iff_toReal_le hSp.ne hSn.ne]
    linarith
  have nE : ∑ β, (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
      ((∑' ι, ENNReal.ofReal (-er β σ y ι)) + ENNReal.ofReal (-eb β σ y))) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun β _ => (fE β).ne
  have nM : ∑ β, (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
      ((∑' ι, ENNReal.ofReal (-mr β σ y ι)) + ENNReal.ofReal (-mb β σ y))) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun β _ => (fM β).ne
  have tot := add_add_ofReal_neg_add_le (add_add_ofReal_neg_add_le (add_add_ofReal_neg_add_le hB sS hbn.ne hSn.ne) sE
    (ENNReal.add_ne_top.2 ⟨hbn.ne, hSn.ne⟩) nE) sM
    (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hbn.ne, hSn.ne⟩, nE⟩) nM
  rw [← hX] at tot
  have mAp := ((Finset.aemeasurable_fun_sum Finset.univ fun β _ => mEp β).add
    (Finset.aemeasurable_fun_sum Finset.univ fun β _ => mMp β)).add mBp
  have mNe := Finset.aemeasurable_fun_sum Finset.univ fun β _ => mEn β
  have mNm := Finset.aemeasurable_fun_sum Finset.univ fun β _ => mMn β
  have eN : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ((∑' ι, ENNReal.ofReal (-b σ y ι))
        + ∑ β, ((∑' ι, ENNReal.ofReal (-er β σ y ι)) + ENNReal.ofReal (-eb β σ y))
        + ∑ β, ((∑' ι, ENNReal.ofReal (-mr β σ y ι)) + ENNReal.ofReal (-mb β σ y))))
      = (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι, ENNReal.ofReal (-b σ y ι))
        + ∑ β, (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
          ((∑' ι, ENNReal.ofReal (-er β σ y ι)) + ENNReal.ofReal (-eb β σ y)))
        + ∑ β, (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
          ((∑' ι, ENNReal.ofReal (-mr β σ y ι)) + ENNReal.ofReal (-mb β σ y))) := by
    rw [lintegral_add_iter mNm, lintegral_add_iter mNe, dbl_sum Finset.univ fun β _ => mEn β,
      dbl_sum Finset.univ fun β _ => mMn β]
  have hNfin : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ((∑' ι, ENNReal.ofReal (-b σ y ι))
        + ∑ β, ((∑' ι, ENNReal.ofReal (-er β σ y ι)) + ENNReal.ofReal (-eb β σ y))
        + ∑ β, ((∑' ι, ENNReal.ofReal (-mr β σ y ι)) + ENNReal.ofReal (-mb β σ y)))) < ⊤ := by
    rw [eN]
    exact lt_top_iff_ne_top.2 (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hbn.ne, nE⟩, nM⟩)
  have hpt : ∀ σ y, (∑' ι, ENNReal.ofReal (∑ β, ep β σ y ι + ∑ β, mp β σ y ι))
        + (∑' ι, ENNReal.ofReal (b σ y ι + ∑ β, er β σ y ι + ∑ β, mr β σ y ι))
        + ENNReal.ofReal (∑ β, eb β σ y + ∑ β, mb β σ y)
        + ((∑' ι, ENNReal.ofReal (-b σ y ι))
          + ∑ β, ((∑' ι, ENNReal.ofReal (-er β σ y ι)) + ENNReal.ofReal (-eb β σ y))
          + ∑ β, ((∑' ι, ENNReal.ofReal (-mr β σ y ι)) + ENNReal.ofReal (-mb β σ y)))
      ≤ ((∑ β, ∑' ι, ENNReal.ofReal (ep β σ y ι)) + (∑ β, ∑' ι, ENNReal.ofReal (mp β σ y ι))
          + ∑' ι, ENNReal.ofReal (b σ y ι))
        + ((∑' ι, ENNReal.ofReal (-(b σ y ι + ∑ β, er β σ y ι + ∑ β, mr β σ y ι)))
          + ENNReal.ofReal (-(∑ β, eb β σ y + ∑ β, mb β σ y))) := fun σ y =>
    tsum_ofReal_sum_add_tsum_neg_le (b σ y) (fun β => ep β σ y) (fun β => er β σ y) (fun β => eb β σ y) (fun β => mp β σ y)
      (fun β => mr β σ y) (fun β => mb β σ y) (fun β => hep β σ y) (fun β => her β σ y) (fun β => heb β σ y)
      (fun β => hmp β σ y) (fun β => hmr β σ y) (fun β => hmb β σ y)
  have hXagg : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, (((∑ β, ∑' ι, ENNReal.ofReal (ep β σ y ι))
          + (∑ β, ∑' ι, ENNReal.ofReal (mp β σ y ι)) + ∑' ι, ENNReal.ofReal (b σ y ι))
          + ENNReal.ofReal (S σ y))) + ENNReal.ofReal (-X)
      ≤ ENNReal.ofReal X + ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, (((∑' ι, ENNReal.ofReal (-b σ y ι))
          + ∑ β, ((∑' ι, ENNReal.ofReal (-er β σ y ι)) + ENNReal.ofReal (-eb β σ y))
          + ∑ β, ((∑' ι, ENNReal.ofReal (-mr β σ y ι)) + ENNReal.ofReal (-mb β σ y)))
          + ENNReal.ofReal (-S σ y)) := by
    rw [lintegral_add_iter mSp, lintegral_add_iter mBp,
      lintegral_add_iter (Finset.aemeasurable_fun_sum Finset.univ fun β _ => mMp β),
      dbl_sum Finset.univ fun β _ => mEp β, dbl_sum Finset.univ fun β _ => mMp β,
      lintegral_add_iter mSn, eN]
    refine le_trans (le_of_eq ?_) (tot.trans (le_of_eq ?_)) <;> ring
  have hA : AEMeasurable (fun z : ℝ × Space => ((∑ β, ∑' ι, ENNReal.ofReal (ep β z.1 z.2 ι))
      + (∑ β, ∑' ι, ENNReal.ofReal (mp β z.1 z.2 ι)) + ∑' ι, ENNReal.ofReal (b z.1 z.2 ι))
      + ENNReal.ofReal (S z.1 z.2)) slabMeasure := mAp.add mSp
  refine ⟨lt_of_le_of_lt (lintegral_mono fun σ => lintegral_mono fun y =>
    tsum_ofReal_neg_sum_add_le (b σ y) (fun β => er β σ y) (fun β => eb β σ y) (fun β => mr β σ y) (fun β => mb β σ y)
      (fun β => her β σ y) (fun β => heb β σ y) (fun β => hmr β σ y) (fun β => hmb β σ y)) hNfin, ?_⟩
  exact transfer (X := X)
    (Dp := fun σ y => (∑' ι, ENNReal.ofReal (∑ β, ep β σ y ι + ∑ β, mp β σ y ι))
        + (∑' ι, ENNReal.ofReal (b σ y ι + ∑ β, er β σ y ι + ∑ β, mr β σ y ι))
        + ENNReal.ofReal (∑ β, eb β σ y + ∑ β, mb β σ y))
    (Dn := fun σ y => (∑' ι, ENNReal.ofReal (-(b σ y ι + ∑ β, er β σ y ι + ∑ β, mr β σ y ι)))
          + ENNReal.ofReal (-(∑ β, eb β σ y + ∑ β, mb β σ y)))
    (Ap := fun σ y => (∑ β, ∑' ι, ENNReal.ofReal (ep β σ y ι)) + (∑ β, ∑' ι, ENNReal.ofReal (mp β σ y ι))
          + ∑' ι, ENNReal.ofReal (b σ y ι))
    (N := fun σ y => (∑' ι, ENNReal.ofReal (-b σ y ι))
          + ∑ β, ((∑' ι, ENNReal.ofReal (-er β σ y ι)) + ENNReal.ofReal (-eb β σ y))
          + ∑ β, ((∑' ι, ENNReal.ofReal (-mr β σ y ι)) + ENNReal.ofReal (-mb β σ y)))
    (Jp := fun σ y => ENNReal.ofReal (S σ y)) (Jn := fun σ y => ENNReal.ofReal (-S σ y))
    hA mSn (Filter.Eventually.of_forall fun z => hpt z.1 z.2) hNfin hXagg


section Pieces

variable {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ)
  (W v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
  (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))

theorem epsRest_nonpos (hE : ∀ β y, 0 ≤ (m.epsP β).wt y) (β : Fin nE) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) :
    pieceEpsRestMode m h W v G H β ι σ y ≤ 0 := by
  unfold pieceEpsRestMode
  refine neg_nonpos.2 (mul_nonneg (mul_nonneg (hE β y) (Real.sqrt_nonneg _)) ?_)
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;>
    exact edgeSum_nonneg _ _ _ _ (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) _

theorem muRest_nonpos (hM : ∀ β y, 0 ≤ (m.muP β).wt y) (hη : ∀ β, 0 < (m.muP β).eta) (β : Fin nM)
    (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : pieceMuRestMode m h W v G β ι σ y ≤ 0 := by
  unfold pieceMuRestMode
  refine sub_nonpos.2 ((neg_nonpos.2 ?_).trans ?_)
  · exact mul_nonneg (mul_nonneg (hM β y) (Real.sqrt_nonneg _))
      (edgeSum_nonneg _ _ _ _ (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) _)
  · refine mul_nonneg (ind_nonneg _) (add_nonneg (div_nonneg (sq_nonneg _) (by linarith [hη β])) ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hη β).le) (sq_nonneg _)) (sq_nonneg _)

theorem epsBlock_nonpos (hE : ∀ β y, 0 ≤ (m.epsP β).wt y) (β : Fin nE) (σ : ℝ) (y : Space) :
    pieceEpsBlock m W v G H β σ y ≤ 0 := by
  have hFS : ∀ a, 0 ≤ frameSpeedSup W a y := fun a => Real.iSup_nonneg fun _ => norm_nonneg _
  have hvS : 0 ≤ vortSup W y := Real.iSup_nonneg fun _ => norm_nonneg _
  have hvGS : 0 ≤ vortGradSup W y := Real.iSup_nonneg fun _ => norm_nonneg _
  have hpn : ∀ T (g : ℤ × ℤ → ℝ), 0 ≤ pieceNorm T g := fun _ _ => Real.sqrt_nonneg _
  have hwg : ∀ f, 0 ≤ PieceWeights.wtGrad f y := fun _ => norm_nonneg _
  unfold pieceEpsBlock
  have ha := hE β y
  have h1 := hpn (m.epsP β).modes (fun κ => vortGradAmp H κ σ y)
  have h2 := hpn (m.epsP β).modes (fun κ => vortAmp G κ σ y)
  have h3 := hpn (m.epsP β).modes (fun κ => velAmp v κ σ y)
  have h4 := hpn (m.epsP β).modes (fun κ => gradAmp G κ σ y)
  nlinarith [mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg ha (hFS (m.epsP β).frame)) (hwg (m.epsP β).wt)) h1) h2,
    mul_nonneg (mul_nonneg ha (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hvS)
      (abs_nonneg (m.epsP β).frame))) (sq_nonneg (pieceNorm (m.epsP β).modes (fun κ => vortAmp G κ σ y))),
    mul_nonneg (mul_nonneg (mul_nonneg ha hvGS) h3) h2, mul_nonneg (mul_nonneg (mul_nonneg ha hvS) h4) h2]

theorem muBlock_nonpos (hM : ∀ β y, 0 ≤ (m.muP β).wt y) (β : Fin nM) (σ : ℝ) (y : Space) :
    pieceMuBlock m W v G β σ y ≤ 0 := by
  have hFS : ∀ a, 0 ≤ frameSpeedSup W a y := fun a => Real.iSup_nonneg fun _ => norm_nonneg _
  have hpn : ∀ T (g : ℤ × ℤ → ℝ), 0 ≤ pieceNorm T g := fun _ _ => Real.sqrt_nonneg _
  have hwg : ∀ f, 0 ≤ PieceWeights.wtGrad f y := fun _ => norm_nonneg _
  unfold pieceMuBlock
  have ha := hM β y
  have h1 := hpn (m.muP β).modes (fun κ => gradAmp G κ σ y)
  have h2 := hpn (m.muP β).modes (fun κ => velAmp v κ σ y)
  nlinarith [mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg ha (hFS (m.muP β).frame)) (hwg (m.muP β).wt)) h1) h2,
    mul_nonneg (mul_nonneg ha (abs_nonneg (m.muP β).frame))
      (sq_nonneg (pieceNorm (m.muP β).modes (fun κ => velAmp v κ σ y)))]

end Pieces

end Internal.SmoothPieceDensity

open Internal.SmoothPieceDensity Internal.PieceAbsorb in
theorem pieceDensitySmoothHolds_of (hP : ModeSquareSumHolds) (hSplit : PiecePairingSplitSmoothHolds) (hI1 : EnergyIdentitySmoothHolds)
    (hBase : BaseDensitySmoothHolds) (hEps : PieceEpsEstimateSmoothHolds) (hMu : PieceMuEstimateSmoothHolds)
    (hSolenoidal : SolenoidalModeHolds) : PieceDensitySmoothHolds := by
  intro C nE nM m P h w k W act w₀ epsSup epsGradSup ratio hm hW hWp hWdiv hWdecay hwb hactm hactp hact2 v hv κ M hM
  obtain ⟨hRm, hRp, hR2⟩ := right_side_sq P W v hW hWp hWdecay hv
  obtain ⟨Q, hQ, -⟩ := hSolenoidal _ hRm hRp hR2
  have hsplit := hSplit m P h w W hm hW hWp hWdiv hWdecay hwb v hv M Q hM hQ
  have hI := hI1 P W v hm.period_pos hW hWp hWdiv hWdecay hv
  have hB := hBase P m.classOf m.convD m.convZ m.c w w₀ hm.finite_classes hm.weight_pos hm.weight_lower hwb
    hm.weight_measurable hm.weight_axi hm.convD_smooth hm.convZ_smooth hm.convD_axi hm.convZ_axi hm.convD_decay
    hm.convZ_decay v hv
  have hE := fun β => hEps m P h w W hm hW hWp hWdiv hWdecay hwb v hv β
  have hMu' := fun β => hMu m P h w W hm hW hWp hWdiv hWdecay hwb v hv Q hQ β
  obtain ⟨mSp, mSn, hSp, hSn, hSeq⟩ := energy_split P W v hW hWp hWdiv hWdecay hv
  obtain ⟨mEp, mMp, mBp, mEn, mMn⟩ := parts_measurable m P h w W v hm hW hWdecay hv
  have hpart : ∀ β, pieceSeminormPart m P β v ≠ ⊤ := fun β => (part_finite m P v hm.cμ_lt_one β (hMu' β)).ne
  have hlin := pairing_linear (smoothRight P W v) M act κ hRm hR2 hactm hact2 hM.1 hM.2.2.1
  refine assemble
    (Xb := vorticityEnergy v - m.c * weightedEnergy w (gradField v) (secondDerivField v))
    (Xe := fun β => epsPairing (fun ι y => PieceWeights.sgn (m.epsP β).modes ι * (m.epsP β).wt y) v
      (smoothRight P W v))
    (Xm := fun β => muPairing (fun ι y => PieceWeights.sgn (m.muP β).modes ι * (m.muP β).wt y) v Q
      - m.cμ * (pieceSeminormPart m P β v).toReal)
    (fun σ y ι => modeVals v (gradField v) (secondDerivField v) ι σ y (baseDensity m.convD m.convZ (m.classOf ι) m.c w y))
    (fun β σ y ι => pieceEpsPos m P (gradField v) β ι σ y)
    (fun β σ y ι => pieceEpsRestMode m h W v (gradField v) (secondDerivField v) β ι σ y)
    (fun β σ y => pieceEpsBlock m W v (gradField v) (secondDerivField v) β σ y)
    (fun β σ y ι => pieceMuPos m P v β ι σ y)
    (fun β σ y ι => pieceMuRestMode m h W v (gradField v) β ι σ y)
    (fun β σ y => pieceMuBlock m W v (gradField v) β σ y)
    (stretchForm W v (gradField v))
    (fun β σ y ι => ?_) (fun β σ y ι => epsRest_nonpos m h W v _ _ hm.eps_wt_nonneg β ι σ y)
    (fun β σ y => epsBlock_nonpos m W v _ _ hm.eps_wt_nonneg β σ y)
    (fun β σ y ι => ?_) (fun β σ y ι => muRest_nonpos m h W v _ hm.mu_wt_nonneg hm.mu_eta_pos β ι σ y)
    (fun β σ y => muBlock_nonpos m W v _ hm.mu_wt_nonneg β σ y)
    hE hMu' hB (base_neg_finite_of_mode_sums m P h w W v hP hm hwb hv) mEp mMp mBp mEn mMn mSp mSn hSp hSn rfl ?_
  · unfold pieceEpsPos
    exact mul_nonneg (mul_nonneg (mul_nonneg (ind_nonneg _) (hm.eps_wt_nonneg β y)) (abs_nonneg _)) (sq_nonneg _)
  · unfold pieceMuPos
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ind_nonneg _) (sub_nonneg.2 hm.cμ_lt_one.le))
      (hm.mu_wt_nonneg β y)) (abs_nonneg _)) (sq_nonneg _)
  · unfold PieceWeights.multiplierGap
    rw [hlin, hsplit, hI, hSeq]
    have hsn : (m.seminormSq P v).toReal = ∑ β, (pieceSeminormPart m P β v).toReal := by
      rw [show m.seminormSq P v = ∑ β, pieceSeminormPart m P β v from rfl,
        ENNReal.toReal_sum fun β _ => hpart β]
    rw [hsn, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring

end Coercive

end Breakdown
