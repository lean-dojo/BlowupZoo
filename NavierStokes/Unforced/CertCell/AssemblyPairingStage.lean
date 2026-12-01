/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPairingStageParts
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Assembly
import PDE.Analysis.Complex.Numbers
import PDE.Analysis.Scalar.Inequalities.Basic
import PDE.Analysis.Scalar.Sums

/-!
# The pairing stage: the pairings with actuators and pins in the variables of a cell

On a cell the pairings with actuators and pins appear as the pair share, a pairing of gradient modes
with given profiles. The main result is
`Breakdown.CertCell.Assembly.pairingStageHolds_of_lowTailSplit`: given `LowTailSplitHolds` and
`ProjResidualOrthogonal`, under `PairingConditions` the kept pairing form plus the band term is at
most `pairShare` plus tail and leak terms. `Breakdown.CertCell.pairingStage_closed` in
`NavierStokes.Unforced.CertCell.CellLayerClosed` supplies the two hypotheses.

## Motivation

The coercive form contains the pairings of the perturbation with the actuators and the pins,
times the multipliers `κ` and the pin variables `ζ`. On a cell they appear as the pair share,
the pairing of the gradient modes with given profiles. This module bounds the part of the
cell form that stands for them by the pair share plus tail and leak terms. It serves the cell
layer (question `unforced`), in the assembly of the form of one cell.

## The idea

The pair share of a cell is the sum over the pair labels `ι` of the cross terms
`pairCross ι = ∫ r Re ∑_{ab} conj(∇u_ι)_{ab} X_{ι,ab}`, where `X_ι` is the pairing profile
with the weights `(κ, 2ζ)`. The labels fall into three classes. For a band label the cross
term is the band term of the stage. For a resolved label the gradient mode is a polynomial
given by the state plus a tail that is orthogonal to polynomials for the line weight. So the
tail pairs only with the residual of the profile after projection, and Young's inequality
bounds this pairing by `γ` times the tail norm plus the Gram form of the residuals divided
by `4γ`. For a label that is neither resolved nor in the band, Young's inequality bounds the
cross term by a leak term plus the Gram form divided by `4γ`. The kept form is at most the
pairings of the polynomial parts minus all Gram terms (hypothesis `kept_le`). The sum of the
three classes is the stage.

## Main results

* **all** `Breakdown.CertCell.Assembly.pairingStageHolds_of_lowTailSplit`: the propositions
  `LowTailSplitHolds` and `ProjResidualOrthogonal` give `PairingStageHolds`. That is: for
  regular data whose cell states lie in the class `S` (`CellStatesIn`), under
  `PairingConditions`, for every cell tuple, the kept pairing form at the cell state plus
  the term `bandLinear` with `pairingSource` is at most `pairShare` plus the sum over the
  resolved modes of `pairingStrainCost ι * tailStrainSq ι` plus `pairingLeakAmount`.
* **all** `Breakdown.CertCell.Assembly.Internal.RestrictedPairing.stage_cell`: the same for
  fixed data `D`, `R`, `A`, `Q`, `S`, from `LowTailSplit D R`.
* **definition** `Breakdown.CertCell.Assembly.Internal.RestrictedPairing.pairCross`: the cross
  term of the gradient mode `ι` with the pairing profile of the weights `w`.
* **all** `Breakdown.CertCell.Assembly.Internal.RestrictedPairing.share_eq`,
  `Breakdown.CertCell.Assembly.Internal.RestrictedPairing.band_term_eq`: the pair share is the
  sum of the cross terms over the pair labels; the band term of a band label is its cross
  term if the label is a pair label, and zero otherwise.
* **all** `Breakdown.CertCell.Assembly.Internal.RestrictedPairing.resolved_bound`,
  `Breakdown.CertCell.Assembly.Internal.RestrictedPairing.other_bound`: the two bounds by
  Young's inequality, for a resolved pair label and for a pair label that is neither
  resolved nor in the band.
* **all** `Breakdown.CertCell.Assembly.Internal.RestrictedPairing.pairCross_dead`: the cross
  term is zero when all pair profiles of the label vanish almost everywhere on the cell.

## Relations

The statement is `Breakdown.CertCell.Assembly.PairingStageHolds` of
`NavierStokes.Unforced.CertCell.AssemblyStatements`; its conditions are
`Breakdown.CertCell.Assembly.PairingConditions` of
`NavierStokes.Unforced.CertCell.StatementDefs`. The proof uses the lemmas of
`NavierStokes.Unforced.CertCell.AssemblyPairingStageParts`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` applies the theorem to
`Breakdown.CertCell.Assembly.lowTailSplit_holds` and
`Breakdown.CertCell.Assembly.Internal.PotentialTails.proj_orth_of_sq`, and passes the result
to `Breakdown.CertCell.cellResidualFromConditions_of`.

The module uses the shared lemmas `PDE.Analysis.sum_eq_sum_filter_add_of_disjoint` of
`PDE.Analysis.Scalar.Sums`.

## What stays open

The bound `kept_le` of the kept form, the form of the band source and the Gram bounds of the
profiles are hypotheses, the fields of `PairingConditions`. In the cell layer they belong to
the entry conditions of a cell system.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown.CertCell.Assembly.Internal.RestrictedPairing

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus
open Breakdown.CertCell.Assembly.Internal.PotentialTails

attribute [local instance] Breakdown.CertCell.Assembly.Internal.PotentialTails.rect_finite

section Classes

variable {k : ℕ} {C : Type} {nE nM : ℕ}

/-- The cross term of the gradient mode `ι` of `G` with the pairing profile of the weights `w`, on
the cell `K`. It is `∫ r Re ∑_{ab} conj(∇u_ι)_{ab} X_{ι,ab}` over the rectangle of the cell, where
`(∇u_ι)_{ab}` is `gradAt D.azimuthOrder ι G a b p`, `X_ι` is `pairingProfile D R K w ι p` and
`r = p.1`. -/
def pairCross (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (K : Fin D.mesh.count)
    (w : Fin k ⊕ Fin k → ℂ) (G : ℝ → Space → (Space →L[ℝ] Space)) (ι : ℤ × ℤ) : ℝ :=
  ∫ p in (D.mesh.box K).rect, ∑ a : Fin 3, ∑ b : Fin 3,
    p.1 * ((starRingEnd ℂ) (gradAt D.azimuthOrder ι G a b p) * pairingProfile D R K w ι p a b).re

/-- The cross term `pairCross D R K w G ι` is zero when all pair profiles of the label `ι` vanish
almost everywhere on the rectangle of the cell `K`. The hypothesis is `¬ ProfileLive D R K ι`, on
the profiles `R.pairProfile K g ι`. -/
theorem pairCross_dead (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (K : Fin D.mesh.count)
    (w : Fin k ⊕ Fin k → ℂ) (G : ℝ → Space → (Space →L[ℝ] Space)) (ι : ℤ × ℤ) (h : ¬ ProfileLive D R K ι) :
    pairCross D R K w G ι = 0 := by
  unfold pairCross
  have hz : (fun p : ℝ × ℝ => ∑ a : Fin 3, ∑ b : Fin 3,
      p.1 * ((starRingEnd ℂ) (gradAt D.azimuthOrder ι G a b p) * pairingProfile D R K w ι p a b).re)
      =ᵐ[volume.restrict (D.mesh.box K).rect] fun _ => (0 : ℝ) := by
    filter_upwards [profile_ae_zero D R K ι h w] with p hp
    simp [hp]
  rw [integral_congr_ae hz]
  simp

theorem share_eq (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (hcc : CellCalculusConditions D R)
    (hT : TrueFieldRegular D) {K : Fin D.mesh.count} (hK : IsCellBox (D.mesh.box K)) {q : Fin k → ℝ}
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {gg : ℝ → Space → Space} {κ : Fin k → ℝ}
    {F Pg : ℝ → Space → Space} (ht : IsCellTuple D K q v G H gg κ F Pg) (ζ : Fin k → ℝ) :
    pairShare D K R.pairLabels (R.pairProfile K) κ ζ G
      = ∑ ι ∈ R.pairLabels, pairCross D R K (fun g => ((pairWeight κ ζ g : ℝ) : ℂ)) G ι := by
  have hXC : ∀ g ι a b, ∃ Cc : ℝ, ∀ p ∈ (D.mesh.box K).rect, ‖R.pairProfile K g ι p a b‖ ≤ Cc := by
    intro g ι a b
    obtain ⟨Cc, hC⟩ := (hcc.pair_profile_regular K g ι).2
    exact ⟨Cc, fun p hp => hC p hp a b⟩
  have hre : ∀ g ι, (∫ p in (D.mesh.box K).rect, (p.1 : ℂ) * ∑ a : Fin 3, ∑ b : Fin 3,
        gradAt D.azimuthOrder ι G a b p * (starRingEnd ℂ) (R.pairProfile K g ι p a b)).re
      = ∫ p in (D.mesh.box K).rect, ∑ a : Fin 3, ∑ b : Fin 3,
        p.1 * ((starRingEnd ℂ) (gradAt D.azimuthOrder ι G a b p) * R.pairProfile K g ι p a b).re := fun g ι =>
    re_integral_pair_sum (D.mesh.box K) hK (fun a b p => gradAt D.azimuthOrder ι G a b p)
      (fun a b p => R.pairProfile K g ι p a b) (fun a b => (grad_regular D hT hK ht ι a b).1)
      (fun a b => (grad_regular D hT hK ht ι a b).2.1) (fun a b => (hcc.pair_profile_regular K g ι).1 a b)
      (hXC g ι)
  have hint : ∀ g ι, IntegrableOn (fun p => ∑ a : Fin 3, ∑ b : Fin 3,
        p.1 * ((starRingEnd ℂ) (gradAt D.azimuthOrder ι G a b p) * R.pairProfile K g ι p a b).re)
        (D.mesh.box K).rect := fun g ι =>
    cross_sum_integrable (D.mesh.box K) hK (fun a b p => gradAt D.azimuthOrder ι G a b p)
      (fun a b p => R.pairProfile K g ι p a b) (fun a b => (grad_regular D hT hK ht ι a b).1)
      (fun a b => (grad_regular D hT hK ht ι a b).2.1) (fun a b => (hcc.pair_profile_regular K g ι).1 a b)
      (hXC g ι)
  unfold pairShare
  simp only [hre]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ι _ => ?_
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun g _ => ((hint g ι).const_mul (pairWeight κ ζ g))]
  unfold pairCross
  congr 1
  funext p
  unfold pairingProfile
  simp only [Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_left_comm ((starRingEnd ℂ) _), Complex.re_ofReal_mul]
  ring

theorem band_term_eq (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (Q : Fin D.mesh.count → PairingData k) (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop)
    (hC : PairingConditions D R A Q S) (K : Fin D.mesh.count)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (x : CellVars D R K → ℂ) (hx : S K x)
    (ι : ℤ × ℤ) (hι : ι ∈ D.mesh.band K) :
    (∫ p in (D.mesh.box K).rect, p.1 * (2 * (∑ j, (starRingEnd ℂ)
        (linearField ((A.blocks K).pairingSource ι) x p j) * bandProfile D ι v G p j).re))
      = if ι ∈ R.pairLabels then pairCross D R K (pairWeightOf x) G ι else 0 := by
  split_ifs with hL
  · unfold pairCross
    congr 1
    funext p
    rw [hC.source_eq K ι hι x hx p hL, Complex.re_sum, sum_fin12]
    simp only [bandProfile, pairVec_at_grad, pairVec_at_vel, Pi.zero_apply, map_zero, zero_mul, Complex.zero_re,
      Finset.sum_const_zero, add_zero, re_conj_half_mul_mul, gradArray]
    simp only [Fin.sum_univ_three]
    ring
  · have h0 : ∀ p, linearField ((A.blocks K).pairingSource ι) x p = 0 := hC.source_zero K ι hι hL x hx
    simp [h0]

open Classical in
theorem resolved_bound (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (Q : Fin D.mesh.count → PairingData k) (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop)
    (hC : PairingConditions D R A Q S) (hT : TrueFieldRegular D)
    (hLT : LowTailSplit D R) (hPO : ProjResidualOrthogonal) {K : Fin D.mesh.count} {q : Fin k → ℝ}
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {gg : ℝ → Space → Space} {κ : Fin k → ℝ}
    {F Pg : ℝ → Space → Space} (ht : IsCellTuple D K q v G H gg κ F Pg) (ζ : Fin k → ℝ)
    (η : Fin (R.portCount K) → ℂ) (ι : D.mesh.resolved K) (hL : ι.1 ∈ R.pairLabels) :
    (∫ p in (D.mesh.box K).rect, p.1 * (∑ a : Fin 3, ∑ b : Fin 3,
        lowGrad D R K ι (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η) p a b
          * (starRingEnd ℂ) (pairingProfile D R K
            (pairWeightOf (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η)) ι.1 p a b)).re)
      ≤ pairCross D R K (pairWeightOf (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η)) G ι.1
        + (A.blocks K).pairingStrainCost ι.1 * tailStrainSq D R K ι.1 G
        + (if ProfileLive D R K ι.1 then
            Coupling.quadForm ((Q K).gammaGram ι.1) (pairWeightOf (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η))
              / (4 * (Q K).gammaWeight ι.1) else 0) := by
  have hsplitAe := hLT K q v G H gg κ F Pg ht ζ η ι.1 ι.2
  have hwr := pairWeightOf_cellState D R K v G H Pg κ ζ η
  set x := cellState D.mesh K (R.layouts K) v G H Pg κ ζ η with hx
  set w := pairWeightOf x with hw
  have hK : IsCellBox (D.mesh.box K) := hC.mesh_valid.box_valid K
  set Qd := ((R.layouts K).layout ι.1).degCoef with hQd
  have htss : tailStrainSq D R K ι.1 G
      = ∑ a : Fin 3, ∑ b : Fin 3, (D.mesh.box K).tailNormSq Qd (fun p => gradAt D.azimuthOrder ι.1 G a b p) := rfl
  have ht0 : 0 ≤ tailStrainSq D R K ι.1 G := by
    rw [htss]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => CellCert.CellAnalysis.tailNormSq_nonneg _ hK _ _
  have hcost0 : 0 ≤ (A.blocks K).pairingStrainCost ι.1 * tailStrainSq D R K ι.1 G :=
    mul_nonneg (hC.cost_nonneg K ι.1) ht0
  by_cases hlive : ProfileLive D R K ι.1
  swap
  · rw [ite_eq_right hlive, pairCross_dead D R K w G ι.1 hlive]
    have hz : (fun p : ℝ × ℝ => p.1 * (∑ a : Fin 3, ∑ b : Fin 3,
        lowGrad D R K ι x p a b * (starRingEnd ℂ) (pairingProfile D R K w ι.1 p a b)).re)
        =ᵐ[volume.restrict (D.mesh.box K).rect] fun _ => (0 : ℝ) := by
      filter_upwards [profile_ae_zero D R K ι.1 hlive w] with p hp
      simp [hp]
    rw [integral_congr_ae hz]
    simp only [integral_zero]
    linarith
  rw [ite_eq_left hlive]
  obtain ⟨hgm, hγ, hγc, hΓ⟩ := hC.gamma_resolved K ι.1 ι.2 hL hlive
  have hΓw : ∑ a : Fin 3, ∑ b : Fin 3, (D.mesh.box K).tailNormSq Qd
        (fun p => ((CellScalars.rHat (D.mesh.box K) p : ℝ) : ℂ) * pairingProfile D R K w ι.1 p a b)
      ≤ Coupling.quadForm ((Q K).gammaGram ι.1) w := by
    rw [hwr]
    exact hΓ (pairWeight κ ζ)
  have hΓ0 : 0 ≤ Coupling.quadForm ((Q K).gammaGram ι.1) w := by
    rw [hwr]
    exact (hC.gamma_gram K ι.1 hgm).2 (pairWeight κ ζ)
  have hB : IsCellBases (D.mesh.box K) (R.layouts K).bases := by
    obtain ⟨_, _, _, _, hLy⟩ := (hC.cell_conditions.layouts_valid K).layout_valid ι.1 ι.2
    exact hLy.bases_valid
  have hg := fun a b => grad_regular D hT hK ht ι.1 a b
  have hP := fun a b => profile_regular D R hC.cell_conditions K w ι.1 a b
  have h2γ : 0 < 2 * (Q K).gammaWeight ι.1 := by linarith
  have htc : ∀ a b, IntegrableOn (fun p => p.1 * ((starRingEnd ℂ) (gradAt D.azimuthOrder ι.1 G a b p
        - (D.mesh.box K).proj Qd Qd (fun p' => gradAt D.azimuthOrder ι.1 G a b p') p)
          * pairingProfile D R K w ι.1 p a b).re) (D.mesh.box K).rect ∧
      -((D.mesh.box K).tailNormSq Qd (fun p => (CellScalars.rHat (D.mesh.box K) p : ℂ) * pairingProfile D R K w ι.1 p a b)
          / (2 * (Q K).gammaWeight ι.1)
        + (2 * (Q K).gammaWeight ι.1) * (D.mesh.box K).tailNormSq Qd (fun p => gradAt D.azimuthOrder ι.1 G a b p))
      ≤ 2 * ∫ p in (D.mesh.box K).rect, p.1 * ((starRingEnd ℂ) (gradAt D.azimuthOrder ι.1 G a b p
        - (D.mesh.box K).proj Qd Qd (fun p' => gradAt D.azimuthOrder ι.1 G a b p') p)
          * pairingProfile D R K w ι.1 p a b).re := by
    intro a b
    obtain ⟨Cc, hCc⟩ := (hP a b).2
    exact tail_cross_lower (D.mesh.box K) hK Qd (fun p => gradAt D.azimuthOrder ι.1 G a b p)
      (fun p => pairingProfile D R K w ι.1 p a b) h2γ
      (hPO (D.mesh.box K) hK _ hB Qd _ (hg a b).1 (hg a b).2.1) (hg a b).1 (hg a b).2.1 (hP a b).1 hCc
  have hlowc : ∀ a b, Continuous (fun p => lowGrad D R K ι x p a b) := by
    intro a b
    have h := lowProfile_continuous K ι x ⟨3 * a.val + b.val, by omega⟩
    convert h using 1
    funext p
    unfold lowProfile
    rw [pairVec_at_grad]
  have hlowI : IntegrableOn (fun p => ∑ a : Fin 3, ∑ b : Fin 3,
      p.1 * ((starRingEnd ℂ) (lowGrad D R K ι x p a b) * pairingProfile D R K w ι.1 p a b).re) (D.mesh.box K).rect :=
    cross_sum_integrable (D.mesh.box K) hK (fun a b p => lowGrad D R K ι x p a b)
      (fun a b p => pairingProfile D R K w ι.1 p a b) (fun a b => (hlowc a b).aestronglyMeasurable)
      (fun a b => ContinuousOn.integrableOn_compact (CellCert.CellAnalysis.rect_compact _)
        ((((CellCert.CellAnalysis.lineWeight_cont _).comp continuous_fst).mul ((hlowc a b).norm.pow 2)).continuousOn))
      (fun a b => (hP a b).1) (fun a b => (hP a b).2)
  have htailI : IntegrableOn (fun p => ∑ a : Fin 3, ∑ b : Fin 3,
      p.1 * ((starRingEnd ℂ) (gradAt D.azimuthOrder ι.1 G a b p
        - (D.mesh.box K).proj Qd Qd (fun p' => gradAt D.azimuthOrder ι.1 G a b p') p)
          * pairingProfile D R K w ι.1 p a b).re) (D.mesh.box K).rect :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (htc a b).1
  have hE : (∫ p in (D.mesh.box K).rect, p.1 * (∑ a : Fin 3, ∑ b : Fin 3,
        lowGrad D R K ι x p a b * (starRingEnd ℂ) (pairingProfile D R K w ι.1 p a b)).re)
      = ∫ p in (D.mesh.box K).rect, ∑ a : Fin 3, ∑ b : Fin 3,
        p.1 * ((starRingEnd ℂ) (lowGrad D R K ι x p a b) * pairingProfile D R K w ι.1 p a b).re := by
    congr 1
    funext p
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [re_mul_conj_eq_re_conj_mul]
  set Tt := ∑ a : Fin 3, ∑ b : Fin 3, ∫ p in (D.mesh.box K).rect,
          p.1 * ((starRingEnd ℂ) (gradAt D.azimuthOrder ι.1 G a b p
            - (D.mesh.box K).proj Qd Qd (fun p' => gradAt D.azimuthOrder ι.1 G a b p') p)
              * pairingProfile D R K w ι.1 p a b).re with hTt
  have hsplit : pairCross D R K w G ι.1
      = (∫ p in (D.mesh.box K).rect, ∑ a : Fin 3, ∑ b : Fin 3,
          p.1 * ((starRingEnd ℂ) (lowGrad D R K ι x p a b) * pairingProfile D R K w ι.1 p a b).re) + Tt := by
    have e3 : Tt = ∫ p in (D.mesh.box K).rect, ∑ a : Fin 3, ∑ b : Fin 3,
          p.1 * ((starRingEnd ℂ) (gradAt D.azimuthOrder ι.1 G a b p
            - (D.mesh.box K).proj Qd Qd (fun p' => gradAt D.azimuthOrder ι.1 G a b p') p)
              * pairingProfile D R K w ι.1 p a b).re := by
      rw [hTt, integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => (htc a b).1)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => (htc a b).1]
    rw [e3, ← integral_add hlowI htailI]
    unfold pairCross
    refine integral_congr_ae ?_
    filter_upwards [hsplitAe] with p hp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hc := congrFun hp ⟨3 * a.val + b.val, by omega⟩
    simp only [trueProfiles, Pi.add_apply, lowAt, dite_eq_left ι.2, tailProfile, lowProfile, pairVec_at_grad,
      bandProfile, gradArray, Subtype.coe_eta] at hc
    conv_lhs => rw [hc]
    rw [map_add, add_mul, Complex.add_re, mul_add]
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => (htc a b).2
  have hX : (∑ a : Fin 3, ∑ b : Fin 3, (D.mesh.box K).tailNormSq Qd
        (fun p => (CellScalars.rHat (D.mesh.box K) p : ℂ) * pairingProfile D R K w ι.1 p a b)
          / (2 * (Q K).gammaWeight ι.1))
      ≤ Coupling.quadForm ((Q K).gammaGram ι.1) w / (2 * (Q K).gammaWeight ι.1) := by
    simp only [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hΓw h2γ.le
  have hsum' : -(Coupling.quadForm ((Q K).gammaGram ι.1) w / (2 * (Q K).gammaWeight ι.1)
        + (2 * (Q K).gammaWeight ι.1) * tailStrainSq D R K ι.1 G) ≤ 2 * Tt := by
    have e1 : (∑ a : Fin 3, ∑ b : Fin 3,
        -((D.mesh.box K).tailNormSq Qd (fun p => (CellScalars.rHat (D.mesh.box K) p : ℂ) * pairingProfile D R K w ι.1 p a b)
          / (2 * (Q K).gammaWeight ι.1)
        + (2 * (Q K).gammaWeight ι.1) * (D.mesh.box K).tailNormSq Qd (fun p => gradAt D.azimuthOrder ι.1 G a b p)))
        = -((∑ a : Fin 3, ∑ b : Fin 3, (D.mesh.box K).tailNormSq Qd
          (fun p => (CellScalars.rHat (D.mesh.box K) p : ℂ) * pairingProfile D R K w ι.1 p a b)
            / (2 * (Q K).gammaWeight ι.1))
          + (2 * (Q K).gammaWeight ι.1) * tailStrainSq D R K ι.1 G) := by
      rw [htss]
      simp only [Fin.sum_univ_three]
      ring
    have e2 : (∑ a : Fin 3, ∑ b : Fin 3, 2 * ∫ p in (D.mesh.box K).rect, p.1 * ((starRingEnd ℂ)
        (gradAt D.azimuthOrder ι.1 G a b p
          - (D.mesh.box K).proj Qd Qd (fun p' => gradAt D.azimuthOrder ι.1 G a b p') p)
            * pairingProfile D R K w ι.1 p a b).re) = 2 * Tt := by
      rw [hTt]
      simp only [Fin.sum_univ_three]
      ring
    rw [e1, e2] at hsum
    linarith
  have hq : Coupling.quadForm ((Q K).gammaGram ι.1) w / (2 * (Q K).gammaWeight ι.1)
      = 2 * (Coupling.quadForm ((Q K).gammaGram ι.1) w / (4 * (Q K).gammaWeight ι.1)) := by
    field_simp
    ring
  have hct : (Q K).gammaWeight ι.1 * tailStrainSq D R K ι.1 G
      ≤ (A.blocks K).pairingStrainCost ι.1 * tailStrainSq D R K ι.1 G :=
    mul_le_mul_of_nonneg_right hγc ht0
  rw [hE]
  linarith

open Classical in
theorem other_bound (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (Q : Fin D.mesh.count → PairingData k) (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop)
    (hC : PairingConditions D R A Q S) (hT : TrueFieldRegular D)
    {K : Fin D.mesh.count} {q : Fin k → ℝ}
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {gg : ℝ → Space → Space} {κ : Fin k → ℝ}
    {F Pg : ℝ → Space → Space} (ht : IsCellTuple D K q v G H gg κ F Pg) (w : Fin k ⊕ Fin k → ℂ)
    (wr : Fin k ⊕ Fin k → ℝ) (hw : w = fun g => ((wr g : ℝ) : ℂ))
    (ι : ℤ × ℤ) (hL : ι ∈ R.pairLabels) (hr : ι ∉ D.mesh.resolved K) (hb : ι ∉ D.mesh.band K) :
    -(if ProfileLive D R K ι then ∫ p in (D.mesh.box K).rect, p.1 * ((A.blocks K).leakStrain ι * modeStrainSq D ι G p)
        else 0)
      - (if ProfileLive D R K ι then Coupling.quadForm ((Q K).gammaGram ι) w / (4 * (Q K).gammaWeight ι) else 0)
      ≤ pairCross D R K w G ι := by
  by_cases hlive : ProfileLive D R K ι
  swap
  · rw [ite_eq_right hlive, ite_eq_right hlive, pairCross_dead D R K w G ι hlive]
    norm_num
  rw [ite_eq_left hlive, ite_eq_left hlive]
  have hK : IsCellBox (D.mesh.box K) := hC.mesh_valid.box_valid K
  obtain ⟨hgm, _, hγ, hγl, hBw⟩ := hC.gamma_other K ι hL hr hb hlive
  have hΓ0 : 0 ≤ Coupling.quadForm ((Q K).gammaGram ι) w := by
    rw [hw]
    exact (hC.gamma_gram K ι hgm).2 wr
  have hB : ∫ p in (D.mesh.box K).rect, p.1 * ∑ a : Fin 3, ∑ b : Fin 3, ‖pairingProfile D R K w ι p a b‖ ^ 2
      ≤ Coupling.quadForm ((Q K).gammaGram ι) w := by
    rw [hw]
    exact hBw wr
  have hs := CellCert.CellAnalysis.rect_meas (D.mesh.box K)
  have hg := fun a b => grad_regular D hT hK ht ι a b
  have hP := fun a b => profile_regular D R hC.cell_conditions K w ι a b
  set γ := (Q K).gammaWeight ι with hγdef
  set l := (A.blocks K).leakStrain ι with hldef
  have hAI : IntegrableOn (fun p => p.1 * ∑ a : Fin 3, ∑ b : Fin 3, ‖gradAt D.azimuthOrder ι G a b p‖ ^ 2)
      (D.mesh.box K).rect := by
    have e : (fun p : ℝ × ℝ => p.1 * ∑ a : Fin 3, ∑ b : Fin 3, ‖gradAt D.azimuthOrder ι G a b p‖ ^ 2)
        = fun p => ∑ a : Fin 3, ∑ b : Fin 3, p.1 * ‖gradAt D.azimuthOrder ι G a b p‖ ^ 2 := by
      funext p; simp only [Finset.mul_sum]
    rw [e]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hg a b).2.2
  have hBI : IntegrableOn (fun p => p.1 * ∑ a : Fin 3, ∑ b : Fin 3, ‖pairingProfile D R K w ι p a b‖ ^ 2)
      (D.mesh.box K).rect := by
    have e : (fun p : ℝ × ℝ => p.1 * ∑ a : Fin 3, ∑ b : Fin 3, ‖pairingProfile D R K w ι p a b‖ ^ 2)
        = fun p => ∑ a : Fin 3, ∑ b : Fin 3, p.1 * ‖pairingProfile D R K w ι p a b‖ ^ 2 := by
      funext p; simp only [Finset.mul_sum]
    rw [e]
    refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
    obtain ⟨Cc, hCc⟩ := (hP a b).2
    refine Integrable.mono' (integrable_const ((D.mesh.box K).r₂ * (max Cc 0) ^ 2))
      (continuous_fst.aestronglyMeasurable.mul ((hP a b).1.norm.pow 2))
      (ae_restrict_of_forall_mem hs fun p hp => ?_)
    have hp1 : 0 ≤ p.1 := le_trans hK.r_order.1 hp.1.1
    have hp2 : p.1 ≤ (D.mesh.box K).r₂ := hp.1.2
    have hn : ‖pairingProfile D R K w ι p a b‖ ≤ max Cc 0 := le_max_of_le_left (hCc p hp)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp1 (sq_nonneg _))]
    exact mul_le_mul hp2 (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sq_nonneg _) (le_trans hp1 hp2)
  have hcI := cross_sum_integrable (D.mesh.box K) hK (fun a b p => gradAt D.azimuthOrder ι G a b p)
    (fun a b p => pairingProfile D R K w ι p a b) (fun a b => (hg a b).1) (fun a b => (hg a b).2.1)
    (fun a b => (hP a b).1) (fun a b => (hP a b).2)
  have h2γ : 0 < 2 * γ := by linarith
  have hpt : ∀ p ∈ (D.mesh.box K).rect,
      -γ * (p.1 * ∑ a : Fin 3, ∑ b : Fin 3, ‖gradAt D.azimuthOrder ι G a b p‖ ^ 2)
        - (1 / (4 * γ)) * (p.1 * ∑ a : Fin 3, ∑ b : Fin 3, ‖pairingProfile D R K w ι p a b‖ ^ 2)
      ≤ ∑ a : Fin 3, ∑ b : Fin 3,
        p.1 * ((starRingEnd ℂ) (gradAt D.azimuthOrder ι G a b p) * pairingProfile D R K w ι p a b).re := by
    intro p hp
    have hp1 : 0 ≤ p.1 := le_trans hK.r_order.1 hp.1.1
    have hterm : ∀ a b : Fin 3, -(((2 * γ) * (p.1 * ‖gradAt D.azimuthOrder ι G a b p‖ ^ 2)
          + p.1 * ‖pairingProfile D R K w ι p a b‖ ^ 2 / (2 * γ)) / 2)
        ≤ p.1 * ((starRingEnd ℂ) (gradAt D.azimuthOrder ι G a b p) * pairingProfile D R K w ι p a b).re := by
      intro a b
      have h1 := abs_re_conj_mul_le (gradAt D.azimuthOrder ι G a b p) (pairingProfile D R K w ι p a b)
      have h2 := two_mul_mul_le_mul_sq_add ‖gradAt D.azimuthOrder ι G a b p‖ ‖pairingProfile D R K w ι p a b‖ (2 * γ) h2γ
      have h3 := (abs_le.1 h1).1
      have h4 : p.1 * (‖gradAt D.azimuthOrder ι G a b p‖ * ‖pairingProfile D R K w ι p a b‖)
          ≤ p.1 * (((2 * γ) * ‖gradAt D.azimuthOrder ι G a b p‖ ^ 2
            + ‖pairingProfile D R K w ι p a b‖ ^ 2 / (2 * γ)) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hp1
      have h5 := mul_le_mul_of_nonneg_left h3 hp1
      calc -(((2 * γ) * (p.1 * ‖gradAt D.azimuthOrder ι G a b p‖ ^ 2)
            + p.1 * ‖pairingProfile D R K w ι p a b‖ ^ 2 / (2 * γ)) / 2)
          = -(p.1 * (((2 * γ) * ‖gradAt D.azimuthOrder ι G a b p‖ ^ 2
            + ‖pairingProfile D R K w ι p a b‖ ^ 2 / (2 * γ)) / 2)) := by ring
        _ ≤ -(p.1 * (‖gradAt D.azimuthOrder ι G a b p‖ * ‖pairingProfile D R K w ι p a b‖)) := neg_le_neg h4
        _ = p.1 * -(‖gradAt D.azimuthOrder ι G a b p‖ * ‖pairingProfile D R K w ι p a b‖) := by ring
        _ ≤ _ := h5
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hterm a b
    refine le_trans (le_of_eq ?_) hsum
    simp only [Fin.sum_univ_three]
    field_simp
    ring
  have hmono := setIntegral_mono_on ((hAI.const_mul (-γ)).sub (hBI.const_mul (1 / (4 * γ)))) hcI hs hpt
  simp only [Pi.sub_apply] at hmono
  rw [integral_sub (hAI.const_mul (-γ)) (hBI.const_mul (1 / (4 * γ))), integral_const_mul,
    integral_const_mul] at hmono
  have hleak : (∫ p in (D.mesh.box K).rect, p.1 * (l * modeStrainSq D ι G p))
      = l * ∫ p in (D.mesh.box K).rect, p.1 * ∑ a : Fin 3, ∑ b : Fin 3, ‖gradAt D.azimuthOrder ι G a b p‖ ^ 2 := by
    rw [← integral_const_mul]
    congr 1
    funext p
    unfold modeStrainSq
    ring
  have hA0 : 0 ≤ ∫ p in (D.mesh.box K).rect, p.1 * ∑ a : Fin 3, ∑ b : Fin 3, ‖gradAt D.azimuthOrder ι G a b p‖ ^ 2 :=
    setIntegral_nonneg hs fun p hp => mul_nonneg (le_trans hK.r_order.1 hp.1.1)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)
  have h1 : (1 / (4 * γ)) * (∫ p in (D.mesh.box K).rect, p.1 * ∑ a : Fin 3, ∑ b : Fin 3,
      ‖pairingProfile D R K w ι p a b‖ ^ 2) ≤ (1 / (4 * γ)) * Coupling.quadForm ((Q K).gammaGram ι) w :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have h1' : (1 / (4 * γ)) * Coupling.quadForm ((Q K).gammaGram ι) w
      = Coupling.quadForm ((Q K).gammaGram ι) w / (4 * γ) := by ring
  have h2 : γ * (∫ p in (D.mesh.box K).rect, p.1 * ∑ a : Fin 3, ∑ b : Fin 3,
      ‖gradAt D.azimuthOrder ι G a b p‖ ^ 2)
      ≤ l * ∫ p in (D.mesh.box K).rect, p.1 * ∑ a : Fin 3, ∑ b : Fin 3, ‖gradAt D.azimuthOrder ι G a b p‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hγl hA0
  rw [hleak]
  unfold pairCross
  linarith

open Classical in
/-- For fixed data, the kept pairing form is at most the pair share plus tail and leak terms. Given
`TrueFieldRegular`, `CellStatesIn`, `PairingConditions`, `LowTailSplit` and
`ProjResidualOrthogonal`, for every cell tuple the kept pairing form at the cell state plus
`bandLinear` with `pairingSource` is at most `pairShare` plus the sum over the resolved modes of
`pairingStrainCost ι * tailStrainSq ι` plus `pairingLeakAmount`. The proof writes the pair share as
a sum of cross terms `pairCross` over the pair labels: band labels give the band term, resolved
labels are bounded by `Breakdown.CertCell.Assembly.Internal.RestrictedPairing.resolved_bound`, the
others by `Breakdown.CertCell.Assembly.Internal.RestrictedPairing.other_bound`, and the condition
`kept_le` closes the sum. -/
theorem stage_cell (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (A : AssemblyEntry D R)
    (Q : Fin D.mesh.count → PairingData k) (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop)
    (hT : TrueFieldRegular D) (hS : CellStatesIn D R S) (hC : PairingConditions D R A Q S)
    (hLT : LowTailSplit D R) (hPO : ProjResidualOrthogonal) : PairingStage D R A := by
  -- Fix a cell tuple, with cell state `x` and pair weight `w`. By `kept_le` the kept pairing form
  -- at `x` is at most `pairingExact` (`hkept`).
  intro K q v G H gg κ F Pg ht ζ η
  have hK : IsCellBox (D.mesh.box K) := hC.mesh_valid.box_valid K
  have hs := CellCert.CellAnalysis.rect_meas (D.mesh.box K)
  have hSx := hS K q v G H gg κ F Pg ht ζ η
  have hwx := pairWeightOf_cellState D R K v G H Pg κ ζ η
  have hres := fun (ι : D.mesh.resolved K) (h : ι.1 ∈ R.pairLabels) =>
    resolved_bound D R A Q S hC hT hLT hPO ht ζ η ι h
  set x := cellState D.mesh K (R.layouts K) v G H Pg κ ζ η with hx
  set w := pairWeightOf x with hw
  have hd : Disjoint (D.mesh.resolved K) (D.mesh.band K) := hC.mesh_valid.band_apart K
  have hkept := hC.kept_le K x hSx
  -- Band labels: the term `bandLinear` is the sum of `pairCross` over the pair labels in the band
  -- (`hband`).
  have hband0 : bandLinear D K (A.blocks K).pairingSource x (fun ι => bandProfile D ι v G)
      = ∑ ι ∈ D.mesh.band K, (if ι ∈ R.pairLabels then pairCross D R K w G ι else 0) := by
    unfold bandLinear
    exact Finset.sum_congr rfl fun ι hι => band_term_eq D R A Q S hC K v G x hSx ι hι
  have hband : bandLinear D K (A.blocks K).pairingSource x (fun ι => bandProfile D ι v G)
      = ∑ ι ∈ R.pairLabels.filter (· ∈ D.mesh.band K), pairCross D R K w G ι := by
    rw [hband0, ← Finset.sum_filter]
    congr 1
    ext ι
    simp only [Finset.mem_filter]
    exact and_comm
  -- The pair share `pairShare` is the sum of `pairCross` over all pair labels (`share_eq`).
  have hshare : pairShare D K R.pairLabels (R.pairProfile K) κ ζ G = ∑ ι ∈ R.pairLabels, pairCross D R K w G ι := by
    rw [share_eq D R hC.cell_conditions hT hK ht ζ, ← hwx]
  -- Resolved labels: by `resolved_bound` the first sum of `pairingExact` is at most the sum of
  -- `pairCross`, tail cost and `gammaGram` term over them.
  have hresolved : (∑ ι : D.mesh.resolved K, (if ι.1 ∈ R.pairLabels then ∫ p in (D.mesh.box K).rect, p.1 *
      (∑ a : Fin 3, ∑ b : Fin 3, lowGrad D R K ι x p a b
        * (starRingEnd ℂ) (pairingProfile D R K w ι.1 p a b)).re else 0))
      ≤ ∑ ι ∈ R.pairLabels.filter (· ∈ D.mesh.resolved K), (pairCross D R K w G ι
        + (A.blocks K).pairingStrainCost ι * tailStrainSq D R K ι G
        + (if ProfileLive D R K ι then Coupling.quadForm ((Q K).gammaGram ι) w / (4 * (Q K).gammaWeight ι) else 0)) := by
    calc _ ≤ ∑ ι : D.mesh.resolved K, (if ι.1 ∈ R.pairLabels then pairCross D R K w G ι.1
            + (A.blocks K).pairingStrainCost ι.1 * tailStrainSq D R K ι.1 G
            + (if ProfileLive D R K ι.1 then
                Coupling.quadForm ((Q K).gammaGram ι.1) w / (4 * (Q K).gammaWeight ι.1) else 0) else 0) := by
          refine Finset.sum_le_sum fun ι _ => ?_
          by_cases h : ι.1 ∈ R.pairLabels
          · rw [ite_eq_left h, ite_eq_left h]
            exact hres ι h
          · rw [ite_eq_right h, ite_eq_right h]
      _ = ∑ ι ∈ D.mesh.resolved K, (if ι ∈ R.pairLabels then pairCross D R K w G ι
            + (A.blocks K).pairingStrainCost ι * tailStrainSq D R K ι G
            + (if ProfileLive D R K ι then
                Coupling.quadForm ((Q K).gammaGram ι) w / (4 * (Q K).gammaWeight ι) else 0) else 0) :=
          Finset.sum_coe_sort (D.mesh.resolved K) (fun ι => if ι ∈ R.pairLabels then pairCross D R K w G ι
            + (A.blocks K).pairingStrainCost ι * tailStrainSq D R K ι G
            + (if ProfileLive D R K ι then
                Coupling.quadForm ((Q K).gammaGram ι) w / (4 * (Q K).gammaWeight ι) else 0) else 0)
      _ = _ := by
          rw [← Finset.sum_filter]
          congr 1
          ext ι
          simp only [Finset.mem_filter]
          exact and_comm
  -- Other labels, neither resolved nor in the band: by `other_bound`, `pairCross` is at least minus
  -- the leak term minus the `gammaGram` term.
  have hother : ∑ ι ∈ R.pairLabels.filter (fun ι => ι ∉ D.mesh.resolved K ∧ ι ∉ D.mesh.band K),
      (-(if ProfileLive D R K ι then
          ∫ p in (D.mesh.box K).rect, p.1 * ((A.blocks K).leakStrain ι * modeStrainSq D ι G p) else 0)
        - (if ProfileLive D R K ι then Coupling.quadForm ((Q K).gammaGram ι) w / (4 * (Q K).gammaWeight ι) else 0))
      ≤ ∑ ι ∈ R.pairLabels.filter (fun ι => ι ∉ D.mesh.resolved K ∧ ι ∉ D.mesh.band K), pairCross D R K w G ι := by
    refine Finset.sum_le_sum fun ι hι => ?_
    obtain ⟨hL, hr, hb⟩ := Finset.mem_filter.1 hι
    exact other_bound D R A Q S hC hT ht w (pairWeight κ ζ) hwx ι hL hr hb
  -- The `gammaGram` terms of the resolved and of the other labels sum to at most the sum over
  -- `(Q K).gammaModes`, whose terms are nonnegative (`hgam`).
  have hgam0 : ∀ ι ∈ (Q K).gammaModes, 0 ≤ Coupling.quadForm ((Q K).gammaGram ι) w / (4 * (Q K).gammaWeight ι) := by
    intro ι hι
    have h0 : 0 ≤ Coupling.quadForm ((Q K).gammaGram ι) w := by
      rw [hwx]
      exact (hC.gamma_gram K ι hι).2 (pairWeight κ ζ)
    have h1 := (hC.gamma_gram K ι hι).1
    positivity
  have hgam : ∑ ι ∈ R.pairLabels.filter (· ∈ D.mesh.resolved K),
        (if ProfileLive D R K ι then Coupling.quadForm ((Q K).gammaGram ι) w / (4 * (Q K).gammaWeight ι) else 0)
      + ∑ ι ∈ R.pairLabels.filter (fun ι => ι ∉ D.mesh.resolved K ∧ ι ∉ D.mesh.band K),
        (if ProfileLive D R K ι then Coupling.quadForm ((Q K).gammaGram ι) w / (4 * (Q K).gammaWeight ι) else 0)
      ≤ ∑ ι ∈ (Q K).gammaModes, Coupling.quadForm ((Q K).gammaGram ι) w / (4 * (Q K).gammaWeight ι) := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hdis : Disjoint ((R.pairLabels.filter (· ∈ D.mesh.resolved K)).filter (ProfileLive D R K))
        ((R.pairLabels.filter (fun ι => ι ∉ D.mesh.resolved K ∧ ι ∉ D.mesh.band K)).filter (ProfileLive D R K)) := by
      rw [Finset.disjoint_left]
      intro ι h1 h2
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).2.1 (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
    rw [← Finset.sum_union hdis]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ι hι _ => hgam0 ι hι
    intro ι hι
    rcases Finset.mem_union.1 hι with h | h
    · obtain ⟨h', hlive⟩ := Finset.mem_filter.1 h
      obtain ⟨hL, hr⟩ := Finset.mem_filter.1 h'
      exact (hC.gamma_resolved K ι hr hL hlive).1
    · obtain ⟨h', hlive⟩ := Finset.mem_filter.1 h
      obtain ⟨hL, hr, hb⟩ := Finset.mem_filter.1 h'
      exact (hC.gamma_other K ι hL hr hb hlive).1
  -- The tail costs and the leak terms are nonnegative, so their sums are at most the sum over all
  -- resolved modes and `pairingLeakAmount`.
  have hcost : ∑ ι ∈ R.pairLabels.filter (· ∈ D.mesh.resolved K), (A.blocks K).pairingStrainCost ι * tailStrainSq D R K ι G
      ≤ ∑ ι ∈ D.mesh.resolved K, (A.blocks K).pairingStrainCost ι * tailStrainSq D R K ι G := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ι h => (Finset.mem_filter.1 h).2) fun ι _ _ => ?_
    exact mul_nonneg (hC.cost_nonneg K ι)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => CellCert.CellAnalysis.tailNormSq_nonneg _ hK _ _)
  have hleak : ∑ ι ∈ R.pairLabels.filter (fun ι => ι ∉ D.mesh.resolved K ∧ ι ∉ D.mesh.band K),
        (if ProfileLive D R K ι then
          ∫ p in (D.mesh.box K).rect, p.1 * ((A.blocks K).leakStrain ι * modeStrainSq D ι G p) else 0)
      ≤ pairingLeakAmount D K (A.blocks K) G := by
    rw [← Finset.sum_filter]
    unfold pairingLeakAmount
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ι _ _ => ?_
    · intro ι h
      obtain ⟨h', hlive⟩ := Finset.mem_filter.1 h
      obtain ⟨hL, hr, hb⟩ := Finset.mem_filter.1 h'
      exact (hC.gamma_other K ι hL hr hb hlive).2.1
    · exact setIntegral_nonneg hs fun p hp => mul_nonneg (le_trans hK.r_order.1 hp.1.1)
        (mul_nonneg (hC.leak_nonneg K ι) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _))
  -- Split the sum of `pairCross` over the pair labels into resolved, band and other labels
  -- (`hsplit`). With `hkept` the bounds add up to the claim.
  have hsplit := sum_eq_sum_filter_add_of_disjoint R.pairLabels (D.mesh.resolved K) (D.mesh.band K) hd (fun ι => pairCross D R K w G ι)
  unfold pairingExact at hkept
  rw [hband, hshare]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hresolved hother
  linarith

end Classes

end Breakdown.CertCell.Assembly.Internal.RestrictedPairing

namespace Breakdown.CertCell.Assembly

/-- The pairing stage follows from the low and tail split and the orthogonality of projection
residuals. From `Breakdown.CertCell.Assembly.LowTailSplitHolds` and
`Breakdown.CertCell.Assembly.ProjResidualOrthogonal` we get
`Breakdown.CertCell.Assembly.PairingStageHolds`: for regular data whose cell states lie in the class
`S`, under `PairingConditions`, the kept pairing form at the cell state plus the term `bandLinear`
with `pairingSource` is at most `pairShare` plus tail and leak terms. The proof is
`Breakdown.CertCell.Assembly.Internal.RestrictedPairing.stage_cell`, applied to the split that
`LowTailSplitHolds` gives for the data. -/
theorem pairingStageHolds_of_lowTailSplit (hLT : LowTailSplitHolds) (hPO : ProjResidualOrthogonal) :
    PairingStageHolds := by
  intro k C nE nM D R A Q S hA hT hS hC
  exact Internal.RestrictedPairing.stage_cell D R A Q S hT hS hC (hLT D R hA hT hC.cell_conditions) hPO

end Breakdown.CertCell.Assembly
