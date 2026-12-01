/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyRowParts
public import NavierStokes.Unforced.CertCell.AssemblyRowExpansionCombineAlgebra
import PDE.Analysis.Scalar.Powers
import PDE.Analysis.Scalar.Sums

/-!
# The row moment expansion from the row identity and the bounds of its five pieces

The error of the prediction of a row of a cell by the cell state and the band profiles is a sum of
five pieces with separate bounds. The main result is `Breakdown.CertCell.Assembly.rowCombine`: the
proposition `RowCombineHolds`, that the row identity, the bounds of the pieces and the two splits
imply `RowMomentExpansion`. It holds under `RowConditions` and `RowFunctionalConditions`, whose leak
budget lets the weighted inequality `Breakdown.CertCell.Coupling.LabelScale.combine_four` add the
pieces. `NavierStokes.Unforced.CertCell.CellLayerClosed` passes it to
`Breakdown.CertCell.Assembly.rowMomentExpansion_of_parts`.

## Motivation

Each row of a cell is a moment of the right side `F` against a polynomial test field. The cell
state and the band profiles predict the row; the row moment expansion bounds the error of the
prediction in a weighted norm. The error is a sum of five pieces with separate bounds. This
module combines them. It serves the cell calculus of the chain from a cell system (question
`unforced`): the row stage of the assembly of the form of one cell.

## The idea

The row identity writes `rowMoment - rowVector - tailRow` as the sum of a frequency piece, an
error piece, a long piece, a deactivated piece and an actuator piece; the deactivated piece
splits into one piece for each group. Each piece is bounded in the norm of the inverse Gram
matrix of the tests, scaled by its own cost: `freqCost`, `errorCost`, the long row cost,
`deactCost`, `actuatorCost`. The target norm is scaled by `leakWeight`. The Gram matrix is
block diagonal in the row labels and all scale factors depend only on the label. The
condition `leak_budget` says that, for each label, the ratios `leakWeight / cost` of the
pieces that can be nonzero add up to at most one. A weighted inequality for sums
(`combine_four`) then bounds the form of the sum by the sum of the forms of the scaled
pieces. The allowance split turns the allowances of the pieces into the leak, box and band
amounts of the statement, and `actuator_kappa` gives the multiplier cost.

## Main results

* **all** `Breakdown.CertCell.Assembly.rowCombine`: the proposition `RowCombineHolds`. For all
  data, under `CellStatesIn`, `RowConditions` and `RowFunctionalConditions`, the propositions
  `RowIdentity`, `FreqPieceBound`, `ErrorPieceBound`, `LongPieceBound`, `DeactSplit`,
  `DeactPieceBound`, `ActuatorPieceBound` and `AllowanceSplit` imply `RowMomentExpansion`.
* **all** `Breakdown.CertCell.Assembly.RowExpansion.Internal.rowGram_block`: the Gram matrix
  of the row tests vanishes between rows of different labels.
* **all** `Breakdown.CertCell.Assembly.RowExpansion.Internal.scaled_eq`: for an invertible
  Gram matrix and positive scale factors `c`, the inverse weighted square for
  `scaledRowGram c` is the form of the inverse Gram matrix at the vector scaled by `√c`.
* **all** `Breakdown.CertCell.Assembly.RowExpansion.Internal.freq_zero`,
  `Breakdown.CertCell.Assembly.RowExpansion.Internal.deact_zero`,
  `Breakdown.CertCell.Assembly.RowExpansion.Internal.longAllowance_zero`,
  `Breakdown.CertCell.Assembly.RowExpansion.Internal.actuator_zero`: the frequency piece
  vanishes on rows of time index zero, a group piece on rows where the group is not active,
  the long allowance when both long errors are zero, and the actuator piece on rows where the
  true and the model actuator have the same row.
* **general lemma** `Breakdown.CertCell.Assembly.RowExpansion.Internal.scale_match`: two scalings in
  a row agree with a third if the factors multiply correctly where the vector is not zero.
* **all** `Breakdown.CertCell.Assembly.RowExpansion.Internal.kappaSq_cellState`: `kappaSq` of
  a cell state is `∑ κ_l²`.

## Relations

`Breakdown.CertCell.Assembly.RowCombineHolds` and the pieces are stated in
`NavierStokes.Unforced.CertCell.AssemblyRowParts`; `RowMomentExpansion` is stated in
`NavierStokes.Unforced.CertCell.AssemblyStatements`. The weighted inequality is
`Breakdown.CertCell.Coupling.LabelScale.combine_four` of
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionCombineAlgebra`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` passes `rowCombine` to
`Breakdown.CertCell.Assembly.rowMomentExpansion_of_parts`.

## What stays open

The row identity, the five bounds and the two splits are hypotheses here; the other
`AssemblyRowExpansion` modules prove them. `RowConditions` and `RowFunctionalConditions`,
which contain the leak budget and the positivity of the costs, are conditions on the entries
of a cell system.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

namespace RowExpansion

namespace Internal

open Coupling.LabelScale

/-- The Gram matrix of the row tests vanishes between rows of different labels. -/
theorem rowGram_block {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) {V : Type}
    (K : Fin D.mesh.count) (B : CellBlocks V) : IsLabelBlock (rowGram D K B) B.rowLabel := by
  intro i j h
  simp only [rowGram, ite_eq_right h]

/-- For an invertible Gram matrix and positive scale factors `c`, the inverse weighted square for
`scaledRowGram D K B c` is a form of the inverse Gram matrix. In symbols,
`Coupling.inverseWeightedSq (scaledRowGram D K B c) y = Coupling.quadForm (rowGram D K B)⁻¹
(scaleVec (fun i => Real.sqrt (c (B.rowLabel i))) y)`. -/
theorem scaled_eq {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) {V : Type}
    (K : Fin D.mesh.count) (B : CellBlocks V) (hdet : IsUnit (rowGram D K B).det) (c : ℤ × ℤ → ℝ)
    (hpos : ∀ i, 0 < c (B.rowLabel i)) (y : Fin B.rowCount → ℂ) :
    Coupling.inverseWeightedSq (scaledRowGram D K B c) y
      = Coupling.quadForm (rowGram D K B)⁻¹ (scaleVec (fun i => Real.sqrt (c (B.rowLabel i))) y) :=
  inverseWeightedSq_scaled (rowGram_block D K B) hdet (fun i => c (B.rowLabel i))
    (fun i j h => by simp only [h]) hpos y

theorem freq_zero {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) {V : Type}
    (K : Fin D.mesh.count) (B : CellBlocks V) (P : ℝ) (v : ℝ → Space → Space) (i : Fin B.rowCount)
    (h : labelTime (B.rowLabel i) = 0) : freqPiece D K B P v i = 0 := by
  simp [freqPiece, h]

theorem deact_zero {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) {V W : Type}
    (K : Fin D.mesh.count) (B : CellBlocks V) (P : PotentialData W) (j : Fin P.groupCount)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (i : Fin B.rowCount)
    (h : j ∉ activeGroups P (B.rowLabel i)) : deactGroupPiece D K B P j v G i = 0 := by
  unfold deactGroupPiece
  apply Finset.sum_eq_zero
  intro ι' hι'
  rw [ite_eq_right]
  intro hh
  exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ι', hι', hh⟩)

theorem longAllowance_zero {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (R : CellCalculusEntry D) {V : Type} (K : Fin D.mesh.count) (B : CellBlocks V)
    (h₁ : (R.long K).errVelocity = 0) (h₂ : (R.long K).errVorticity = 0) (S : Finset (ℤ × ℤ))
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) : longAllowance D R K B S v G = 0 := by
  simp [longAllowance, h₁, h₂]

theorem actuator_zero {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) {V : Type}
    (K : Fin D.mesh.count) (B : CellBlocks V) (κ : Fin k → ℝ) (i : Fin B.rowCount)
    (h : ∀ l, actuatorRow D K (B.rowLabel i) (rowTestPoly D K B i) (D.cert.actuator l)
      = actuatorRow D K (B.rowLabel i) (rowTestPoly D K B i) (B.actuatorModel (l : ℕ))) :
    actuatorPiece D K B κ i = 0 := by
  unfold actuatorPiece
  apply Finset.sum_eq_zero
  intro l _
  rw [h l, sub_self, mul_zero]

/-- `kappaSq` of the cell state `cellState M K A v G H Pg κ ζ η` is `∑ l, κ l ^ 2`. -/
theorem kappaSq_cellState {k n : ℕ} (M : CellMesh) (K : Fin M.count) (A : CellModeLayouts) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (Pg : ℝ → Space → Space) (κ ζ : Fin k → ℝ) (η : Fin n → ℂ) :
    kappaSq (cellState M K A v G H Pg κ ζ η) = ∑ l, κ l ^ 2 := by
  unfold kappaSq cellState
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp only [Sum.elim_inr, Sum.elim_inl, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Two scalings in a row agree with a third if the factors multiply correctly where the vector is
not zero. -/
theorem scale_match {n : Type*} {a s w : n → ℝ} {y : n → ℂ} (h : ∀ i, y i ≠ 0 → a i * s i = w i) :
    scaleVec a (scaleVec s y) = scaleVec w y := by
  funext i
  simp only [scaleVec]
  by_cases hy : y i = 0
  · simp [hy]
  · rw [← mul_assoc, ← Complex.ofReal_mul, h i hy]

end Internal

end RowExpansion

open RowExpansion.Internal Coupling.LabelScale in
/-- The row identity and the bounds of its pieces give the row moment expansion (`RowCombineHolds`).
For all data with `CellStatesIn`, `RowConditions` and `RowFunctionalConditions`, the propositions
`RowIdentity`, `FreqPieceBound`, `ErrorPieceBound`, `LongPieceBound`, `DeactSplit`,
`DeactPieceBound`, `ActuatorPieceBound` and `AllowanceSplit` imply `RowMomentExpansion`. The proof
rewrites the row error as the sum of the pieces, scales each piece by the square root of its cost,
and adds the forms of the inverse Gram matrix with `combine_four`, where the condition `leak_budget`
bounds the sum of the ratios `leakWeight / cost` by one, and `AllowanceSplit` with `actuator_kappa`
turns the allowances into the amounts of the statement. -/
theorem rowCombine : RowCombineHolds := by
  classical
  intro k C nE nM D R A P states hstates hC hF hI hFr hEr hLo hDs hDe hAc hAl K q v G H g κ F Pg ht ζ η
  -- The row identity `hI` writes the row error as the sum of the frequency, error, long,
  -- deactivated and actuator pieces.
  rw [hI K q v G H g κ F Pg ht ζ η]
  have hFb := hFr K q v G H g κ F Pg ht
  have hEb := hEr K q v G H g κ F Pg ht
  have hLb := hLo K q v G H g κ F Pg ht
  have hDb := hDe K q v G H g κ F Pg ht
  have hA := hAl K q v G H g κ F Pg ht
  have hAb := hAc K q v G H g κ F Pg ht
  have hbud := hF.leak_budget K
  set B := A.blocks K with hB
  set lab := B.rowLabel with hlab_def
  -- The Gram matrix `rowGram D K B` is positive definite and block diagonal in the row labels, and
  -- so is its inverse (`hMpd`, `hMb`).
  have hGpd : (rowGram D K B).PosDef := hC.gram_pos K
  have hdet : IsUnit (rowGram D K B).det := (Matrix.isUnit_iff_isUnit_det _).mp hGpd.isUnit
  have hMpd := hGpd.inv
  have hMb : IsLabelBlock (rowGram D K B)⁻¹ lab := inv_block (rowGram_block D K B) hdet
  obtain ⟨hcE, hcD, hcLl, hcLh, hcF⟩ := hF.costs_pos K
  obtain ⟨hcA, hAe⟩ := hF.actuator_pos K
  have hlab : ∀ i, lab i ∈ D.mesh.tested K := hC.label_tested K
  have hw : ∀ i, 0 < B.leakWeight (lab i) := fun i => hC.leak_weight_pos K _ (hlab i)
  have hcL : ∀ ι, 0 < longRowCost D R K B ι := by
    intro ι
    unfold longRowCost
    split_ifs
    · exact hcLl
    · exact hcLh
  have hcFi : ∀ i, 0 < B.freqCost (lab i) := fun i => hcF _ (hlab i)
  -- Names for the five pieces. The deactivated piece is the sum of the group pieces `d j`
  -- (`hsplit`).
  set f := freqPiece D K B (D.cert.period q) v with hf
  set e := errorPiece D R K B (P.potential K) v G with he
  set l := longPiece D R K B (P.potential K) v G with hl
  set d : Fin (P.potential K).groupCount → Fin B.rowCount → ℂ :=
    fun j => deactGroupPiece D K B (P.potential K) j v G with hd
  set act := actuatorPiece D K B κ with hact
  have hsplit : deactPiece D K B (P.potential K).harmonicLabels v G = ∑ j, d j := by
    funext i
    rw [Finset.sum_apply]
    exact hDs K q v G H g κ F Pg ht i
  -- The `leakGram` term and the left sides of the piece bounds (`qF` to `qD`) are written with the
  -- form of `(rowGram D K B)⁻¹` at scaled vectors.
  rw [hsplit, show leakGram D K B = scaledRowGram D K B B.leakWeight from rfl, scaled_eq D K B hdet _ hw]
  have qF : Coupling.quadForm (rowGram D K B)⁻¹ (scaleVec (fun i => Real.sqrt (B.freqCost (lab i))) f)
      = Coupling.inverseWeightedSq (scaledRowGram D K B B.freqCost) f := (scaled_eq D K B hdet _ hcFi f).symm
  have qE : Coupling.quadForm (rowGram D K B)⁻¹ (scaleVec (fun _ => Real.sqrt B.errorCost) e)
      = Coupling.inverseWeightedSq (scaledRowGram D K B (fun _ => B.errorCost)) e :=
    (scaled_eq D K B hdet (fun _ => B.errorCost) (fun _ => hcE) e).symm
  have qL : Coupling.quadForm (rowGram D K B)⁻¹ (scaleVec (fun i => Real.sqrt (longRowCost D R K B (lab i))) l)
      = Coupling.inverseWeightedSq (scaledRowGram D K B (longRowCost D R K B)) l :=
    (scaled_eq D K B hdet _ (fun i => hcL _) l).symm
  have qA : Coupling.quadForm (rowGram D K B)⁻¹ (scaleVec (fun _ => Real.sqrt B.actuatorCost) act)
      = Coupling.inverseWeightedSq (scaledRowGram D K B (fun _ => B.actuatorCost)) act :=
    (scaled_eq D K B hdet (fun _ => B.actuatorCost) (fun _ => hcA) act).symm
  have qD : ∑ j, Coupling.quadForm (rowGram D K B)⁻¹ (scaleVec (fun _ => Real.sqrt B.deactCost) (d j))
      = B.deactCost * ∑ j, Coupling.inverseWeightedSq (rowGram D K B) (d j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [quad_scale_const _ hcD.le]
    rfl
  -- The long piece `l` is zero when both long errors are zero: its allowance is then zero and
  -- `(rowGram D K B)⁻¹` is positive definite.
  have hlong : ¬ ((R.long K).errVelocity = 0 ∧ (R.long K).errVorticity = 0) ∨ l = 0 := by
    by_cases hz : (R.long K).errVelocity = 0 ∧ (R.long K).errVorticity = 0
    · right
      have h0 : Coupling.quadForm (rowGram D K B)⁻¹
          (scaleVec (fun i => Real.sqrt (longRowCost D R K B (lab i))) l) ≤ 0 := by
        rw [qL]
        have := hLb
        simp only [longAllowance_zero D R K B hz.1 hz.2, add_zero] at this
        exact this
      have hz0 := eq_zero_of_quad_nonpos hMpd h0
      funext i
      have hi := congrFun hz0 i
      simp only [scaleVec, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at hi
      rcases hi with hi | hi
      · exact absurd hi (Real.sqrt_pos.mpr (hcL _)).ne'
      · exact hi
    · left
      exact hz
  -- The factors `aF`, `aE`, `aL`, `aD`, `aA` of the pieces: the square root of the leak weight over
  -- the cost, or zero on rows where the piece vanishes.
  let aF : Fin B.rowCount → ℝ := fun i =>
    if labelTime (lab i) = 0 then 0 else Real.sqrt (B.leakWeight (lab i) / B.freqCost (lab i))
  let aE : Fin B.rowCount → ℝ := fun i => Real.sqrt (B.leakWeight (lab i) / B.errorCost)
  let aL : Fin B.rowCount → ℝ := fun i =>
    if (R.long K).errVelocity = 0 ∧ (R.long K).errVorticity = 0 then 0
    else Real.sqrt (B.leakWeight (lab i) / longRowCost D R K B (lab i))
  let aD : Fin (P.potential K).groupCount → Fin B.rowCount → ℝ := fun j i =>
    if j ∈ activeGroups (P.potential K) (lab i) then Real.sqrt (B.leakWeight (lab i) / B.deactCost) else 0
  let aA : Fin B.rowCount → ℝ := fun i =>
    if lab i ∈ B.actuatorRows then Real.sqrt (B.leakWeight (lab i) / B.actuatorCost) else 0
  have cA : IsLabelConst lab aA := by
    intro i j h
    simp only [aA, h]
  have cF : IsLabelConst lab aF := by
    intro i j h
    simp only [aF, h]
  have cE : IsLabelConst lab aE := by
    intro i j h
    simp only [aE, h]
  have cL : IsLabelConst lab aL := by
    intro i j h
    simp only [aL, h]
  have cD : ∀ j, IsLabelConst lab (aD j) := by
    intro j i i' h
    simp only [aD, h]
  have cX : ∀ X : Option (Fin (P.potential K).groupCount), IsLabelConst lab (X.elim aA aD) := by
    intro X
    rcases X with _ | j
    · exact cA
    · exact cD j
  -- For each row the squares of the factors add up to at most one. This is the leak budget `hbud`
  -- at the label of the row.
  have hsum : ∀ i, aF i ^ 2 + aE i ^ 2 + aL i ^ 2
      + ∑ X : Option (Fin (P.potential K).groupCount), (X.elim aA aD) i ^ 2 ≤ 1 := by
    intro i
    have hW := (hw i).le
    have sF : aF i ^ 2 = if labelTime (lab i) = 0 then 0 else B.leakWeight (lab i) / B.freqCost (lab i) := by
      simp only [aF]
      split_ifs
      · ring
      · exact Real.sq_sqrt (div_nonneg hW (hcFi i).le)
    have sE : aE i ^ 2 = B.leakWeight (lab i) / B.errorCost := Real.sq_sqrt (div_nonneg hW hcE.le)
    have sL : aL i ^ 2 = if (R.long K).errVelocity = 0 ∧ (R.long K).errVorticity = 0 then 0
        else B.leakWeight (lab i) / longRowCost D R K B (lab i) := by
      simp only [aL]
      split_ifs
      · ring
      · exact Real.sq_sqrt (div_nonneg hW (hcL _).le)
    have sD : ∑ j, aD j i ^ 2 = ((activeGroups (P.potential K) (lab i)).card : ℝ)
        * (B.leakWeight (lab i) / B.deactCost) :=
      sum_sq_ite_mem _ (div_nonneg hW hcD.le)
    have sA : aA i ^ 2 = if lab i ∈ B.actuatorRows then B.leakWeight (lab i) / B.actuatorCost else 0 := by
      simp only [aA]
      split_ifs
      · exact Real.sq_sqrt (div_nonneg hW hcA.le)
      · ring
    have hb := hbud (lab i) (hlab i)
    unfold longRowTerm at hb
    rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [sF, sE, sL, sA, sD]
    split_ifs at hb ⊢ <;> (convert hb using 1; ring)
  -- By `combine_four` the form at the sum of the pieces, scaled by cost and factor, is at most the
  -- sum of the forms at the cost-scaled pieces.
  have hcomb := combine_four hMb hMpd.posSemidef aF aE aL (fun X : Option (Fin (P.potential K).groupCount) => X.elim aA aD) cF cE cL cX hsum
    (scaleVec (fun i => Real.sqrt (B.freqCost (lab i))) f) (scaleVec (fun _ => Real.sqrt B.errorCost) e)
    (scaleVec (fun i => Real.sqrt (longRowCost D R K B (lab i))) l)
    (fun X : Option (Fin (P.potential K).groupCount) => X.elim (scaleVec (fun _ => Real.sqrt B.actuatorCost) act)
      (fun j => scaleVec (fun _ => Real.sqrt B.deactCost) (d j)))
  simp only [Fintype.sum_option, Option.elim] at hcomb
  -- Where a piece is not zero, its factor times the square root of its cost is the square root of
  -- the leak weight (`scale_match`).
  have mF : scaleVec aF (scaleVec (fun i => Real.sqrt (B.freqCost (lab i))) f)
      = scaleVec (fun i => Real.sqrt (B.leakWeight (lab i))) f := by
    apply scale_match
    intro i hi
    have ht0 : labelTime (lab i) ≠ 0 := fun h0 => hi (freq_zero D K B _ v i h0)
    simp only [aF, ite_eq_right ht0]
    exact sqrt_div_mul_sqrt (hw i).le (hcFi i)
  have mE : scaleVec aE (scaleVec (fun _ => Real.sqrt B.errorCost) e)
      = scaleVec (fun i => Real.sqrt (B.leakWeight (lab i))) e := by
    apply scale_match
    intro i _
    exact sqrt_div_mul_sqrt (hw i).le hcE
  have mL : scaleVec aL (scaleVec (fun i => Real.sqrt (longRowCost D R K B (lab i))) l)
      = scaleVec (fun i => Real.sqrt (B.leakWeight (lab i))) l := by
    apply scale_match
    intro i hi
    rcases hlong with hz | hz
    · simp only [aL, ite_eq_right hz]
      exact sqrt_div_mul_sqrt (hw i).le (hcL _)
    · exact absurd (congrFun hz i) hi
  have mA : scaleVec aA (scaleVec (fun _ => Real.sqrt B.actuatorCost) act)
      = scaleVec (fun i => Real.sqrt (B.leakWeight (lab i))) act := by
    apply scale_match
    intro i hi
    have hr : lab i ∈ B.actuatorRows := by
      by_contra hn
      exact hi (actuator_zero D K B κ i (hF.actuator_off_rows K i hn))
    simp only [aA, ite_eq_left hr]
    exact sqrt_div_mul_sqrt (hw i).le hcA
  have mD : ∀ j, scaleVec (aD j) (scaleVec (fun _ => Real.sqrt B.deactCost) (d j))
      = scaleVec (fun i => Real.sqrt (B.leakWeight (lab i))) (d j) := by
    intro j
    apply scale_match
    intro i hi
    have hj : j ∈ activeGroups (P.potential K) (lab i) := by
      by_contra hn
      exact hi (deact_zero D K B (P.potential K) j v G i hn)
    simp only [aD, ite_eq_left hj]
    exact sqrt_div_mul_sqrt (hw i).le hcD
  rw [mF, mE, mL, mA] at hcomb
  simp only [mD] at hcomb
  have hvec : scaleVec (fun i => Real.sqrt (B.leakWeight (lab i))) (f + e + l + ∑ j, d j + act)
      = scaleVec (fun i => Real.sqrt (B.leakWeight (lab i))) f + scaleVec (fun i => Real.sqrt (B.leakWeight (lab i))) e
        + scaleVec (fun i => Real.sqrt (B.leakWeight (lab i))) l
        + (scaleVec (fun i => Real.sqrt (B.leakWeight (lab i))) act
          + ∑ j, scaleVec (fun i => Real.sqrt (B.leakWeight (lab i))) (d j)) := by
    rw [scaleVec_add, scaleVec_add, scaleVec_add, scaleVec_add, scaleVec_sum]
    abel
  rw [hvec]
  rw [qF, qE, qL, qA, qD] at hcomb
  -- The piece bounds, the three parts of the allowance split `hA` and `actuator_kappa` add up to
  -- the statement.
  have hks : kappaSq (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η) = ∑ l, κ l ^ 2 :=
    kappaSq_cellState _ _ _ _ _ _ _ _ _ _
  have hk0 : 0 ≤ ∑ l, κ l ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hkap : B.actuatorCost * B.actuatorErr * ∑ l, κ l ^ 2 ≤ B.rowKappaCost * ∑ l, κ l ^ 2 :=
    mul_le_mul_of_nonneg_right (hF.actuator_kappa K) hk0
  rw [hks]
  linarith [hA.1, hA.2.1, hA.2.2]

end Assembly

end CertCell

end Breakdown
