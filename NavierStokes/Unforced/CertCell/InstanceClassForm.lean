/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.InstancePairingPosDef
public import NavierStokes.Unforced.CertCell.TailFlipDecay
public import NavierStokes.Unforced.Cert.CoerciveSmoothEpsPointwiseProduct
public import PDE.Analysis.LinearAlgebra.Matrix
public import PDE.Analysis.MeasureTheory.Integral
public import PDE.Analysis.Scalar.Sums

/-!
# The row norm as a quadratic form in the cell moments

The cell layer needs the row norm of the right side `F` as a sum over the cells of a quadratic form
in finitely many moments of the modes of `F`. The main result is
`Breakdown.CertCell.Instance.rowsClassForm_of`: this identity, the proposition `RowsClassForm`,
follows from five instance propositions, among them `RowPairingPosDef` and `RowNormIdentity`. It
holds for `F` measurable, periodic, square integrable and commuting with the reflection `flipPoint`.
`Breakdown.CertCell.rowsClassForm_holds` supplies the five hypotheses.

## Motivation

The extended certificate measures the right side `F` of the linearized equation in a row norm:
a weighted sum of squares of the pairings of `F` with orthonormal row fields. The cell layer
needs this norm as a sum over the cells of a quadratic form in finitely many moments of the
modes of `F` on the half plane. The module proves this identity, the proposition
`RowsClassForm`, from four other instance propositions. It serves the instance part of the
cell layer (question `unforced`).

## The idea

The row fields are obtained from generator fields by the inverse square root of their Gram
matrix `G`. By the row norm identity, `c` times the squared row norm is
`∑_{a,b} τ_a (G⁻¹)_{ab} P_a P_b`, where `P_a` is the pairing of `F` with the generator `a` and
`τ` the test weights. The pairing formula gives `G` as an explicit matrix of integrals over
the cells. The moment formula gives `P_a` as an upper plus a lower moment; for a field that
commutes with the reflection `flipPoint` the two are equal, so `P_a` is `4π` times the real
part of a unimodular factor times the conjugate of one cell moment. The matrix `G` has
blocks, one for each cell `K` and each pair of labels `±ι`. In a block the system `G x = P`
has the solution `x` built from `B⁻¹ M`, with `B` the Gram matrix of the test polynomials
(`testBlockMatrix`) and `M` the vector of cell moments (`cellMoment`). Summing the blocks
gives `4π ∑_K ∑_ι τ_{K,ι} Re ⟨M, B⁻¹ M⟩`.

## Main results

* **all** `Breakdown.CertCell.Instance.rowsClassForm_of`: the proposition `RowsClassForm`
  follows from `LabelVelIntegrableOnBounded`, `GeneratorPairingMatrixFormula`,
  `RowPairingPosDef`, `GeneratorPairingMoments` and `RowNormIdentity`. The conclusion: for row
  values with `IsRowValues`, `c > 0` and a measurable, periodic, square integrable `F` with
  `F(σ, flipPoint y) = flipPoint (F(σ, y))`, the number
  `c * rowNorm (rowFieldOf) (rowWeightOf c) F ^ 2` equals `4π` times the sum over the cells `K`
  and the tested labels `ι` of `testWeight K ι * Re ⟨M, B⁻¹ M⟩`.
* **definition** `Breakdown.CertCell.Instance.LabelVelIntegrableOnBounded`: the proposition
  that for every measurable square integrable `F`, `r` times each component of the mode
  `labelVel m κ F` is integrable on every bounded measurable set of the closed half plane.
* **all** `Breakdown.CertCell.Instance.Internal.ClassForm.classForm_of_integrable`: the same
  identity for one field `F`, with the integrability of `r * labelVel` on the rectangles of
  the cells as a hypothesis.
* **all** `Breakdown.CertCell.Instance.Internal.ClassForm.pairing_eq`: for such `F`, the
  pairing of `F` with the generator field `a` is `4π` times the real part of
  `rowPartFactor` times the conjugate of the cell moment of the row `a`.
* **all** `Breakdown.CertCell.Instance.Internal.ClassForm.lowerMoment_eq_upper`: for `F` that
  commutes with `flipPoint`, the lower moment of a row equals its upper moment.
* **general lemma** `Breakdown.CertCell.Instance.Internal.ClassForm.inv_mulVec_eq`: if the explicit
  pairing matrix `testPairingMatrix` is positive definite and `P` has the form above, then
  its inverse applied to `P` is the vector `solution`.
* **general lemma** `Breakdown.CertCell.Instance.Internal.ClassForm.weighted_form_eq`: under the
  same hypotheses, `∑_{a,b} τ_a (testPairingMatrix⁻¹)_{ab} P_a P_b` is `4π` times the sum of the
  block forms.
* **definition** `Breakdown.CertCell.Instance.Internal.ClassForm.blockForm`: the number
  `testWeight K ι * Re ⟨M, B⁻¹ M⟩` of one cell and one label.

There are 37 further declarations: conjugation of an inverse matrix and of a quadratic form,
the symmetry of the modes under `ι ↦ -ι` and under the reflection, the solution vector, and
the sums over the rows of one block.

## Relations

The module uses the block description of the pairing matrix of
`NavierStokes.Unforced.CertCell.InstancePairingPosDef` (`blockEntry`, `rowVec`, `entry_eq`).
The propositions are defined in `NavierStokes.Unforced.CertCell.InstanceStatements`.
`rowsClassForm_of` is used in `NavierStokes.Unforced.CertCell.CellLayerConclusion`, where
`Breakdown.CertCell.rowsClassForm_holds` supplies the five hypotheses.

## What stays open

The five propositions are hypotheses here. Other modules of the family prove them:
`NavierStokes.Unforced.CertCell.InstanceMomentUpper`,
`NavierStokes.Unforced.CertCell.InstancePairingFormula`,
`NavierStokes.Unforced.CertCell.InstancePairingPosDef`,
`NavierStokes.Unforced.CertCell.InstanceMoments` and
`NavierStokes.Unforced.CertCell.InstanceNormIdentity`. The identity is for fields that commute
with the reflection.
-/

open PDE.Analysis

@[expose] public section

open scoped ComplexOrder
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Instance

open CellCert.CellAnalysis (CellBox IsCellBox)

namespace Internal

namespace ClassForm

open RowPairing Matrix

theorem labelVel_neg (m : ℕ) (ι : ℤ × ℤ) (F : ℝ → Space → Space) (p : ℝ × ℝ) (c : Fin 3) :
    labelVel m (-ι) F p c = starRingEnd ℂ (labelVel m ι F p c) := by
  unfold labelVel
  rw [labelHarmonic_neg]
  exact Breakdown.Coercive.Internal.SmoothPieceMuDivergence.modeVel_neg _ _ _ _ _

theorem labelHarmonic_labelFlip (m : ℕ) (ι : ℤ × ℤ) :
    ((labelHarmonic m (labelFlip ι)).1, -(labelHarmonic m (labelFlip ι)).2) = labelHarmonic m ι := by
  refine Prod.ext ?_ ?_ <;> simp [labelHarmonic, labelTime, labelAzimuth, labelFlip]
  ring

theorem labelVel_flip {F : ℝ → Space → Space} (hF : ∀ σ y, F σ (flipPoint y) = flipPoint (F σ y))
    (m : ℕ) (ι : ℤ × ℤ) (p : ℝ × ℝ) (c : Fin 3) :
    labelVel m (labelFlip ι) F (p.1, -p.2) c = (frameSign c : ℂ) * labelVel m ι F p c := by
  unfold labelVel
  rw [TailBand.Internal.FlipDecay.modeVel_flip_of _ p (ae_of_all _ fun q => hF _ _) c,
    labelHarmonic_labelFlip]

theorem frameSign_mul_conj (c : Fin 3) (z : ℂ) :
    (frameSign c : ℂ) * starRingEnd ℂ ((frameSign c : ℂ) * z) = starRingEnd ℂ z := by
  fin_cases c <;> simp [frameSign]

/-- For `F` that commutes with `flipPoint`, the lower moment of a row equals its upper moment. -/
theorem lowerMoment_eq_upper {count rowCount : ℕ} (R : RowValues count rowCount) (box : Fin count → CellBox)
    {F : ℝ → Space → Space} (hF : ∀ σ y, F σ (flipPoint y) = flipPoint (F σ y)) (m : ℕ) (a : Fin rowCount) :
    R.lowerMoment box m a F = R.upperMoment box m a F := by
  unfold RowValues.lowerMoment RowValues.upperMoment
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [labelVel_flip hF, frameSign_mul_conj]

theorem momentIntegrand_integrableOn {count rowCount : ℕ} (R : RowValues count rowCount)
    (box : Fin count → CellBox) {m : ℕ} {F : ℝ → Space → Space} (a : Fin rowCount)
    (hint : ∀ c, IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * labelVel m (R.labelOf a) F p c)
      (box (R.cellOf a)).rect) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * ∑ c : Fin 3,
      starRingEnd ℂ (labelVel m (R.labelOf a) F p c) * R.testValue box a c p) (box (R.cellOf a)).rect := by
  have e : (fun p : ℝ × ℝ => (p.1 : ℂ) * ∑ c : Fin 3,
      starRingEnd ℂ (labelVel m (R.labelOf a) F p c) * R.testValue box a c p) =
      fun p => ∑ c : Fin 3,
        starRingEnd ℂ ((p.1 : ℂ) * labelVel m (R.labelOf a) F p c) * R.testValue box a c p := by
    funext p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    ring
  rw [e]
  refine integrable_finsetSum _ fun c _ => ?_
  refine IntegrableOn.mul_continuousOn ?_ (Continuous.continuousOn ?_) (CellCert.CellAnalysis.rect_compact _)
  · exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (hint c)
  · unfold RowValues.testValue
    exact cellPoly_eval_continuous _ _

section Algebra

variable {rowCount : ℕ} (M : CellMesh) (R : RowValues M.count rowCount) (m : ℕ) (F : ℝ → Space → Space)

def momentAt (K : Fin M.count) (ι : ℤ × ℤ) (j : ℕ) : ℂ :=
  if h : j < R.testCount K ι then R.cellMoment M.box m K ι F ⟨j, h⟩ else 0

def solutionVec (K : Fin M.count) (ι : ℤ × ℤ) : Fin (R.testCount K ι) → ℂ :=
  ((2 / blockFactor ι : ℝ) : ℂ) • ((R.testBlockMatrix M.box K ι)⁻¹ *ᵥ R.cellMoment M.box m K ι F)

def solutionAt (K : Fin M.count) (ι : ℤ × ℤ) (j : ℕ) : ℂ :=
  if h : j < R.testCount K ι then solutionVec M R m F K ι ⟨j, h⟩ else 0

def solution (a : Fin rowCount) : ℝ :=
  (starRingEnd ℂ (rowPartFactor (R.realPart a)) *
    solutionAt M R m F (R.cellOf a) (R.labelOf a) (R.testOf a)).re

def blockSum (P : Fin rowCount → ℝ) (K : Fin M.count) (ι : ℤ × ℤ) : ℝ :=
  ∑ a, if R.cellOf a = K ∧ R.labelOf a = ι then
    R.testWeight (R.cellOf a) (R.labelOf a) * P a * solution M R m F a else 0

/-- The number `testWeight K ι * Re ⟨c, B⁻¹ c⟩` of one cell `K` and one label `ι`. Here
`c = R.cellMoment M.box m K ι F` is the vector of cell moments and
`B = R.testBlockMatrix M.box K ι`. -/
def blockForm (K : Fin M.count) (ι : ℤ × ℤ) : ℝ :=
  R.testWeight K ι * (star (R.cellMoment M.box m K ι F) ⬝ᵥ
    ((R.testBlockMatrix M.box K ι)⁻¹ *ᵥ R.cellMoment M.box m K ι F)).re

end Algebra

variable {rowCount : ℕ} {M : CellMesh} {R : RowValues M.count rowCount} {m : ℕ} {tauMax : ℝ}
  {F : ℝ → Space → Space}

theorem upperMoment_eq (hR : IsRowValues M R m tauMax) (a : Fin rowCount)
    (hI : IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * ∑ c : Fin 3,
      starRingEnd ℂ (labelVel m (R.labelOf a) F p c) * R.testValue M.box a c p) (M.box (R.cellOf a)).rect) :
    R.upperMoment M.box m a F = 2 * Real.pi * (rowPartFactor (R.realPart a) *
      starRingEnd ℂ (momentAt M R m F (R.cellOf a) (R.labelOf a) (R.testOf a))).re := by
  unfold RowValues.upperMoment
  rw [setIntegral_fst_mul_re_const_mul _ _ hI]
  unfold momentAt RowValues.cellMoment
  rw [dite_eq_left (hR.test_index a), ← integral_conj]
  congr 4
  funext p
  simp only [map_mul, map_sum, Complex.conj_conj, Complex.conj_ofReal, RowValues.testValue]

/-- If `GeneratorPairingMoments` holds, the pairing of `F` with the generator field of the row `a`
is `4π Re (ρ_a conj c_a)`. Here `ρ_a = rowPartFactor (R.realPart a)`, `c_a` is the cell moment
`momentAt M R m F` of the row, and the pairing is `periodPairing F (R.generatorField M.box m a)`.
The field `F` is measurable, of period one, square integrable over a period and commutes with
`flipPoint`, `R` satisfies `IsRowValues`, and `r * labelVel m ι F` is integrable on the rectangle of
every cell. -/
theorem pairing_eq (hR : IsRowValues M R m tauMax) (hmom : GeneratorPairingMoments)
    (hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) (hFp : IsTimePeriodic F)
    (hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤)
    (hflip : ∀ σ y, F σ (flipPoint y) = flipPoint (F σ y))
    (hint : ∀ K ι c, IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * labelVel m ι F p c) (M.box K).rect)
    (a : Fin rowCount) :
    periodPairing F (R.generatorField M.box m a) = 4 * Real.pi * (rowPartFactor (R.realPart a) *
      starRingEnd ℂ (momentAt M R m F (R.cellOf a) (R.labelOf a) (R.testOf a))).re := by
  rw [hmom M R m tauMax hR F hFm hFp hF2 a, lowerMoment_eq_upper R M.box hflip,
    upperMoment_eq hR a (momentIntegrand_integrableOn R M.box a fun c => hint _ _ c)]
  ring


theorem exists_row_part (hR : IsRowValues M R m tauMax) {K : Fin M.count} {ι : ℤ × ℤ} (a0 : Fin rowCount)
    (h0 : R.cellOf a0 = K ∧ R.labelOf a0 = ι) (j : ℕ) (hj : j < R.testCount K ι) (b : Bool)
    (hb : ι = -ι → b = true) :
    ∃ a, ((R.cellOf a = K ∧ R.labelOf a = ι) ∧ R.testOf a = j) ∧ R.realPart a = b := by
  obtain ⟨hK, hι⟩ := h0
  have hT : ι ∈ M.tested K := by
    rw [← hK, ← hι]
    exact hR.row_tested a0
  obtain ⟨a, ha1, ha2, ha3, ha4⟩ := hR.rows_complete K ι hT j hj b hb
  refine ⟨a, ⟨⟨ha1, ?_⟩, ha3⟩, ha4⟩
  rcases ha2 with h | h
  · exact h
  · exact (hR.rows_one_member a a0 (ha1.trans hK.symm) (by rw [h, hι])).trans hι

theorem rowVec_solution (hR : IsRowValues M R m tauMax) {K : Fin M.count} {ι : ℤ × ℤ} (a0 : Fin rowCount)
    (h0 : R.cellOf a0 = K ∧ R.labelOf a0 = ι)
    (hreal : ι = -ι → ∀ j, (solutionVec M R m F K ι j).im = 0) (j : Fin (R.testCount K ι)) :
    rowVec R (solution M R m F) K ι j = solutionVec M R m F K ι j := by
  unfold rowVec
  set s := solutionVec M R m F K ι j with hs
  have hterm : ∀ a, (if (R.cellOf a = K ∧ R.labelOf a = ι) ∧ R.testOf a = (j : ℕ) then
      (solution M R m F a : ℂ) * rowPartFactor (R.realPart a) else 0) =
      (if ((R.cellOf a = K ∧ R.labelOf a = ι) ∧ R.testOf a = (j : ℕ)) ∧ R.realPart a = true then
        ((s.re : ℝ) : ℂ) else 0) +
      (if ((R.cellOf a = K ∧ R.labelOf a = ι) ∧ R.testOf a = (j : ℕ)) ∧ R.realPart a = false then
        ((s.im : ℝ) : ℂ) * Complex.I else 0) := by
    intro a
    by_cases hc : (R.cellOf a = K ∧ R.labelOf a = ι) ∧ R.testOf a = (j : ℕ)
    · have hsa : solutionAt M R m F K ι (j : ℕ) = s := by
        unfold solutionAt
        rw [dite_eq_left j.isLt]
      cases hp : R.realPart a <;> simp [hc, hp, solution, hsa, rowPartFactor]
    · simp [hc]
  have hu : ∀ b : Bool, ∀ a a', (((R.cellOf a = K ∧ R.labelOf a = ι) ∧ R.testOf a = (j : ℕ)) ∧ R.realPart a = b) →
      (((R.cellOf a' = K ∧ R.labelOf a' = ι) ∧ R.testOf a' = (j : ℕ)) ∧ R.realPart a' = b) → a = a' :=
    fun b a a' ha ha' => hR.rows_distinct a a' (ha.1.1.1.trans ha'.1.1.1.symm) (ha.1.1.2.trans ha'.1.1.2.symm)
      (ha.1.2.trans ha'.1.2.symm) (ha.2.trans ha'.2.symm)
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib, Fintype.sum_ite_eq_ite_exists _ (hu true) _,
    Fintype.sum_ite_eq_ite_exists _ (hu false) _, ite_eq_left (exists_row_part hR a0 h0 j j.isLt true fun _ => rfl)]
  by_cases hz : ι = -ι
  · have hf : ¬ ∃ a, ((R.cellOf a = K ∧ R.labelOf a = ι) ∧ R.testOf a = (j : ℕ)) ∧ R.realPart a = false := by
      rintro ⟨a, ha, hp⟩
      have h := hR.zero_label_real a (by rw [ha.1.2]; exact hz)
      rw [hp] at h
      exact Bool.false_ne_true h
    have hsi : s.im = 0 := hreal hz j
    rw [ite_eq_right hf, add_zero]
    apply Complex.ext <;> simp [hsi]
  · rw [ite_eq_left (exists_row_part hR a0 h0 j j.isLt false fun h => absurd h hz)]
    apply Complex.ext <;> simp

theorem blockMatrix_mulVec_solution (hR : IsRowValues M R m tauMax) {K : Fin M.count} {ι : ℤ × ℤ}
    (hT : ι ∈ M.tested K) :
    R.testBlockMatrix M.box K ι *ᵥ solutionVec M R m F K ι =
      ((2 / blockFactor ι : ℝ) : ℂ) • R.cellMoment M.box m K ι F := by
  have hdet : IsUnit (R.testBlockMatrix M.box K ι).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hR.block_posDef K ι hT).isUnit
  unfold solutionVec
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

theorem sum_conj_rowVec_mul (hR : IsRowValues M R m tauMax) (x : Fin rowCount → ℝ) (K : Fin M.count)
    (ι : ℤ × ℤ) (g : ℕ → ℂ) :
    ∑ j : Fin (R.testCount K ι), starRingEnd ℂ (rowVec R x K ι j) * g j =
      ∑ a, if R.cellOf a = K ∧ R.labelOf a = ι then
        (x a : ℂ) * starRingEnd ℂ (rowPartFactor (R.realPart a)) * g (R.testOf a) else 0 := by
  simp only [rowVec, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∀ j : Fin (R.testCount K ι), starRingEnd ℂ (if (R.cellOf a = K ∧ R.labelOf a = ι) ∧
      R.testOf a = (j : ℕ) then (x a : ℂ) * rowPartFactor (R.realPart a) else 0) * g j =
      if (R.cellOf a = K ∧ R.labelOf a = ι) ∧ R.testOf a = (j : ℕ) then
        (x a : ℂ) * starRingEnd ℂ (rowPartFactor (R.realPart a)) * g (R.testOf a) else 0 := by
    intro j
    split_ifs with hc
    · rw [map_mul, Complex.conj_ofReal, hc.2]
    · simp
  rw [Finset.sum_congr rfl fun j _ => h j]
  exact sum_fin_ite_and_eq_val _ _ _ (fun hc => by rw [← hc.1, ← hc.2]; exact hR.test_index a)
    (fun _ => (x a : ℂ) * starRingEnd ℂ (rowPartFactor (R.realPart a)) * g (R.testOf a))

theorem sum_rowVec_mul (hR : IsRowValues M R m tauMax) (x : Fin rowCount → ℝ) (K : Fin M.count)
    (ι : ℤ × ℤ) (g : ℕ → ℂ) :
    ∑ j : Fin (R.testCount K ι), rowVec R x K ι j * g j =
      ∑ a, if R.cellOf a = K ∧ R.labelOf a = ι then
        (x a : ℂ) * rowPartFactor (R.realPart a) * g (R.testOf a) else 0 := by
  simp only [rowVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∀ j : Fin (R.testCount K ι), (if (R.cellOf a = K ∧ R.labelOf a = ι) ∧
      R.testOf a = (j : ℕ) then (x a : ℂ) * rowPartFactor (R.realPart a) else 0) * g j =
      if (R.cellOf a = K ∧ R.labelOf a = ι) ∧ R.testOf a = (j : ℕ) then
        (x a : ℂ) * rowPartFactor (R.realPart a) * g (R.testOf a) else 0 := by
    intro j
    split_ifs with hc
    · rw [hc.2]
    · simp
  rw [Finset.sum_congr rfl fun j _ => h j]
  exact sum_fin_ite_and_eq_val _ _ _ (fun hc => by rw [← hc.1, ← hc.2]; exact hR.test_index a)
    (fun _ => (x a : ℂ) * rowPartFactor (R.realPart a) * g (R.testOf a))

theorem pairingMatrix_mulVec (hR : IsRowValues M R m tauMax) (x : Fin rowCount → ℝ) (a : Fin rowCount) :
    (R.testPairingMatrix M.box *ᵥ x) a = 2 * Real.pi * blockFactor (R.labelOf a) *
      (rowPartFactor (R.realPart a) * ∑ j : Fin (R.testCount (R.cellOf a) (R.labelOf a)),
        starRingEnd ℂ (rowVec R x (R.cellOf a) (R.labelOf a) j) *
          blockEntry R M.box (R.cellOf a) (R.labelOf a) j (R.testOf a)).re := by
  have hs := sum_conj_rowVec_mul hR x (R.cellOf a) (R.labelOf a)
    (fun n => blockEntry R M.box (R.cellOf a) (R.labelOf a) n (R.testOf a))
  rw [hs]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : R.cellOf b = R.cellOf a ∧ R.labelOf b = R.labelOf a
  · rw [ite_eq_left hb, entry_eq hR a b hb.1 hb.2]
    rw [show rowPartFactor (R.realPart a) * ((x b : ℂ) * starRingEnd ℂ (rowPartFactor (R.realPart b)) *
        blockEntry R M.box (R.cellOf a) (R.labelOf a) (R.testOf b) (R.testOf a)) =
        (x b : ℂ) * (rowPartFactor (R.realPart a) * starRingEnd ℂ (rowPartFactor (R.realPart b)) *
        blockEntry R M.box (R.cellOf a) (R.labelOf a) (R.testOf b) (R.testOf a)) by ring,
      Complex.re_ofReal_mul]
    ring
  · have hns : ¬ R.SameBlock a b := fun h => hb ⟨h.1.symm, (sameBlock_label hR h).symm⟩
    rw [ite_eq_right hb, entry_zero hns]
    simp

theorem solutionVec_im (hR : IsRowValues M R m tauMax) {K : Fin M.count} {ι : ℤ × ℤ} (hT : ι ∈ M.tested K)
    (hz : ι = -ι) (j : Fin (R.testCount K ι)) : (solutionVec M R m F K ι j).im = 0 := by
  have hTr : ∀ i < R.testCount K ι, ∀ c p, starRingEnd ℂ ((R.testField K ι i c).eval (M.box K) p) =
      (R.testField K ι i c).eval (M.box K) p := by
    intro i hi c p
    have h := (hR.tests_conj K ι hT).2 i hi c p
    rw [← hz] at h
    conv_lhs => rw [h]
    exact Complex.conj_conj _
  have hVr : ∀ p c, starRingEnd ℂ (labelVel m ι F p c) = labelVel m ι F p c := by
    intro p c
    have h := labelVel_neg m ι F p c
    rw [← hz] at h
    exact h.symm
  have hA : ∀ i k : Fin (R.testCount K ι), starRingEnd ℂ (R.testBlockMatrix M.box K ι i k) =
      R.testBlockMatrix M.box K ι i k := by
    intro i k
    unfold RowValues.testBlockMatrix
    refine conj_setIntegral_eq _ _ fun p => ?_
    simp [map_sum, hTr i i.isLt, hTr k k.isLt]
  have hu : ∀ i : Fin (R.testCount K ι), starRingEnd ℂ (R.cellMoment M.box m K ι F i) =
      R.cellMoment M.box m K ι F i := by
    intro i
    unfold RowValues.cellMoment
    refine conj_setIntegral_eq _ _ fun p => ?_
    simp [map_sum, hTr i i.isLt, hVr]
  unfold solutionVec
  rw [Pi.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, im_inv_mulVec_eq_zero_of_real _ _ hA hu j, mul_zero]

theorem pairingMatrix_mulVec_solution (hR : IsRowValues M R m tauMax) (a : Fin rowCount) :
    (R.testPairingMatrix M.box *ᵥ solution M R m F) a = 4 * Real.pi * (rowPartFactor (R.realPart a) *
      starRingEnd ℂ (momentAt M R m F (R.cellOf a) (R.labelOf a) (R.testOf a))).re := by
  have hT := hR.row_tested a
  have ht := hR.test_index a
  have hsum : ∑ j : Fin (R.testCount (R.cellOf a) (R.labelOf a)),
      starRingEnd ℂ (rowVec R (solution M R m F) (R.cellOf a) (R.labelOf a) j) *
        blockEntry R M.box (R.cellOf a) (R.labelOf a) j (R.testOf a) =
      starRingEnd ℂ (((2 / blockFactor (R.labelOf a) : ℝ) : ℂ) *
        momentAt M R m F (R.cellOf a) (R.labelOf a) (R.testOf a)) := by
    have hv := congrFun (blockMatrix_mulVec_solution (F := F) hR hT) ⟨R.testOf a, ht⟩
    unfold momentAt
    rw [dite_eq_left ht]
    simp only [Pi.smul_apply, smul_eq_mul] at hv
    rw [← hv]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rowVec_solution hR a ⟨rfl, rfl⟩ (fun hz => solutionVec_im hR hT hz) j, testBlockMatrix_apply,
      blockEntry_conj R M.box _ _ (R.testOf a) j]
    ring
  rw [pairingMatrix_mulVec hR, hsum, map_mul, Complex.conj_ofReal]
  rw [show rowPartFactor (R.realPart a) * (((2 / blockFactor (R.labelOf a) : ℝ) : ℂ) *
      starRingEnd ℂ (momentAt M R m F (R.cellOf a) (R.labelOf a) (R.testOf a))) =
      ((2 / blockFactor (R.labelOf a) : ℝ) : ℂ) * (rowPartFactor (R.realPart a) *
      starRingEnd ℂ (momentAt M R m F (R.cellOf a) (R.labelOf a) (R.testOf a))) by ring,
    Complex.re_ofReal_mul]
  have hb := (blockFactor_pos (R.labelOf a)).ne'
  field_simp
  ring

/-- The inverse of a positive definite `R.testPairingMatrix M.box` applied to `P` is
`solution M R m F`, if `P a = 4π Re (ρ_a conj c_a)` for every row `a`. Here
`ρ_a = rowPartFactor (R.realPart a)`, `c_a` is the cell moment `momentAt M R m F` of the row `a`,
and `R` satisfies `IsRowValues`. -/
theorem inv_mulVec_eq (hR : IsRowValues M R m tauMax) (hpd : (R.testPairingMatrix M.box).PosDef)
    (P : Fin rowCount → ℝ) (hP : ∀ a, P a = 4 * Real.pi * (rowPartFactor (R.realPart a) *
      starRingEnd ℂ (momentAt M R m F (R.cellOf a) (R.labelOf a) (R.testOf a))).re) :
    (R.testPairingMatrix M.box)⁻¹ *ᵥ P = solution M R m F := by
  have hGP : R.testPairingMatrix M.box *ᵥ solution M R m F = P :=
    funext fun a => (pairingMatrix_mulVec_solution hR a).trans (hP a).symm
  have hdet : IsUnit (R.testPairingMatrix M.box).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  rw [← hGP, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

theorem blockSum_eq (hR : IsRowValues M R m tauMax) (P : Fin rowCount → ℝ)
    (hP : ∀ a, P a = 4 * Real.pi * (rowPartFactor (R.realPart a) *
      starRingEnd ℂ (momentAt M R m F (R.cellOf a) (R.labelOf a) (R.testOf a))).re)
    (K : Fin M.count) (ι : ℤ × ℤ) :
    blockSum M R m F P K ι = 4 * Real.pi * R.testWeight K ι *
      (∑ j : Fin (R.testCount K ι), rowVec R (solution M R m F) K ι j *
        starRingEnd ℂ (momentAt M R m F K ι j)).re := by
  have hs := sum_rowVec_mul hR (solution M R m F) K ι (fun n => starRingEnd ℂ (momentAt M R m F K ι n))
  rw [hs, Complex.re_sum, Finset.mul_sum]
  unfold blockSum
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hc : R.cellOf a = K ∧ R.labelOf a = ι
  · rw [ite_eq_left hc, ite_eq_left hc, hP a, hc.1, hc.2]
    rw [show (solution M R m F a : ℂ) * rowPartFactor (R.realPart a) *
        starRingEnd ℂ (momentAt M R m F K ι (R.testOf a)) = (solution M R m F a : ℂ) *
        (rowPartFactor (R.realPart a) * starRingEnd ℂ (momentAt M R m F K ι (R.testOf a))) by ring,
      Complex.re_ofReal_mul]
    ring
  · rw [ite_eq_right hc, ite_eq_right hc, Complex.zero_re, mul_zero]

theorem blockSum_of_row (hR : IsRowValues M R m tauMax) (P : Fin rowCount → ℝ)
    (hP : ∀ a, P a = 4 * Real.pi * (rowPartFactor (R.realPart a) *
      starRingEnd ℂ (momentAt M R m F (R.cellOf a) (R.labelOf a) (R.testOf a))).re)
    {K : Fin M.count} {ι : ℤ × ℤ} (a0 : Fin rowCount) (h0 : R.cellOf a0 = K ∧ R.labelOf a0 = ι) :
    blockSum M R m F P K ι = 4 * Real.pi * (2 / blockFactor ι) * blockForm M R m F K ι := by
  have hT : ι ∈ M.tested K := by
    rw [← h0.1, ← h0.2]
    exact hR.row_tested a0
  have hsum : ∑ j : Fin (R.testCount K ι), rowVec R (solution M R m F) K ι j *
      starRingEnd ℂ (momentAt M R m F K ι j) =
      star (R.cellMoment M.box m K ι F) ⬝ᵥ solutionVec M R m F K ι := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rowVec_solution hR a0 h0 (fun hz => solutionVec_im hR hT hz) j]
    unfold momentAt
    rw [dite_eq_left j.isLt]
    ring
  have hdot : star (R.cellMoment M.box m K ι F) ⬝ᵥ solutionVec M R m F K ι =
      ((2 / blockFactor ι : ℝ) : ℂ) * (star (R.cellMoment M.box m K ι F) ⬝ᵥ
        ((R.testBlockMatrix M.box K ι)⁻¹ *ᵥ R.cellMoment M.box m K ι F)) := by
    unfold solutionVec
    rw [dotProduct_smul, smul_eq_mul]
  rw [blockSum_eq hR P hP, hsum, hdot, Complex.re_ofReal_mul]
  unfold blockForm
  ring

theorem blockSum_of_empty (P : Fin rowCount → ℝ) {K : Fin M.count} {ι : ℤ × ℤ}
    (h : ¬ ∃ a, R.cellOf a = K ∧ R.labelOf a = ι) : blockSum M R m F P K ι = 0 :=
  Finset.sum_eq_zero fun a _ => ite_eq_right fun hc => h ⟨a, hc⟩

theorem blockForm_neg (hR : IsRowValues M R m tauMax) {K : Fin M.count} {ι : ℤ × ℤ} (hT : ι ∈ M.tested K) :
    blockForm M R m F K (-ι) = blockForm M R m F K ι := by
  obtain ⟨hn, hconj⟩ := hR.tests_conj K ι hT
  unfold blockForm
  rw [hR.weight_neg K ι hT]
  congr 1
  refine re_star_dotProduct_inv_mulVec_conj_cast hn _ _ _ _ (fun i k => ?_) (fun i => ?_)
  · unfold RowValues.testBlockMatrix
    rw [← integral_conj]
    congr 1
    funext p
    simp [map_sum, hconj i (hn ▸ i.isLt), hconj k (hn ▸ k.isLt)]
  · unfold RowValues.cellMoment
    rw [← integral_conj]
    congr 1
    funext p
    simp [map_sum, hconj i (hn ▸ i.isLt), labelVel_neg]

theorem blockForm_zero {K : Fin M.count} {ι : ℤ × ℤ} (h : R.testCount K ι = 0) :
    blockForm M R m F K ι = 0 := by
  unfold blockForm
  rw [star_dotProduct_inv_mulVec_fin_zero h]
  simp

theorem pair_of_row (hR : IsRowValues M R m tauMax) (P : Fin rowCount → ℝ)
    (hP : ∀ a, P a = 4 * Real.pi * (rowPartFactor (R.realPart a) *
      starRingEnd ℂ (momentAt M R m F (R.cellOf a) (R.labelOf a) (R.testOf a))).re)
    {K : Fin M.count} {ι : ℤ × ℤ} (hT : ι ∈ M.tested K) (a0 : Fin rowCount)
    (h0 : R.cellOf a0 = K ∧ R.labelOf a0 = ι) :
    blockSum M R m F P K ι + blockSum M R m F P K (-ι) =
      4 * Real.pi * (blockForm M R m F K ι + blockForm M R m F K (-ι)) := by
  rw [blockForm_neg hR hT, blockSum_of_row hR P hP a0 h0]
  by_cases hz : ι = -ι
  · rw [← hz, blockSum_of_row hR P hP a0 h0]
    simp only [blockFactor, ite_eq_left hz]
    ring
  · have hne : ¬ ∃ a, R.cellOf a = K ∧ R.labelOf a = -ι := by
      rintro ⟨a, ha⟩
      have h := hR.rows_one_member a a0 (ha.1.trans h0.1.symm) (by rw [ha.2, h0.2])
      rw [ha.2, h0.2] at h
      exact hz h.symm
    rw [blockSum_of_empty P hne]
    simp only [blockFactor, ite_eq_right hz]
    ring

/-- The block sums of a tested label `ι` and of `-ι` add up to `4π` times the two block forms. For
row values with `IsRowValues`, a vector `P` whose entry at each row `a` is `4π` times the real part
of `rowPartFactor` times the conjugate of the cell moment of `a`, and `ι` in `M.tested K`, `blockSum
P K ι + blockSum P K (-ι) = 4π (blockForm K ι + blockForm K (-ι))`. The proof splits three cases: a
row with the label `ι` exists, a row with the label `-ι` exists (both by `pair_of_row`), or `ι` has
no test, and then both sides are zero. -/
theorem pair_sum (hR : IsRowValues M R m tauMax) (P : Fin rowCount → ℝ)
    (hP : ∀ a, P a = 4 * Real.pi * (rowPartFactor (R.realPart a) *
      starRingEnd ℂ (momentAt M R m F (R.cellOf a) (R.labelOf a) (R.testOf a))).re)
    {K : Fin M.count} {ι : ℤ × ℤ} (hT : ι ∈ M.tested K) :
    blockSum M R m F P K ι + blockSum M R m F P K (-ι) =
      4 * Real.pi * (blockForm M R m F K ι + blockForm M R m F K (-ι)) := by
  by_cases h1 : ∃ a, R.cellOf a = K ∧ R.labelOf a = ι
  · obtain ⟨a0, h0⟩ := h1
    exact pair_of_row hR P hP hT a0 h0
  by_cases h2 : ∃ a, R.cellOf a = K ∧ R.labelOf a = -ι
  · obtain ⟨a0, h0⟩ := h2
    have h := pair_of_row hR P hP (hR.mesh_valid.tested_neg K ι hT) a0 h0
    rw [neg_neg] at h
    linarith
  · have hc : R.testCount K ι = 0 := by
      by_contra hne
      obtain ⟨a, ha1, ha2, -, -⟩ := hR.rows_complete K ι hT 0 (Nat.pos_of_ne_zero hne) true fun _ => rfl
      rcases ha2 with h | h
      · exact h1 ⟨a, ha1, h⟩
      · exact h2 ⟨a, ha1, h⟩
    rw [blockSum_of_empty P h1, blockSum_of_empty P h2, blockForm_neg hR hT, blockForm_zero hc]
    ring

/-- Over the tested labels of a cell, the block sums add up to `4π` times the block forms. For row
values with `IsRowValues` and `P` as in `pair_sum`, `∑ ι ∈ M.tested K, blockSum P K ι = 4π ∑ ι ∈
M.tested K, blockForm K ι`. The proof sums `pair_sum` over the tested labels and uses that `ι ↦ -ι`
maps the tested set to itself, so each side is counted twice. -/
theorem tested_sum (hR : IsRowValues M R m tauMax) (P : Fin rowCount → ℝ)
    (hP : ∀ a, P a = 4 * Real.pi * (rowPartFactor (R.realPart a) *
      starRingEnd ℂ (momentAt M R m F (R.cellOf a) (R.labelOf a) (R.testOf a))).re)
    (K : Fin M.count) :
    ∑ ι ∈ M.tested K, blockSum M R m F P K ι = 4 * Real.pi * ∑ ι ∈ M.tested K, blockForm M R m F K ι := by
  have hneg : ∀ f : ℤ × ℤ → ℝ, ∑ ι ∈ M.tested K, f (-ι) = ∑ ι ∈ M.tested K, f ι := fun f =>
    Finset.sum_nbij' (fun ι => -ι) (fun ι => -ι) (fun ι h => hR.mesh_valid.tested_neg K ι h)
      (fun ι h => hR.mesh_valid.tested_neg K ι h) (fun ι _ => neg_neg ι) (fun ι _ => neg_neg ι)
      (fun ι _ => rfl)
  have h := Finset.sum_congr rfl fun ι (hι : ι ∈ M.tested K) => pair_sum hR P hP hι
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hneg (blockSum M R m F P K),
    hneg (blockForm M R m F K)] at h
  linarith

theorem sum_by_block (hR : IsRowValues M R m tauMax) (g : Fin rowCount → ℝ) :
    ∑ a, g a = ∑ K, ∑ ι ∈ M.tested K, ∑ a, if R.cellOf a = K ∧ R.labelOf a = ι then g a else 0 := by
  have key : ∀ a, ∑ K, ∑ ι ∈ M.tested K, (if R.cellOf a = K ∧ R.labelOf a = ι then g a else 0) = g a := by
    intro a
    rw [Finset.sum_eq_single (R.cellOf a)]
    · rw [Finset.sum_eq_single_of_mem (R.labelOf a) (hR.row_tested a)]
      · rw [ite_eq_left ⟨rfl, rfl⟩]
      · intro ι _ hι
        rw [ite_eq_right fun h => hι h.2.symm]
    · intro K _ hK
      exact Finset.sum_eq_zero fun ι _ => ite_eq_right fun h => hK h.1.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc ∑ a, g a = ∑ a, ∑ K, ∑ ι ∈ M.tested K, (if R.cellOf a = K ∧ R.labelOf a = ι then g a else 0) :=
        (Finset.sum_congr rfl fun a _ => key a).symm
    _ = ∑ K, ∑ a, ∑ ι ∈ M.tested K, (if R.cellOf a = K ∧ R.labelOf a = ι then g a else 0) :=
        Finset.sum_comm
    _ = ∑ K, ∑ ι ∈ M.tested K, ∑ a, (if R.cellOf a = K ∧ R.labelOf a = ι then g a else 0) :=
        Finset.sum_congr rfl fun K _ => Finset.sum_comm

/-- The weighted form of the inverse pairing matrix at `P` is `4π` times the sum of the block forms.
If `IsRowValues` holds, `testPairingMatrix` is positive definite and `P` is as in `pair_sum`, then
`∑_{a,b} τ_a (testPairingMatrix⁻¹)_{ab} P_a P_b = 4π ∑_K ∑_{ι ∈ tested K} τ_{K,ι} Re ⟨M, B⁻¹ M⟩`,
with `M = cellMoment` and `B = testBlockMatrix`. The proof replaces `testPairingMatrix⁻¹ P` by the
vector `solution` (`inv_mulVec_eq`), groups the rows by cell and label (`sum_by_block`), and applies
`tested_sum` in each cell. -/
theorem weighted_form_eq (hR : IsRowValues M R m tauMax) (hpd : (R.testPairingMatrix M.box).PosDef)
    (P : Fin rowCount → ℝ) (hP : ∀ a, P a = 4 * Real.pi * (rowPartFactor (R.realPart a) *
      starRingEnd ℂ (momentAt M R m F (R.cellOf a) (R.labelOf a) (R.testOf a))).re) :
    ∑ a, ∑ b, R.testWeight (R.cellOf a) (R.labelOf a) * (R.testPairingMatrix M.box)⁻¹ a b * P a * P b =
      4 * Real.pi * ∑ K, ∑ ι ∈ M.tested K, R.testWeight K ι *
        (star (R.cellMoment M.box m K ι F) ⬝ᵥ
          ((R.testBlockMatrix M.box K ι)⁻¹ *ᵥ R.cellMoment M.box m K ι F)).re := by
  have hsol := inv_mulVec_eq hR hpd P hP
  have h1 : ∑ a, ∑ b, R.testWeight (R.cellOf a) (R.labelOf a) * (R.testPairingMatrix M.box)⁻¹ a b *
      P a * P b = ∑ a, R.testWeight (R.cellOf a) (R.labelOf a) * P a * solution M R m F a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hsol]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h1, sum_by_block hR, Finset.mul_sum]
  exact Finset.sum_congr rfl fun K _ => tested_sum hR P hP K

/-- The row norm is a quadratic form in the cell moments for `F` with modes integrable on the cells.
Under `GeneratorPairingMatrixFormula`, `RowPairingPosDef`, `GeneratorPairingMoments` and
`RowNormIdentity`, for row values with `IsRowValues`, `c > 0`, a measurable, periodic, square
integrable `F` that commutes with `flipPoint`, and `r * labelVel m ι F` integrable on the rectangle
of every cell, `c` times the squared row norm of `F` equals `4π ∑_K ∑_ι τ_{K,ι} Re ⟨M, B⁻¹ M⟩`. The
proof rewrites the left side by `RowNormIdentity` and the pairing matrix by
`GeneratorPairingMatrixFormula`, and applies `weighted_form_eq` to the pairings `P_a`, which
`pairing_eq` expresses by cell moments. -/
theorem classForm_of_integrable (hpair : GeneratorPairingMatrixFormula) (hpd : RowPairingPosDef)
    (hmom : GeneratorPairingMoments) (hnorm : RowNormIdentity) {c : ℝ} (hR : IsRowValues M R m tauMax)
    (hc : 0 < c) (hFm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume)
    (hFp : IsTimePeriodic F) (hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤)
    (hflip : ∀ σ y, F σ (flipPoint y) = flipPoint (F σ y))
    (hint : ∀ K ι c, IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * labelVel m ι F p c) (M.box K).rect) :
    c * rowNorm (R.rowFieldOf M.box m) (R.rowWeightOf c) F ^ 2 =
      4 * Real.pi * ∑ K, ∑ ι ∈ M.tested K, R.testWeight K ι *
        (dotProduct (star (R.cellMoment M.box m K ι F))
          (Matrix.mulVec (R.testBlockMatrix M.box K ι)⁻¹ (R.cellMoment M.box m K ι F))).re := by
  have hG := hpd M R m tauMax hR
  have hpf := hpair M R m tauMax hR
  have hG' : (R.fieldPairingMatrix M.box m).PosDef := by
    rw [hpf]
    exact hG
  rw [hnorm M R m tauMax c hR hc hG' F hFm hFp hF2, hpf]
  exact weighted_form_eq hR hG (fun a => periodPairing F (R.generatorField M.box m a))
    (fun a => pairing_eq hR hmom hFm hFp hF2 hflip hint a)

end ClassForm

end Internal

/-- The proposition that `r` times each component of a mode `labelVel m κ F` is integrable on every
bounded measurable set of the half plane `r ≥ 0`. Here `F` is any measurable field that is square
integrable over a period. -/
def LabelVelIntegrableOnBounded : Prop :=
  ∀ (F : ℝ → Space → Space), AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume →
    periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ → ∀ (m : ℕ) (κ : ℤ × ℤ) (S : Set (ℝ × ℝ)),
    MeasurableSet S → Bornology.IsBounded S → S ⊆ {p | 0 ≤ p.1} → ∀ c : Fin 3,
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * labelVel m κ F p c) S

open Internal.ClassForm Internal.RowPairing in
/-- Five instance propositions give the row norm as a quadratic form in the cell moments. If
`LabelVelIntegrableOnBounded`, `GeneratorPairingMatrixFormula`, `RowPairingPosDef`,
`GeneratorPairingMoments` and `RowNormIdentity` hold, then `RowsClassForm` holds: for row values
with `IsRowValues`, `c > 0` and a measurable, periodic, square integrable `F` that commutes with
`flipPoint`, `c * rowNorm (R.rowFieldOf M.box m) (R.rowWeightOf c) F ^ 2` equals `4π` times the sum
over the cells `K` and the tested labels `ι` of `testWeight K ι * Re ⟨M, B⁻¹ M⟩`. The proof is
`classForm_of_integrable`, where `LabelVelIntegrableOnBounded` gives the integrability of
`r * labelVel` on the rectangle of each cell. -/
theorem rowsClassForm_of (hvel : LabelVelIntegrableOnBounded) (hpair : GeneratorPairingMatrixFormula)
    (hpd : RowPairingPosDef) (hmom : GeneratorPairingMoments) (hnorm : RowNormIdentity) : RowsClassForm := by
  intro rowCount M R m tauMax c hR hc F hFm hFp hF2 hflip
  refine classForm_of_integrable hpair hpd hmom hnorm hR hc hFm hFp hF2 hflip fun K ι c' => ?_
  have hK := hR.mesh_valid.box_valid K
  exact hvel F hFm hF2 m ι _ (measurableSet_Icc.prod measurableSet_Icc) (CellCert.CellAnalysis.rect_compact _).isBounded
    (fun p hp => le_trans hK.r_order.1 hp.1.1) c'

end Instance

end CertCell

end Breakdown
