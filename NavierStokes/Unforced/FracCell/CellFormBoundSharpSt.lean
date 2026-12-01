/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.CellFormBoundSt
public import PDE.Analysis.Complex.NormSq

/-!
# The sharp form of a cell and the statement of the sharp bound

## Motivation

The bound in modes of a cell subtracts weighted squares of high coefficients. To prove it, the
squares are replaced by their dual form: a supremum over free arrays `σ`, `τ` of a penalty
that is linear in the coefficients. This module defines the penalties, the sharp form and the
statement of the sharp bound (`CellSharpBoundStatement`). It serves the analogue with
fractional dissipation, and the cell layer of the unforced chain reaches it too
(question `unforced`).

## The idea

For positive weights `h_s`, `h_a` and matrices `σ`, `Z`, the penalty
`strainPen h_s h_a σ Z = h_s symSq σ + h_a antiSq σ + 2 Re (⟨σ_sym, Z_sym⟩ + ⟨σ_anti, Z_anti⟩)`
has the minimum `-(symSq Z / h_s + antiSq Z / h_a)` over `σ`. The target `Z` at a mode `n` and
basis indices `(j, l)` is the coefficient of the field `yFolded` plus the combination of the
coefficients of the row couplings with the row multipliers `μ`. The sharp form is the sum of
the penalties over the near indices and the series over the far indices, for the strain
targets and for the velocity targets. The sharp bound asks for arrays `σ`, `τ` such that the
far series are summable and the local cell form plus the sharp form, minus the class terms of
`μ`, is at most the integral of the mode density over the rectangle plus the pin terms and the
coupling of the high part with the rows.

## Main results

Apart from the basic lemmas of its last section, the module has definitions only.

* **definition** `Breakdown.CellCert.CellAnalysis.strainPen`,
  `Breakdown.CellCert.CellAnalysis.velPen`: the penalties, for matrices and for vectors.
* **definition** `Breakdown.CellCert.CellAnalysis.CellScalars.targetStrain`,
  `Breakdown.CellCert.CellAnalysis.CellScalars.targetVelocity`: the targets
  `coef (yFolded) + ∑_a μ_a · coef (rowCouplingFolded a)` (the row part only for modes in the
  resolved set or in the band) and `coef (yVelocity) + ∑_a μ_a · coef (rowCouplingVelocity a)`.
* **definition** `Breakdown.CellCert.CellAnalysis.CellScalars.sharpStrainTerm`,
  `Breakdown.CellCert.CellAnalysis.CellScalars.sharpVelocityTerm`: the penalty of one index with
  the weights `symWeight`, `antiWeight` or `velWeight`, and zero for the indices that the low
  part covers.
* **definition** `Breakdown.CellCert.CellAnalysis.CellScalars.sharpFarTerm`,
  `Breakdown.CellCert.CellAnalysis.CellScalars.sharpForm`: the sum of the terms of one far index
  over the modes, and the whole form: the near sums plus the series of the far terms.
* **definition** `Breakdown.CellCert.CellAnalysis.CellSharpBoundStatement`: for `1 < α < 5/4`,
  form data, cell data with an axisymmetric weight, an admissible `x`, every `ζ` and every `μ`
  that vanishes outside `R.rowSet`, there are `σ`, `τ` such that three far series are summable
  and
  `localCellForm + sharpForm σ τ - ∑_a classRowWeight a · μ_a² ≤ ∫_{K.rect} r (mode density)`
  `+ pin terms + (2 / (4π)) ∑_a μ_a ⟨highCouplingField, row_a⟩`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.pen_ge`,
  `Breakdown.CellCert.CellAnalysis.vel_ge`, in the last section of the file: basic facts that
  several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.FracCell.CellFormBoundSt` and is imported by
`NavierStokes.Unforced.FracCell.CellFormBoundSharp` and
`NavierStokes.Unforced.FracCell.CellSharpBoundSt`. The definitions are used by
`NavierStokes.Unforced.FracCell.CellSharpBound`, `NavierStokes.Unforced.FracCell.SharpCore` and
`NavierStokes.Unforced.FracCell.SharpYSharpCross`, among others.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here. `CellSharpBoundStatement`
is assembled in `NavierStokes.Unforced.FracCell.CellSharpBound`
(`Breakdown.CellCert.CellAnalysis.cellSharpBound_of`). -/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

def strainPen (hs ha : ℝ) (σ Z : Fin 3 → Fin 3 → ℂ) : ℝ :=
  hs * symSq σ + ha * antiSq σ
    + 2 * (entryPairing (fun a b => (σ a b + σ b a) / 2) (fun a b => (Z a b + Z b a) / 2)
      + entryPairing (fun a b => (σ a b - σ b a) / 2) (fun a b => (Z a b - Z b a) / 2)).re

def velPen (hv : ℝ) (σ Z : Fin 3 → ℂ) : ℝ := hv * vecSq σ + 2 * (CellFormula.pairC σ Z).re

namespace CellScalars

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) {slots : ℕ} (R : CellRows N slots k)

def targetStrain (B : CellBases) (μ : Fin N → ℝ) (κ ζ : Fin k → ℝ) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (n : ℤ) (j l : ℕ) : Fin 3 → Fin 3 → ℂ := fun i q =>
  B.coef K (fun p => yFolded c K S κ ζ v G n p i q) j l
    + if n ∈ S.resolved ∪ S.band then
        ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => rowCouplingFolded c K S R a n p i q) j l
      else 0

def targetVelocity (B : CellBases) (μ : Fin N → ℝ) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (n : ℤ) (j l : ℕ) : Fin 3 → ℂ := fun i =>
  B.coef K (fun p => yVelocity c K S v G n p i) j l
    + ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => rowCouplingVelocity c K R a n p i) j l

def sharpStrainTerm (B : CellBases) (μ : Fin N → ℝ) (κ ζ : Fin k → ℝ) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (σ : ℤ → ℕ → ℕ → Fin 3 → Fin 3 → ℂ) (n : ℤ) (j l : ℕ) : ℝ :=
  if n ∉ S.resolved ∨ S.degHigh < max j l then
    strainPen (S.symWeight n j l) (S.antiWeight n j l) (σ n j l) (targetStrain c K S R B μ κ ζ v G n j l)
  else 0

def sharpVelocityTerm (B : CellBases) (μ : Fin N → ℝ) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (τ : ℤ → ℕ → ℕ → Fin 3 → ℂ) (n : ℤ) (j l : ℕ) : ℝ :=
  if S.degHigh ≤ max j l then
    velPen (S.velWeight n j l) (τ n j l) (targetVelocity c K S R B μ v G n j l)
  else 0

def sharpFarTerm (B : CellBases) (μ : Fin N → ℝ) (κ ζ : Fin k → ℝ) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (σ : ℤ → ℕ → ℕ → Fin 3 → Fin 3 → ℂ)
    (τ : ℤ → ℕ → ℕ → Fin 3 → ℂ) (jl : ℕ × ℕ) : ℝ :=
  if S.degNear < max jl.1 jl.2 then
    (∑ n ∈ R.yModes, sharpStrainTerm c K S R B μ κ ζ v G σ n jl.1 jl.2)
      + ∑ n ∈ S.resolved, sharpVelocityTerm c K S R B μ v G τ n jl.1 jl.2
  else 0

def sharpForm (B : CellBases) (μ : Fin N → ℝ) (κ ζ : Fin k → ℝ) (v : Space → Space)
    (G : Space → (Space →L[ℝ] Space)) (σ : ℤ → ℕ → ℕ → Fin 3 → Fin 3 → ℂ)
    (τ : ℤ → ℕ → ℕ → Fin 3 → ℂ) : ℝ :=
  (∑ n ∈ R.yModes, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
      sharpStrainTerm c K S R B μ κ ζ v G σ n j l)
    + (∑ n ∈ S.resolved, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
      sharpVelocityTerm c K S R B μ v G τ n j l)
    + ∑' jl : ℕ × ℕ, sharpFarTerm c K S R B μ κ ζ v G σ τ jl

end CellScalars

def CellSharpBoundStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x → ∀ ζ : Fin k → ℝ, ∀ μ : Fin N → ℝ, (∀ a ∉ R.rowSet, μ a = 0) →
      ∃ (σ : ℤ → ℕ → ℕ → Fin 3 → Fin 3 → ℂ) (τ : ℤ → ℕ → ℕ → Fin 3 → ℂ),
        Summable (CellScalars.sharpFarTerm c K S R B μ x.2.2.2.1 ζ x.1 x.2.1 σ τ) ∧
        Summable (fun jl : ℕ × ℕ =>
          if S.degNear < max jl.1 jl.2 then
            (∑ n ∈ R.yModes, if (n ∉ S.resolved ∨ S.degHigh < max jl.1 jl.2) then
              symSq (fun a b => B.coef K (fun p => CellScalars.yFolded c K S x.2.2.2.1 ζ x.1 x.2.1 n p a b) jl.1 jl.2)
                  / S.symWeight n jl.1 jl.2
                + antiSq (fun a b => B.coef K (fun p => CellScalars.yFolded c K S x.2.2.2.1 ζ x.1 x.2.1 n p a b) jl.1 jl.2)
                  / S.antiWeight n jl.1 jl.2
              else 0)
            + ∑ n ∈ S.resolved,
                vecSq (fun a => B.coef K (fun p => CellScalars.yVelocity c K S x.1 x.2.1 n p a) jl.1 jl.2)
                  / S.velWeight n jl.1 jl.2
          else 0) ∧
        Summable (fun jl : ℕ × ℕ => if S.degNear < max jl.1 jl.2 then
          (∑ n' ∈ S.resolved ∪ S.band,
            (CellScalars.sigmaWeightedPair
              (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n' p i q) jl.1 jl.2)
              (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n' p i q) jl.1 jl.2)
              (S.symWeight n' jl.1 jl.2) (S.antiWeight n' jl.1 jl.2)).re)
          + ∑ n' ∈ S.resolved,
            vecSq (fun i => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingVelocity c K R a n' p i) jl.1 jl.2)
              / S.velWeight n' jl.1 jl.2
          else 0) ∧
        CellScalars.localCellForm c K S Cl x.2.2.2.1 ζ x.1 x.2.1 x.2.2.1
            + CellScalars.sharpForm c K S R B μ x.2.2.2.1 ζ x.1 x.2.1 σ τ
            - ∑ a ∈ R.rowSet, R.classRowWeight a * μ a ^ 2
          ≤ (∫ p in K.rect, p.1 * ((∑' n : ℤ, modeLocalDensity c α x n p) + modeCoupling c x p
                + ∑ i, x.2.2.2.1 i * modeFieldPair c x.2.1 (c.modelActuatorGrad i) p))
            + (∑ i, 2 * ζ i * ∫ p in K.rect, p.1 * modeFieldPair c x.2.1 (c.modelPinField i) p)
            + 2 / (4 * Real.pi) *
                ∑ a ∈ R.rowSet, μ a * l2Pair (CellScalars.highCouplingField c K S x.1 x.2.1) (c.row a)

end CellAnalysis

end CellCert

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.CellAnalysis

section

open MeasureTheory

/-- If `0 < hv`, then for all `τ`, `Z : Fin 3 → ℂ`, `-(vecSq Z / hv) ≤ velPen hv τ Z`, where
`velPen hv τ Z = hv * vecSq τ + 2 * (CellScalars.vecPair τ Z).re`. By completing the square in
each of the three components. -/
theorem vel_ge {hv : ℝ} (hv0 : 0 < hv) (τ Z : Fin 3 → ℂ) : -(vecSq Z / hv) ≤ velPen hv τ Z := by
  have e1 := Finset.sum_nonneg fun (a : Fin 3) (_ : a ∈ Finset.univ) => sub_nonneg.2 (neg_norm_sq_div_le_add_re hv0 (τ a) (Z a))
  unfold velPen vecSq CellFormula.pairC
  simp only [Complex.re_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_div] at e1 ⊢
  linarith

/-- If `0 < hs` and `0 < ha`, then for all `σ`, `Z : Fin 3 → Fin 3 → ℂ`,
`-(symSq Z / hs + antiSq Z / ha) ≤ strainPen hs ha σ Z`. By completing the square in each entry
of the symmetric parts with weight `hs` and of the antisymmetric parts with weight `ha`. -/
theorem pen_ge {hs ha : ℝ} (hs0 : 0 < hs) (ha0 : 0 < ha) (σ Z : Fin 3 → Fin 3 → ℂ) :
    -(symSq Z / hs + antiSq Z / ha) ≤ strainPen hs ha σ Z := by
  have e1 := Finset.sum_nonneg fun (a : Fin 3) (_ : a ∈ Finset.univ) => Finset.sum_nonneg
    fun (b : Fin 3) (_ : b ∈ Finset.univ) =>
      sub_nonneg.2 (neg_norm_sq_div_le_add_re hs0 ((σ a b + σ b a) / 2) ((Z a b + Z b a) / 2))
  have e2 := Finset.sum_nonneg fun (a : Fin 3) (_ : a ∈ Finset.univ) => Finset.sum_nonneg
    fun (b : Fin 3) (_ : b ∈ Finset.univ) =>
      sub_nonneg.2 (neg_norm_sq_div_le_add_re ha0 ((σ a b - σ b a) / 2) ((Z a b - Z b a) / 2))
  unfold strainPen symSq antiSq entryPairing
  simp only [Complex.add_re, Complex.re_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_div] at e1 e2 ⊢
  linarith

end

end Breakdown.CellCert.CellAnalysis
