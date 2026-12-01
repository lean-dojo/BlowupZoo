/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstanceStatements
public import NavierStokes.Unforced.CertCell.InstanceOrthonormal
public import NavierStokes.Unforced.CertCell.InstancePairingFormula
import PDE.Analysis.LinearAlgebra.Matrix

/-!
# The row norm in terms of the pairings with the generators

The row fields are the generator fields made orthonormal by the inverse square root of their Gram
matrix `G`. `Breakdown.CertCell.Instance.rowNormIdentity` shows that `GeneratorPairingMatrixFormula`
implies `RowNormIdentity`, which writes `c` times the squared row norm of `F` as
`∑_{a,b} τ_a (G⁻¹)_{ab} P_a P_b`, with the test weights `τ_a` and the pairings `P_a` of `F` with the
generators. The identity is for row values with `IsRowValues`, `c > 0`, a positive definite `G` and
a measurable, periodic `F` that is square integrable over a period.
`NavierStokes.Unforced.CertCell.CellLayerConclusion` uses it.

## Motivation

The row fields are the generator fields made orthonormal by the inverse square root of their
Gram matrix `G`. The row norm of `F` is defined with the row fields. To compute it, one wants
a formula with the pairings `P_a` of `F` with the generators and the inverse of `G` only.
The module proves this formula, the proposition `RowNormIdentity`. It serves the instance
part of the cell layer (question `unforced`).

## The idea

Let `N = G^{-1/2}`, defined by the functional calculus of the symmetric matrix `G`. The
pairing of `F` with the row field `a` is `(N P)_a`, by linearity of the pairing. So `c`
times the squared row norm, with the weights `τ_a / c`, is `∑_a τ_a (N P)_a²`. The weights
`τ_a` depend only on the cell and the label of the row, up to the sign of the label, and the
entry `G_{ab}` vanishes unless `a` and `b` are in the same block. So `G` commutes with the
diagonal matrix of the weights, and so does `N`. With `N N = G⁻¹` this gives
`∑_a τ_a (N P)_a² = ∑_{a,b} τ_a (G⁻¹)_{ab} P_a P_b`.

## Main results

* **all** `Breakdown.CertCell.Instance.rowNormIdentity`: `GeneratorPairingMatrixFormula`
  implies `RowNormIdentity`. The conclusion: for row values with `IsRowValues`, `c > 0`, a
  positive definite Gram matrix `fieldPairingMatrix`, and a measurable, periodic `F` that is
  square integrable over a period,
  `c * rowNorm (rowFieldOf) (rowWeightOf c) F ^ 2 = ∑_{a,b} τ_a (G⁻¹)_{ab} P_a P_b`.
* **all** `Breakdown.CertCell.Instance.Internal.RowNormIdentity.weight_eq_of_entry`: given the
  pairing formula, if the entry `(a, b)` of the Gram matrix is not zero, then the rows `a`
  and `b` have the same test weight.
* **general lemma**
  `Breakdown.CertCell.Instance.Internal.RowNormIdentity.pairing_combination_right`: the pairing of
  `F` with a finite combination of fields is the combination of the pairings, if each inner product
  is integrable.
* **all** `Breakdown.CertCell.Instance.Internal.RowNormIdentity.generator_square_finite`: a
  generator field is square integrable over a period.

There are 3 further lemmas, on continuity of the frame and measurability of the generator.

## Relations

The module uses `PDE.Analysis.posDef_cfc_inv_sqrt_mul_mul_transpose` of
`PDE.Analysis.LinearAlgebra.Matrix` and the shape of the generators from
`NavierStokes.Unforced.CertCell.InstancePairingFormula`. The theorem is used in
`NavierStokes.Unforced.CertCell.CellLayerConclusion`, in the field `norm_identity` of
`Breakdown.CertCell.instanceParts_holds` and in `Breakdown.CertCell.rowsClassForm_holds`.

The module uses the shared lemmas `PDE.Analysis.sum_mul_sq_cfc_inv_sqrt_eq` and
`PDE.Analysis.cfc_inv_sqrt_mul_self_eq_inv` of `PDE.Analysis.LinearAlgebra.Matrix`.

## What stays open

The pairing formula is a hypothesis; `NavierStokes.Unforced.CertCell.InstancePairingFormula`
proves it. Positive definiteness of the Gram matrix is a hypothesis of the identity;
`NavierStokes.Unforced.CertCell.InstancePairingPosDef` supplies it.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CertCell.Instance

open Breakdown Breakdown.CertCell
open Breakdown.CellCert.CellAnalysis (CellBox radialUnit angularUnit axialUnit)

namespace Internal.RowNormIdentity

open Internal.PairingFormula Internal.RowOrthonormal Coercive.Internal.PassageLimit

variable {rowCount : ℕ}

/-- A generator field is square integrable over a period. -/
theorem generator_square_finite (M : CellMesh) (R : RowValues M.count rowCount) (m : ℕ) (a : Fin rowCount) :
    periodLIntegral (fun σ y => ‖R.generatorField M.box m a σ y‖ ^ 2) < ⊤ := by
  have hA : GenShape M R m a := fun σ y => generatorField_eq M R m a σ y
  have hi := integrable_pairing hA hA
  have hm := generator_measurable M R m a
  have hfm : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal
      (inner ℝ (R.generatorField M.box m a z.1 z.2) (R.generatorField M.box m a z.1 z.2)))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) :=
    (hm.inner hm).ennreal_ofReal.aemeasurable
  have e : periodLIntegral (fun σ y => ‖R.generatorField M.box m a σ y‖ ^ 2) =
      ∫⁻ z, ENNReal.ofReal
        (inner ℝ (R.generatorField M.box m a z.1 z.2) (R.generatorField M.box m a z.1 z.2))
        ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
    rw [lintegral_prod _ hfm]
    unfold periodLIntegral
    simp only [real_inner_self_eq_norm_sq]
  rw [e]
  exact hi.lintegral_lt_top

/-- The pairing of `F` with a finite combination of fields is the combination of the pairings, if
each inner product is integrable. -/
theorem pairing_combination_right {ι : Type*} [Fintype ι] (F : ℝ → Space → Space) (s : ι → ℝ)
    (g : ι → ℝ → Space → Space)
    (hint : ∀ i, Integrable (fun z : ℝ × Space => inner ℝ (F z.1 z.2) (g i z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume)) :
    periodPairing F (fun σ y => ∑ i, s i • g i σ y) = ∑ i, s i * periodPairing F (g i) := by
  have hpt : ∀ z : ℝ × Space, inner ℝ (F z.1 z.2) (∑ i, s i • g i z.1 z.2) =
      ∑ i, s i * inner ℝ (F z.1 z.2) (g i z.1 z.2) := by
    intro z
    rw [inner_sum]
    simp only [real_inner_smul_right]
  have hI : Integrable (fun z : ℝ × Space => ∑ i, s i * inner ℝ (F z.1 z.2) (g i z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) :=
    integrable_finsetSum _ fun i _ => (hint i).const_mul _
  rw [periodPairing_eq_integral (A := F) (B := fun σ y => ∑ i, s i • g i σ y)
      (hI.congr (ae_of_all _ fun z => (hpt z).symm)),
    integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ fun i _ => (hint i).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, periodPairing_eq_integral (hint i)]

/-- If `GeneratorPairingMatrixFormula` holds and the entry `(a, b)` of the Gram matrix is not zero,
the rows `a` and `b` have the same test weight. Here the Gram matrix is
`R.fieldPairingMatrix M.box m` for row values `R` with `IsRowValues M R m tauMax`, and the test
weight of a row `a` is `R.testWeight (R.cellOf a) (R.labelOf a)`. `GeneratorPairingMatrixFormula`
says that this Gram matrix equals `R.testPairingMatrix M.box`. -/
theorem weight_eq_of_entry (hpair : GeneratorPairingMatrixFormula) {M : CellMesh} {R : RowValues M.count rowCount}
    {m : ℕ} {tauMax : ℝ} (hR : IsRowValues M R m tauMax) {a b : Fin rowCount}
    (h : R.fieldPairingMatrix M.box m a b ≠ 0) :
    R.testWeight (R.cellOf a) (R.labelOf a) = R.testWeight (R.cellOf b) (R.labelOf b) := by
  rw [hpair M R m tauMax hR] at h
  by_cases hs : R.SameBlock a b
  · obtain ⟨hc, hl | hl⟩ := hs
    · rw [hc, hl]
    · rw [hc, hl, hR.weight_neg _ _ (hR.row_tested b)]
  · exfalso
    apply h
    simp [RowValues.testPairingMatrix, hs]

end Internal.RowNormIdentity

open Internal.RowNormIdentity Coercive.Internal.PassageLimit

/-- `GeneratorPairingMatrixFormula` implies `RowNormIdentity`. The conclusion: for row values with
`IsRowValues`, `c > 0`, a positive definite Gram matrix `G = fieldPairingMatrix`, and a measurable,
periodic `F` that is square integrable over a period, `c * rowNorm (rowFieldOf) (rowWeightOf c) F ^
2 = ∑_{a,b} τ_a (G⁻¹)_{ab} P_a P_b`. Here `τ_a` is the test weight of the row `a` and `P_a` the
pairing of `F` with its generator, and `GeneratorPairingMatrixFormula` says that `G` equals
`testPairingMatrix`. -/
theorem rowNormIdentity (hpair : GeneratorPairingMatrixFormula) : RowNormIdentity := by
  intro rowCount M R m tauMax c hR hc hG F hF hper hF2
  have hint : ∀ b, Integrable
      (fun z : ℝ × Space => inner ℝ (F z.1 z.2) (R.generatorField M.box m b z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := fun b =>
    integrable_inner_prod hF (generator_measurable M R m b).aestronglyMeasurable hF2
      (generator_square_finite M R m b)
  have hrow : ∀ a, periodPairing F (R.rowFieldOf M.box m a) =
      ∑ b, R.mix M.box m a b * periodPairing F (R.generatorField M.box m b) := fun a =>
    pairing_combination_right F (R.mix M.box m a) (R.generatorField M.box m) hint
  have hmix : R.mix M.box m = hG.isHermitian.cfc (fun x => (Real.sqrt x)⁻¹) := by
    unfold RowValues.mix
    rw [dite_eq_left hG.isHermitian]
  have hcomm : R.fieldPairingMatrix M.box m * Matrix.diagonal (fun a => R.testWeight (R.cellOf a) (R.labelOf a)) =
      Matrix.diagonal (fun a => R.testWeight (R.cellOf a) (R.labelOf a)) * R.fieldPairingMatrix M.box m := by
    ext a b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : R.fieldPairingMatrix M.box m a b = 0
    · rw [h, mul_zero, zero_mul]
    · rw [weight_eq_of_entry hpair hR h, mul_comm]
  have key := sum_mul_sq_cfc_inv_sqrt_eq (R.fieldPairingMatrix M.box m) hG
    (fun a => R.testWeight (R.cellOf a) (R.labelOf a)) hcomm
    (fun b => periodPairing F (R.generatorField M.box m b))
  have hnn : 0 ≤ ∑ a, R.rowWeightOf c a * periodPairing F (R.rowFieldOf M.box m a) ^ 2 :=
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (div_nonneg (hR.weight_pos _ _ (hR.row_tested a)).le hc.le) (sq_nonneg _)
  unfold rowNorm
  rw [Real.sq_sqrt hnn, Finset.mul_sum]
  rw [← key]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hrow a, ← hmix]
  unfold RowValues.rowWeightOf
  field_simp

end Breakdown.CertCell.Instance
