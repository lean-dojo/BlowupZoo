/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.MeshDefs
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis
public import PDE.Analysis.Scalar.Sums
public import PDE.Analysis.MeasureTheory.Integral

/-!
# The far row square of a cell is a finite sum when the row couplings are polynomials

## Motivation

The clause `multiplier_bound` of `IsCellData` contains `rowSquareFar`, an infinite sum over
the coefficients of degree above `degNear` of the row coupling functions. A finite check
needs a finite sum. This module proves that the sum stops at the degree `E` when the row
coupling functions are polynomials of degree at most `E` in the cell. It serves the analogue
with fractional dissipation (question `unforced`), in the cell calculus.

## The idea

A family of polynomials `Q_j` of exact degree `j`, orthonormal for a weight, is orthogonal to
the monomials of degree below `j`: this follows by induction from the triangular form. So the
radial polynomial of degree `j` is orthogonal to `r^a` for `a < j`, and the same holds in `z`.
If a function agrees with a polynomial of degree at most `E` at the interior points of the
rectangle off the axis, which is almost every point, its coefficient `(j, l)` is zero when
`E < max j l`. All terms of the infinite sum outside `j, l ≤ E` vanish, and the remaining
terms are regrouped into `rowSquareUpTo`.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.rowFarFinite_holds`: `RowFarFiniteStatement` holds:
  for a cell box with bases and rows with `IsRowPolynomial c K S R E`, and for every `μ`,
  `rowSquareFar c K S R B μ = rowSquareUpTo c K S B R E μ`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.MeshRowFar.Internal.coef_eq_zero`: if `F`
  agrees with a function of `polyFn E E` at the interior points of the rectangle with `r ≠ 0`, then
  `B.coef K F j l = 0` for `E < max j l`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.MeshRowFar.Internal.radial_orth`,
  `Breakdown.CellCert.CellAnalysis.MeshRowFar.Internal.height_orth`: the two cases for cell
  bases.

There are 6 further lemmas: continuity of the weight and of the basis polynomials, two
statements at almost every point, and a regrouping of finite sums.

## Relations

`Breakdown.CellCert.CellAnalysis.RowFarFiniteStatement` and
`Breakdown.CellCert.CellAnalysis.IsRowPolynomial` are defined in
`NavierStokes.Unforced.FracCell.MeshDefs`. The result is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` and
`NavierStokes.Unforced.FracCell.FinalChain`.

The module uses the shared lemmas `PDE.Analysis.setIntegral_pow_mul_orthonormal_eq_zero` of
`PDE.Analysis.MeasureTheory.Integral`.

## What stays open

Nothing: the statement is proved as stated. That the row couplings are polynomials
(`IsRowPolynomial`) is a hypothesis which a cell system supplies.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

namespace MeshRowFar

namespace Internal

theorem radial_orth (K : CellBox) (B : CellBases) (hB : IsCellBases K B) :
    ∀ a j, a < j → ∫ r in Set.Icc K.r₁ K.r₂, K.lineWeight r * r ^ a * B.radialPoly j r = 0 := by
  refine setIntegral_pow_mul_orthonormal_eq_zero _ _ _ B.radialCoef (fun j r => rfl) hB.radial_leading hB.radial_orthonormal ?_
  intro i j
  have hw := lineWeight_cont K
  have hR := radialPoly_continuous B j
  exact Continuous.integrableOn_Icc (by fun_prop)

theorem height_orth (K : CellBox) (B : CellBases) (hB : IsCellBases K B) :
    ∀ a l, a < l → ∫ z in Set.Icc K.z₁ K.z₂, z ^ a * B.heightPoly l z = 0 := by
  intro a l hal
  have h := setIntegral_pow_mul_orthonormal_eq_zero (Set.Icc K.z₁ K.z₂) (fun _ => 1) B.heightPoly B.heightCoef (fun j r => rfl)
    hB.height_leading (by intro l l'; simpa using hB.height_orthonormal l l') ?_ a l hal
  · simpa using h
  · intro i j
    have hH := heightPoly_continuous B j
    exact Continuous.integrableOn_Icc (by fun_prop)

end Internal

end MeshRowFar



namespace MeshRowFar

namespace Internal

theorem coef_eq_zero (K : CellBox) (B : CellBases) (hB : IsCellBases K B) (E : ℕ)
    (F P : ℝ × ℝ → ℂ) (hP : P ∈ polyFn E E) (hFP : ∀ p ∈ Set.Ioo K.r₁ K.r₂ ×ˢ Set.Ioo K.z₁ K.z₂, p.1 ≠ 0 → F p = P p)
    (j l : ℕ) (hjl : E < max j l) : B.coef K F j l = 0 := by
  obtain ⟨cc, hcc⟩ := hP
  have hrect : MeasurableSet K.rect := measurableSet_Icc.prod measurableSet_Icc
  have hae : (fun p : ℝ × ℝ => (K.lineWeight p.1 : ℂ) * F p * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ))
      =ᵐ[volume.restrict K.rect] (fun p => ∑ a : Fin (E + 1), ∑ b : Fin (E + 1), cc a b *
        (((K.lineWeight p.1 * p.1 ^ (a : ℕ) * B.radialPoly j p.1 : ℝ) : ℂ) *
          ((p.2 ^ (b : ℕ) * B.heightPoly l p.2 : ℝ) : ℂ))) := by
    filter_upwards [open_rect_ae K] with p hp
    rw [hFP p hp.1 hp.2, hcc p, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    push_cast
    ring
  have hw := lineWeight_cont K
  have hR := radialPoly_continuous B j
  have hH := heightPoly_continuous B l
  have hcpt : IsCompact K.rect := isCompact_Icc.prod isCompact_Icc
  unfold CellBases.coef
  rw [integral_congr_ae hae, integral_finsetSum]
  · refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero (fun b _ => ?_)
      rw [integral_const_mul]
      have hprod := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (fun r : ℝ => ((K.lineWeight r * r ^ (a : ℕ) * B.radialPoly j r : ℝ) : ℂ))
        (fun z : ℝ => ((z ^ (b : ℕ) * B.heightPoly l z : ℝ) : ℂ)) (Set.Icc K.r₁ K.r₂) (Set.Icc K.z₁ K.z₂)
      have hz : (∫ r in Set.Icc K.r₁ K.r₂, ((K.lineWeight r * r ^ (a : ℕ) * B.radialPoly j r : ℝ) : ℂ)) *
          (∫ z in Set.Icc K.z₁ K.z₂, ((z ^ (b : ℕ) * B.heightPoly l z : ℝ) : ℂ)) = 0 := by
        rw [integral_complex_ofReal, integral_complex_ofReal]
        rcases lt_max_iff.mp hjl with h | h
        · rw [radial_orth K B hB a j (lt_of_le_of_lt (Nat.le_of_lt_succ a.isLt) h)]
          simp
        · rw [height_orth K B hB b l (lt_of_le_of_lt (Nat.le_of_lt_succ b.isLt) h)]
          simp
      rw [hz] at hprod
      unfold CellBox.rect
      rw [Measure.volume_eq_prod, hprod, mul_zero]
    · intro b _
      refine ContinuousOn.integrableOn_compact hcpt (Continuous.continuousOn ?_)
      fun_prop
  · intro a _
    refine integrable_finsetSum _ (fun b _ => ?_)
    refine ContinuousOn.integrableOn_compact hcpt (Continuous.continuousOn ?_)
    fun_prop

end Internal

end MeshRowFar



namespace MeshRowFar

namespace Internal

end Internal

end MeshRowFar

open MeshRowFar.Internal in
theorem rowFarFinite_holds : RowFarFiniteStatement := by
  intro k N c K S B slots R E hK hB hR μ
  have hF : ∀ n' ∈ S.resolved ∪ S.band, ∀ j l, E < max j l →
      (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) *
        B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n' p i q) j l) = 0 := by
    intro n' hn j l hjl
    funext i q
    refine Finset.sum_eq_zero (fun a ha => ?_)
    obtain ⟨P, hP, hFP⟩ := hR.folded_poly a ha n' hn i q
    rw [coef_eq_zero K B hB E _ P hP hFP j l hjl, mul_zero]
  have hV : ∀ n' ∈ S.resolved, ∀ j l, E < max j l →
      (fun i => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) *
        B.coef K (fun p => CellScalars.rowCouplingVelocity c K R a n' p i) j l) = 0 := by
    intro n' hn j l hjl
    funext i
    refine Finset.sum_eq_zero (fun a ha => ?_)
    obtain ⟨P, hP, hFP⟩ := hR.velocity_poly a ha n' hn i
    rw [coef_eq_zero K B hB E _ P hP hFP j l hjl, mul_zero]
  unfold CellScalars.rowSquareFar CellScalars.rowSquareUpTo
  rw [tsum_eq_sum (s := Finset.range (E + 1) ×ˢ Finset.range (E + 1)), Finset.sum_product]
  · exact sum_sum_ite_sum_add_sum_eq _ _ _ _ _ _
  · rintro ⟨j, l⟩ hjl
    have hlt : E < max j l := by
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hjl
      rcases hjl with h | h
      · exact lt_max_of_lt_left (by omega)
      · exact lt_max_of_lt_right (by omega)
    simp only []
    split_ifs with hd
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro n' hn
        rw [hV n' hn j l hlt]
        simp [vecSq]
      · intro n' hn
        rw [hF n' hn j l hlt]
        simp [CellScalars.sigmaWeightedPair, entryPairing]
    · rfl


end CellAnalysis

end CellCert

end Breakdown
