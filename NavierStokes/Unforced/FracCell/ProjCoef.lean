/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SharpRowIdentity
public import NavierStokes.Unforced.FracCell.EnergyHeightProj
public import NavierStokes.Unforced.FracCell.FormulaSynthesis
public import NavierStokes.Unforced.FracCell.ProjCompose

/-!
# The coefficients of the remainder of the polynomial projection on a cell

In a cell, functions on the rectangle are expanded in products of orthonormal polynomials in `r` and
in `z`. `Breakdown.CellCert.CellAnalysis.projCoef_holds` shows what the projection onto degree at
most `d` leaves: for a cell box `K` with bases `B` and `F` with `IsWeightedSquareOn K F`, the
coefficient `j`, `l` of `F - K.proj d d F` is `0` if `max j l ≤ d` and `B.coef K F j l` otherwise.
The remainder satisfies `IsWeightedSquareOn` again.
`NavierStokes.Unforced.FracCell.SharpEnergyModeSum` and
`NavierStokes.Unforced.CertCell.AssemblyTailGain` use it.

## Motivation

In a cell, functions on the rectangle are expanded in products of orthonormal polynomials in
`r` and in `z`. The analysis of a cell needs to know what the projection onto the polynomials
of degree at most `d` in each variable does to the coefficients of this expansion. This module
proves that the remainder keeps exactly the coefficients with an index above `d`. It serves the
analogue with fractional dissipation, in the analysis of one cell (question `unforced`). The
module is also in the import closure of the cell layer of the unforced equations.

## The idea

The projection `K.proj d d F` is the polynomial `P` of degree at most `d` in each variable for
which `F - P` is orthogonal to all such polynomials on the rectangle, with the weight `w` of
the cell (`w(r) = r` if the cell touches the axis, `w = 1` otherwise). In the orthonormal basis
`p_j(r) q_l(z)` of the cell it is `P = Σ_{j,l ≤ d} c_{jl} p_j q_l`, where
`c_{jl} = ∫∫ w F p_j q_l` are the coefficients of `F`. Pairing `F - P` with `p_j q_l` and using
the orthonormality gives `0` when `j ≤ d` and `l ≤ d`, and `c_{jl}` otherwise. The remainder is
again square integrable with the weight `w`, because `P` is continuous on the compact
rectangle.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.projCoef_holds`: `ProjCoefStatement` holds. That is:
  for a cell box `K` (`IsCellBox K`) with orthonormal bases `B` (`IsCellBases K B`), a function
  `F` on the rectangle that is measurable and square integrable with the weight of the cell
  (`IsWeightedSquare K F`) and every `d`, the remainder `F - K.proj d d F` satisfies
  `IsWeightedSquare` again, and its coefficient with the indices `j`, `l` is `0` if
  `max j l ≤ d` and `B.coef K F j l` otherwise.

The other declaration of the module is private: a double sum over the indices up to `d` that
selects one pair.

## Relations

The statement is `Breakdown.CellCert.CellAnalysis.ProjCoefStatement` of
`NavierStokes.Unforced.FracCell.SharpRowIdentity`. The proof uses the expansion of the
projection in the basis, `Breakdown.CellCert.CellEnergy.HeightProj.proj_eq_basis` of
`NavierStokes.Unforced.FracCell.EnergyHeightProj`, the orthonormality
`Breakdown.CellCert.CellFormula.FormulaSynthesis.Internal.basis_orth` of
`NavierStokes.Unforced.FracCell.FormulaSynthesis`, and three lemmas on the weight from
`NavierStokes.Unforced.FracCell.ProjCompose`. `Breakdown.CellCert.CellAnalysis.projCoef_holds`
is used in `NavierStokes.Unforced.FracCell.CellAnalysisAssembly`,
`NavierStokes.Unforced.FracCell.SharpEnergyModeSum`,
`NavierStokes.Unforced.CertCell.AssemblyTailGain` and
`NavierStokes.Unforced.CertCell.AssemblyTopBoundCore`.

## What stays open

Nothing: the statement is proved for every cell box with orthonormal bases and every degree.
-/

@[expose] public section

open MeasureTheory

namespace Breakdown.CellCert.CellAnalysis

open CellFormula CellEnergy

private theorem sum_pick (d j l : ℕ) (g : ℕ → ℕ → ℂ) :
    ∑ j' : Fin (d + 1), ∑ l' : Fin (d + 1), g j' l' * (if (j' : ℕ) = j ∧ (l' : ℕ) = l then 1 else 0)
      = if max j l ≤ d then g j l else 0 := by
  by_cases h : max j l ≤ d
  · rw [ite_eq_left h, Finset.sum_eq_single (⟨j, by omega⟩ : Fin (d + 1))]
    · rw [Finset.sum_eq_single (⟨l, by omega⟩ : Fin (d + 1))]
      · simp
      · intro b _ hb
        have : (b : ℕ) ≠ l := fun e => hb (Fin.ext e)
        simp [this]
      · simp
    · intro b _ hb
      have : (b : ℕ) ≠ j := fun e => hb (Fin.ext e)
      refine Finset.sum_eq_zero fun l' _ => ?_
      simp [this]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun l' _ => ?_
    have h1 := j'.isLt
    have h2 := l'.isLt
    have : ¬ ((j' : ℕ) = j ∧ (l' : ℕ) = l) := by omega
    simp [this]

/-- `ProjCoefStatement` holds. That is: for a cell box `K` (`IsCellBox K`) with orthonormal bases
`B` (`IsCellBases K B`), a function `F` on the rectangle that is measurable and square integrable
with the weight of the cell (`IsWeightedSquareOn K F`) and every `d`, the remainder
`F - K.proj d d F` satisfies `IsWeightedSquareOn` again, and its coefficient with the indices `j`,
`l` is `0` if `max j l ≤ d` and `B.coef K F j l` otherwise. -/
theorem projCoef_holds : ProjCoefStatement := by
  intro K B hK hB F hF d
  obtain ⟨hFm, hFi⟩ := hF
  have hw := lineWeight_cont K
  have hint : ∀ t s : ℝ → ℝ, Continuous t → Continuous s →
      IntegrableOn (fun p => ((K.lineWeight p.1 * t p.1 * s p.2 : ℝ) : ℂ) * F p) K.rect := by
    intro t s ht hs
    have hT : Continuous (fun p : ℝ × ℝ => ((t p.1 * s p.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((ht.comp continuous_fst).mul (hs.comp continuous_snd))
    refine (ProjCompose.Internal.cross_int K hFm hFi hT).congr (ae_of_all _ fun p => ?_)
    simp only [Complex.conj_ofReal]
    push_cast
    ring
  have hP := HeightProj.proj_eq_basis K B hB d F hint
  have hbc : ∀ j l : ℕ, Continuous (fun p : ℝ × ℝ => ((basisFn B j l p : ℝ) : ℂ)) := fun j l =>
    CellFormula.continuous_basisVal B j l
  have hPc : Continuous (K.proj d d F) := by
    rw [hP]
    exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ => continuous_const.mul (hbc j l)
  refine ⟨⟨hFm.sub hPc.aestronglyMeasurable, ?_⟩, fun j l => ?_⟩
  · have hPi : IntegrableOn (fun p => K.lineWeight p.1 * ‖K.proj d d F p‖ ^ 2) K.rect :=
      ((hw.comp continuous_fst).mul (hPc.norm.pow 2)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    refine Integrable.mono' ((hFi.add hPi).const_mul 2) ?_ ?_
    · exact ((hw.comp continuous_fst).aestronglyMeasurable).mul
        ((hFm.sub hPc.aestronglyMeasurable).norm.pow 2)
    · refine (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).2 (ae_of_all _ (fun p hp => ?_))
      have h0 : 0 ≤ K.lineWeight p.1 := lineWeight_nonneg_of_mem K hp.1
      have hn := norm_sub_le (F p) (K.proj d d F p)
      simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg h0, sq_abs, Pi.add_apply]
      nlinarith [mul_nonneg h0 (sq_nonneg (‖F p‖ - ‖K.proj d d F p‖)), norm_nonneg (F p - K.proj d d F p),
        norm_nonneg (F p), norm_nonneg (K.proj d d F p),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) h0]
  · unfold CellBases.coef
    have i1 : IntegrableOn (fun p => ((K.lineWeight p.1 : ℝ) : ℂ) * F p
        * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)) K.rect := by
      refine (hint (B.radialPoly j) (B.heightPoly l) (radialPoly_continuous B j)
        (heightPoly_continuous B l)).congr (ae_of_all _ fun p => ?_)
      push_cast
      ring
    have i2 : IntegrableOn (fun p => ((K.lineWeight p.1 : ℝ) : ℂ) * K.proj d d F p
        * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)) K.rect :=
      (((Complex.continuous_ofReal.comp (hw.comp continuous_fst)).mul hPc).mul
        (CellFormula.continuous_basisVal B j l)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have e : (fun p => ((K.lineWeight p.1 : ℝ) : ℂ) * (F p - K.proj d d F p)
        * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ))
        = fun p => ((K.lineWeight p.1 : ℝ) : ℂ) * F p * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)
          - ((K.lineWeight p.1 : ℝ) : ℂ) * K.proj d d F p * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ) := by
      funext p
      ring
    rw [e, integral_sub i1 i2]
    have hcoefP : (∫ p in K.rect, ((K.lineWeight p.1 : ℝ) : ℂ) * K.proj d d F p
        * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ))
        = ∑ j' : Fin (d + 1), ∑ l' : Fin (d + 1), B.coef K F j' l' * (if (j' : ℕ) = j ∧ (l' : ℕ) = l then 1 else 0) := by
      rw [hP]
      have hm : ∀ j' l' : ℕ, IntegrableOn (fun p : ℝ × ℝ => B.coef K F j' l' * (((K.lineWeight p.1 : ℝ) : ℂ)
          * basisVal B j' l' p * basisVal B j l p)) K.rect := fun j' l' =>
        (continuous_const.mul (((Complex.continuous_ofReal.comp (hw.comp continuous_fst)).mul
          (CellFormula.continuous_basisVal B j' l')).mul
            (CellFormula.continuous_basisVal B j l))).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      have e2 : ∀ p : ℝ × ℝ, ((K.lineWeight p.1 : ℝ) : ℂ)
          * (∑ j' : Fin (d + 1), ∑ l' : Fin (d + 1), B.coef K F j' l' * ((basisFn B j' l' p : ℝ) : ℂ))
          * ((B.radialPoly j p.1 * B.heightPoly l p.2 : ℝ) : ℂ)
          = ∑ j' : Fin (d + 1), ∑ l' : Fin (d + 1), B.coef K F j' l' * (((K.lineWeight p.1 : ℝ) : ℂ)
            * basisVal B j' l' p * basisVal B j l p) := by
        intro p
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l' _ => ?_
        unfold basisVal basisFn
        ring
      simp_rw [e2]
      rw [integral_finsetSum _ fun (j' : Fin (d + 1)) _ => integrable_finsetSum _ fun (l' : Fin (d + 1)) _ => hm j' l']
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [integral_finsetSum _ fun (l' : Fin (d + 1)) _ => hm j' l']
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [integral_const_mul, FormulaSynthesis.Internal.basis_orth K B hB]
    rw [hcoefP, sum_pick d j l (fun j' l' => B.coef K F j' l')]
    unfold CellBases.coef
    split_ifs <;> simp

end Breakdown.CellCert.CellAnalysis
