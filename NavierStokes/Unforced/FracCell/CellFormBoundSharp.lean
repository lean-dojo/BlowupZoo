/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.CellFormBoundSharpSt
public import NavierStokes.Unforced.FracCell.CellFormBound
public import NavierStokes.Unforced.FracCell.CellDataDefsLemmas
public import PDE.Analysis.Complex.Numbers
public import PDE.Analysis.Scalar.Inequalities
public import PDE.Analysis.Scalar.Sums

/-!
# From the sharp bound of a cell to the bound in modes

## Motivation

The bound in modes of a cell (`CellModeBoundStatement`) subtracts weighted squares of the
coefficients of the part that the cell does not resolve. The sharp bound
(`CellSharpBoundStatement`) has the same right side, but its left side contains free arrays
`σ`, `τ` and penalty terms that are quadratic in them. This module shows that the sharp bound
implies the bound in modes, and with it the analytic half of the bound for one cell. It serves
the analogue with fractional dissipation (question `unforced`).

## The idea

The penalty of a symmetric and an antisymmetric part is
`strainPen h_s h_a σ Z = h_s symSq σ + h_a antiSq σ + 2 Re ⟨σ, Z⟩`, and by completion of the
square it is at least `-(symSq Z / h_s + antiSq Z / h_a)` for every `σ`. The same holds for
`velPen`. In the sharp form the target `Z` is the coefficient `Y` of the field plus the
combination `W = ∑_a μ_a ·` (coefficient of the row coupling). For the finitely many near
indices the square of `Y + W` is expanded exactly, which gives the terms `nearWeighted`,
`rowYPair` and `rowSquare` of the bound in modes. For the far indices the inequality
`|y + w|² ≤ |y|² / t + |w|² / (1 - t)` with `t = farShare` separates the field from the rows,
which gives `farWeighted / farShare` and `rowSquareFar / (1 - farShare)`.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.cellFormBound_of_sharp`: `CellDensityModesStatement`
  and `CellSharpBoundStatement` imply `CellFormBoundStatement`.
* **all** `Breakdown.CellCert.CellAnalysis.cellModeBound_of_sharp`: `CellSharpBoundStatement`
  implies `CellModeBoundStatement`.
* **all** `Breakdown.CellCert.CellAnalysis.CellFormBoundInternal.near_bound`: for cell data and
  all arrays `σ`, `τ`, the sum of the sharp terms over the near indices is at least
  `-nearWeighted - 2 ∑_a μ_a · rowYPair a - rowSquare μ`.
* **all** `Breakdown.CellCert.CellAnalysis.CellFormBoundInternal.far_bound'`: if the three far
  series are summable, the sum of the far sharp terms is at least
  `-(farWeighted / farShare) - rowSquareFar μ / (1 - farShare)`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.CellFormBoundInternal.strain_near`,
  `Breakdown.CellCert.CellAnalysis.CellFormBoundInternal.vel_near`: the lower bounds with the
  target `Y + W` expanded exactly.
* **general lemma** `Breakdown.CellCert.CellAnalysis.CellFormBoundInternal.strain_far`,
  `Breakdown.CellCert.CellAnalysis.CellFormBoundInternal.vel_far`: the lower bounds with the
  target `Y + W` separated by a parameter `0 < t < 1`.
* **general lemma** `PDE.Analysis.neg_norm_sq_div_le_add_re` (in `PDE.Analysis.Complex.NormSq`),
  `PDE.Analysis.norm_add_sq_le_div_add_div` (in `PDE.Analysis.Scalar.Inequalities`): for complex
  numbers, `-(‖b‖² / h) ≤ h ‖a‖² + 2 Re (a conj b)` and `‖y + w‖² ≤ ‖y‖² / t + ‖w‖² / (1 - t)`.

Two further lemmas are not listed. The other 22 public declarations are algebra of the
squares `symSq`, `antiSq`, `vecSq` and of the pairings, linearity in `μ`, positivity of the
weights, and exchanges of finite sums.

## Relations

The module uses the definitions of `NavierStokes.Unforced.FracCell.CellFormBoundSharpSt`
(`Breakdown.CellCert.CellAnalysis.strainPen`,
`Breakdown.CellCert.CellAnalysis.CellScalars.sharpForm`,
`Breakdown.CellCert.CellAnalysis.CellSharpBoundStatement`) and
`Breakdown.CellCert.CellAnalysis.cellFormBound_of_modes` of
`NavierStokes.Unforced.FracCell.CellFormBound`. The first theorem is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`.

The module uses the shared lemmas `Breakdown.CellCert.CellAnalysis.pen_ge` and
`Breakdown.CellCert.CellAnalysis.vel_ge` of `NavierStokes.Unforced.FracCell.CellFormBoundSharpSt`.

## What stays open

`CellSharpBoundStatement` and `CellDensityModesStatement` are hypotheses here. The sharp bound
is assembled in `NavierStokes.Unforced.FracCell.CellSharpBound` from two further statements.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

namespace CellFormBoundInternal

lemma symSq_add (Y W : Fin 3 → Fin 3 → ℂ) :
    symSq (fun a b => Y a b + W a b) = symSq Y
      + 2 * (entryPairing (fun a b => (Y a b + Y b a) / 2) (fun a b => (W a b + W b a) / 2)).re
      + (entryPairing (fun a b => (W a b + W b a) / 2) (fun a b => (W a b + W b a) / 2)).re := by
  simp only [symSq, entryPairing, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [re_mul_conj_self, show (Y a b + W a b + (Y b a + W b a)) / 2 = (Y a b + Y b a) / 2 + (W a b + W b a) / 2 by ring,
    norm_add_sq_re_mul_conj_right]

lemma antiSq_add (Y W : Fin 3 → Fin 3 → ℂ) :
    antiSq (fun a b => Y a b + W a b) = antiSq Y
      + 2 * (entryPairing (fun a b => (Y a b - Y b a) / 2) (fun a b => (W a b - W b a) / 2)).re
      + (entryPairing (fun a b => (W a b - W b a) / 2) (fun a b => (W a b - W b a) / 2)).re := by
  simp only [antiSq, entryPairing, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [re_mul_conj_self, show (Y a b + W a b - (Y b a + W b a)) / 2 = (Y a b - Y b a) / 2 + (W a b - W b a) / 2 by ring,
    norm_add_sq_re_mul_conj_right]

lemma vecSq_add (Y W : Fin 3 → ℂ) :
    vecSq (fun a => Y a + W a) = vecSq Y + 2 * (CellFormula.pairC Y W).re + (CellFormula.pairC W W).re := by
  simp only [vecSq, CellFormula.pairC, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [re_mul_conj_self, norm_add_sq_re_mul_conj_right]

lemma swp_re (X Y : Fin 3 → Fin 3 → ℂ) (hs ha : ℝ) :
    (CellScalars.sigmaWeightedPair X Y hs ha).re =
      (entryPairing (fun a b => (Y a b + Y b a) / 2) (fun a b => (X a b + X b a) / 2)).re / hs
        + (entryPairing (fun a b => (Y a b - Y b a) / 2) (fun a b => (X a b - X b a) / 2)).re / ha := by
  simp only [CellScalars.sigmaWeightedPair, Complex.add_re, Complex.div_ofReal_re]

lemma vecPair_self (W : Fin 3 → ℂ) : (CellFormula.pairC W W).re = vecSq W := by
  simp only [vecSq, CellFormula.pairC, Complex.re_sum, re_mul_conj_self]

end CellFormBoundInternal

namespace CellFormBoundInternal

lemma strain_near {hs ha : ℝ} (hs0 : 0 < hs) (ha0 : 0 < ha) (σ Y W : Fin 3 → Fin 3 → ℂ) (q : Prop) [Decidable q] :
    -(symSq Y / hs + antiSq Y / ha)
        - (if q then 2 * (CellScalars.sigmaWeightedPair W Y hs ha).re + (CellScalars.sigmaWeightedPair W W hs ha).re
          else 0)
      ≤ strainPen hs ha σ (fun i j => Y i j + if q then W i j else 0) := by
  by_cases hq : q
  · simp only [hq, ite_true]
    have hp := pen_ge hs0 ha0 σ (fun i j => Y i j + W i j)
    rw [symSq_add, antiSq_add] at hp
    rw [swp_re, swp_re]
    have e1 : (symSq Y + 2 * (entryPairing (fun a b => (Y a b + Y b a) / 2) (fun a b => (W a b + W b a) / 2)).re
        + (entryPairing (fun a b => (W a b + W b a) / 2) (fun a b => (W a b + W b a) / 2)).re) / hs
        = symSq Y / hs + 2 * ((entryPairing (fun a b => (Y a b + Y b a) / 2) (fun a b => (W a b + W b a) / 2)).re / hs)
          + (entryPairing (fun a b => (W a b + W b a) / 2) (fun a b => (W a b + W b a) / 2)).re / hs := by ring
    have e2 : (antiSq Y + 2 * (entryPairing (fun a b => (Y a b - Y b a) / 2) (fun a b => (W a b - W b a) / 2)).re
        + (entryPairing (fun a b => (W a b - W b a) / 2) (fun a b => (W a b - W b a) / 2)).re) / ha
        = antiSq Y / ha + 2 * ((entryPairing (fun a b => (Y a b - Y b a) / 2) (fun a b => (W a b - W b a) / 2)).re / ha)
          + (entryPairing (fun a b => (W a b - W b a) / 2) (fun a b => (W a b - W b a) / 2)).re / ha := by ring
    rw [e1, e2] at hp
    linarith
  · simp only [hq, ite_false, add_zero, sub_zero]
    exact pen_ge hs0 ha0 σ Y

lemma vel_near {hv : ℝ} (hv0 : 0 < hv) (τ Y W : Fin 3 → ℂ) :
    -(vecSq Y / hv) - (2 * ((CellFormula.pairC Y W).re / hv) + vecSq W / hv)
      ≤ velPen hv τ (fun i => Y i + W i) := by
  have hp := vel_ge hv0 τ (fun i => Y i + W i)
  rw [vecSq_add, vecPair_self] at hp
  have e : (vecSq Y + 2 * (CellFormula.pairC Y W).re + vecSq W) / hv
      = vecSq Y / hv + 2 * ((CellFormula.pairC Y W).re / hv) + vecSq W / hv := by ring
  rw [e] at hp
  linarith

lemma symSq_far {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (Y W : Fin 3 → Fin 3 → ℂ) :
    symSq (fun a b => Y a b + W a b) ≤ symSq Y / t + symSq W / (1 - t) := by
  simp only [symSq, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  rw [show (Y a b + W a b + (Y b a + W b a)) / 2 = (Y a b + Y b a) / 2 + (W a b + W b a) / 2 by ring]
  exact norm_add_sq_le_div_add_div ht0 ht1 _ _

lemma antiSq_far {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (Y W : Fin 3 → Fin 3 → ℂ) :
    antiSq (fun a b => Y a b + W a b) ≤ antiSq Y / t + antiSq W / (1 - t) := by
  simp only [antiSq, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  rw [show (Y a b + W a b - (Y b a + W b a)) / 2 = (Y a b - Y b a) / 2 + (W a b - W b a) / 2 by ring]
  exact norm_add_sq_le_div_add_div ht0 ht1 _ _

lemma vecSq_far {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (Y W : Fin 3 → ℂ) :
    vecSq (fun a => Y a + W a) ≤ vecSq Y / t + vecSq W / (1 - t) := by
  simp only [vecSq, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => norm_add_sq_le_div_add_div ht0 ht1 _ _

lemma strain_far {hs ha t : ℝ} (hs0 : 0 < hs) (ha0 : 0 < ha) (ht0 : 0 < t) (ht1 : t < 1)
    (σ Y W : Fin 3 → Fin 3 → ℂ) (q : Prop) [Decidable q] :
    -((symSq Y / hs + antiSq Y / ha) / t)
        - (if q then (CellScalars.sigmaWeightedPair W W hs ha).re / (1 - t) else 0)
      ≤ strainPen hs ha σ (fun i j => Y i j + if q then W i j else 0) := by
  have h1t : 0 < 1 - t := by linarith
  by_cases hq : q
  · simp only [hq, ite_true]
    have hp := pen_ge hs0 ha0 σ (fun i j => Y i j + W i j)
    rw [swp_self]
    have f1 := div_le_div_of_nonneg_right (symSq_far ht0 ht1 Y W) hs0.le
    have f2 := div_le_div_of_nonneg_right (antiSq_far ht0 ht1 Y W) ha0.le
    have e : (symSq Y / t + symSq W / (1 - t)) / hs + (antiSq Y / t + antiSq W / (1 - t)) / ha
        = (symSq Y / hs + antiSq Y / ha) / t + (symSq W / hs + antiSq W / ha) / (1 - t) := by ring
    linarith
  · simp only [hq, ite_false, add_zero, sub_zero]
    have hp := pen_ge hs0 ha0 σ Y
    have hY : 0 ≤ symSq Y / hs + antiSq Y / ha :=
      add_nonneg (div_nonneg (symSq_nonneg' Y) hs0.le) (div_nonneg (antiSq_nonneg' Y) ha0.le)
    have : symSq Y / hs + antiSq Y / ha ≤ (symSq Y / hs + antiSq Y / ha) / t := by
      rw [le_div_iff₀ ht0]; nlinarith
    linarith

lemma vel_far {hv t : ℝ} (hv0 : 0 < hv) (ht0 : 0 < t) (ht1 : t < 1) (τ Y W : Fin 3 → ℂ) :
    -(vecSq Y / hv / t) - vecSq W / hv / (1 - t) ≤ velPen hv τ (fun i => Y i + W i) := by
  have hp := vel_ge hv0 τ (fun i => Y i + W i)
  have f := div_le_div_of_nonneg_right (vecSq_far ht0 ht1 Y W) hv0.le
  have e : (vecSq Y / t + vecSq W / (1 - t)) / hv = vecSq Y / hv / t + vecSq W / hv / (1 - t) := by ring
  linarith

lemma ep_sum {ι : Type*} (T : Finset ι) (μ : ι → ℝ) (P : Fin 3 → Fin 3 → ℂ) (Q : ι → Fin 3 → Fin 3 → ℂ) :
    (entryPairing P (fun i q => ∑ a ∈ T, ((μ a : ℝ) : ℂ) * Q a i q)).re
      = ∑ a ∈ T, μ a * (entryPairing P (Q a)).re := by
  simp only [entryPairing, map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, Complex.re_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul]

lemma swp_lin {ι : Type*} (T : Finset ι) (μ : ι → ℝ) (X : ι → Fin 3 → Fin 3 → ℂ) (Y : Fin 3 → Fin 3 → ℂ)
    (hs ha : ℝ) :
    (CellScalars.sigmaWeightedPair (fun i q => ∑ a ∈ T, ((μ a : ℝ) : ℂ) * X a i q) Y hs ha).re
      = ∑ a ∈ T, μ a * (CellScalars.sigmaWeightedPair (X a) Y hs ha).re := by
  simp only [swp_re]
  have e1 : (fun i q => (∑ a ∈ T, ((μ a : ℝ) : ℂ) * X a i q + ∑ a ∈ T, ((μ a : ℝ) : ℂ) * X a q i) / 2)
      = fun i q => ∑ a ∈ T, ((μ a : ℝ) : ℂ) * ((X a i q + X a q i) / 2) := by
    funext i q; rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by ring
  have e2 : (fun i q => (∑ a ∈ T, ((μ a : ℝ) : ℂ) * X a i q - ∑ a ∈ T, ((μ a : ℝ) : ℂ) * X a q i) / 2)
      = fun i q => ∑ a ∈ T, ((μ a : ℝ) : ℂ) * ((X a i q - X a q i) / 2) := by
    funext i q; rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e1, e2, ep_sum, ep_sum]
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_div, mul_div_assoc]

lemma vp_lin {ι : Type*} (T : Finset ι) (μ : ι → ℝ) (X : ι → Fin 3 → ℂ) (Y : Fin 3 → ℂ) :
    (CellFormula.pairC Y (fun i => ∑ a ∈ T, ((μ a : ℝ) : ℂ) * X a i)).re
      = ∑ a ∈ T, μ a * (CellFormula.pairC Y (X a)).re := by
  simp only [CellFormula.pairC, map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul]

end CellFormBoundInternal

namespace CellFormBoundInternal

variable {k N : ℕ} {slots : ℕ}

lemma rowY_sum (c : FracCellData k N) (K : CellBox) (S : CellScalars) (R : CellRows N slots k) (B : CellBases)
    (κ ζ : Fin k → ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (μ : Fin N → ℝ) :
    (∑ a ∈ R.rowSet, μ a * CellScalars.rowYPair c K S R B κ ζ v G a)
      = (∑ n ∈ S.resolved ∪ S.band, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
          if (n ∉ S.resolved ∨ S.degHigh < max j l) then
            (CellScalars.sigmaWeightedPair
              (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n p i q) j l)
              (fun i q => B.coef K (fun p => CellScalars.yFolded c K S κ ζ v G n p i q) j l)
              (S.symWeight n j l) (S.antiWeight n j l)).re
          else 0)
        + ∑ n ∈ S.resolved, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
          if S.degHigh ≤ max j l then
            (CellFormula.pairC (fun i => B.coef K (fun p => CellScalars.yVelocity c K S v G n p i) j l)
              (fun i => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingVelocity c K R a n p i) j l)).re
              / S.velWeight n j l
          else 0 := by
  unfold CellScalars.rowYPair
  simp only [Complex.add_re, Complex.re_sum, apply_ite Complex.re, Complex.zero_re, Complex.div_ofReal_re,
    mul_add, Finset.sum_add_distrib]
  rw [sum_mul_sum_sum_sum_ite_comm, sum_mul_sum_sum_sum_ite_comm]
  congr 1
  · refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · exact (swp_lin _ _ _ _ _ _).symm
    · rfl
  · refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rw [vp_lin, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by ring
    · rfl

end CellFormBoundInternal

namespace CellFormBoundInternal

lemma near_bound {α : ℝ} {k N : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars} {B : CellBases}
    {Cl : CellClasses} {slots : ℕ} {R : CellRows N slots k} (hd : IsCellData α c K S B Cl R)
    (κ ζ : Fin k → ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (μ : Fin N → ℝ)
    (σ : ℤ → ℕ → ℕ → Fin 3 → Fin 3 → ℂ) (τ : ℤ → ℕ → ℕ → Fin 3 → ℂ) :
    -CellScalars.nearWeighted c K S B κ ζ v G R - 2 * (∑ a ∈ R.rowSet, μ a * CellScalars.rowYPair c K S R B κ ζ v G a)
        - CellScalars.rowSquare c K S R B μ (fun _ _ => True)
      ≤ (∑ n ∈ R.yModes, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
            CellScalars.sharpStrainTerm c K S R B μ κ ζ v G σ n j l)
        + ∑ n ∈ S.resolved, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
            CellScalars.sharpVelocityTerm c K S R B μ v G τ n j l := by
  have hS : ∀ n ∈ R.yModes, ∀ j ∈ Finset.range (S.degNear + 1), ∀ l ∈ Finset.range (S.degNear + 1),
      -(if True ∧ (n ∉ S.resolved ∨ S.degHigh < max j l) then
          symSq (fun a b => B.coef K (fun p => CellScalars.yFolded c K S κ ζ v G n p a b) j l) / S.symWeight n j l
            + antiSq (fun a b => B.coef K (fun p => CellScalars.yFolded c K S κ ζ v G n p a b) j l) / S.antiWeight n j l
        else 0)
      - (if n ∈ S.resolved ∪ S.band then
          2 * (if (n ∉ S.resolved ∨ S.degHigh < max j l) then
            (CellScalars.sigmaWeightedPair
              (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n p i q) j l)
              (fun i q => B.coef K (fun p => CellScalars.yFolded c K S κ ζ v G n p i q) j l)
              (S.symWeight n j l) (S.antiWeight n j l)).re else 0)
          + (if True ∧ (n ∉ S.resolved ∨ S.degHigh < max j l) then
            (CellScalars.sigmaWeightedPair
              (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n p i q) j l)
              (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n p i q) j l)
              (S.symWeight n j l) (S.antiWeight n j l)).re else 0)
        else 0)
      ≤ CellScalars.sharpStrainTerm c K S R B μ κ ζ v G σ n j l := by
    intro n _ j _ l _
    unfold CellScalars.sharpStrainTerm
    by_cases hc : n ∉ S.resolved ∨ S.degHigh < max j l
    · simp only [hc, true_and, ite_true]
      have h := strain_near (sym_pos hd hc) (anti_pos hd hc) (σ n j l)
        (fun i q => B.coef K (fun p => CellScalars.yFolded c K S κ ζ v G n p i q) j l)
        (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n p i q) j l)
        (n ∈ S.resolved ∪ S.band)
      exact h
    · simp only [hc, and_false, ite_false, mul_zero, add_zero, ite_self, neg_zero, sub_zero, le_refl]
  have hV : ∀ n ∈ S.resolved, ∀ j ∈ Finset.range (S.degNear + 1), ∀ l ∈ Finset.range (S.degNear + 1),
      -(if True ∧ S.degHigh ≤ max j l then
          vecSq (fun a => B.coef K (fun p => CellScalars.yVelocity c K S v G n p a) j l) / S.velWeight n j l else 0)
      - (2 * (if S.degHigh ≤ max j l then
            (CellFormula.pairC (fun i => B.coef K (fun p => CellScalars.yVelocity c K S v G n p i) j l)
              (fun i => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingVelocity c K R a n p i) j l)).re
              / S.velWeight n j l else 0)
        + (if True ∧ S.degHigh ≤ max j l then
            vecSq (fun i => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingVelocity c K R a n p i) j l)
              / S.velWeight n j l else 0))
      ≤ CellScalars.sharpVelocityTerm c K S R B μ v G τ n j l := by
    intro n hn j _ l _
    unfold CellScalars.sharpVelocityTerm
    by_cases hc : S.degHigh ≤ max j l
    · simp only [hc, true_and, ite_true]
      exact vel_near (vel_pos hd hn hc) (τ n j l) _ _
    · simp only [hc, and_false, ite_false, mul_zero, add_zero, neg_zero, sub_zero, le_refl]
  have sS := Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l hl => hS n hn j hj l hl
  have sV := Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l hl => hV n hn j hj l hl
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at sS
  rw [sum_sum_sum_ite_mem_of_subset _ _ hd.yModes_contain] at sS
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at sS sV
  have eN : CellScalars.nearWeighted c K S B κ ζ v G R =
      (∑ n ∈ R.yModes, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
        if True ∧ (n ∉ S.resolved ∨ S.degHigh < max j l) then
          symSq (fun a b => B.coef K (fun p => CellScalars.yFolded c K S κ ζ v G n p a b) j l) / S.symWeight n j l
            + antiSq (fun a b => B.coef K (fun p => CellScalars.yFolded c K S κ ζ v G n p a b) j l) / S.antiWeight n j l
        else 0)
      + ∑ n ∈ S.resolved, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
        if True ∧ S.degHigh ≤ max j l then
          vecSq (fun a => B.coef K (fun p => CellScalars.yVelocity c K S v G n p a) j l) / S.velWeight n j l else 0 := rfl
  have eR : CellScalars.rowSquare c K S R B μ (fun _ _ => True) =
      (∑ n ∈ S.resolved ∪ S.band, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
        if True ∧ (n ∉ S.resolved ∨ S.degHigh < max j l) then
            (CellScalars.sigmaWeightedPair
              (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n p i q) j l)
              (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n p i q) j l)
              (S.symWeight n j l) (S.antiWeight n j l)).re else 0)
      + ∑ n ∈ S.resolved, ∑ j ∈ Finset.range (S.degNear + 1), ∑ l ∈ Finset.range (S.degNear + 1),
        if True ∧ S.degHigh ≤ max j l then
            vecSq (fun i => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingVelocity c K R a n p i) j l)
              / S.velWeight n j l else 0 := rfl
  rw [eN, eR, rowY_sum]
  linarith

end CellFormBoundInternal

namespace CellFormBoundInternal

lemma far_bound' {α : ℝ} {k N : ℕ} {c : FracCellData k N} {K : CellBox} {S : CellScalars} {B : CellBases}
    {Cl : CellClasses} {slots : ℕ} {R : CellRows N slots k} (hd : IsCellData α c K S B Cl R)
    (κ ζ : Fin k → ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (μ : Fin N → ℝ)
    (σ : ℤ → ℕ → ℕ → Fin 3 → Fin 3 → ℂ) (τ : ℤ → ℕ → ℕ → Fin 3 → ℂ)
    (hsF : Summable (CellScalars.sharpFarTerm c K S R B μ κ ζ v G σ τ))
    (hsY : Summable (fun jl : ℕ × ℕ =>
          if S.degNear < max jl.1 jl.2 then
            (∑ n ∈ R.yModes, if (n ∉ S.resolved ∨ S.degHigh < max jl.1 jl.2) then
              symSq (fun a b => B.coef K (fun p => CellScalars.yFolded c K S κ ζ v G n p a b) jl.1 jl.2)
                  / S.symWeight n jl.1 jl.2
                + antiSq (fun a b => B.coef K (fun p => CellScalars.yFolded c K S κ ζ v G n p a b) jl.1 jl.2)
                  / S.antiWeight n jl.1 jl.2
              else 0)
            + ∑ n ∈ S.resolved,
                vecSq (fun a => B.coef K (fun p => CellScalars.yVelocity c K S v G n p a) jl.1 jl.2)
                  / S.velWeight n jl.1 jl.2
          else 0))
    (hsW : Summable (fun jl : ℕ × ℕ => if S.degNear < max jl.1 jl.2 then
          (∑ n' ∈ S.resolved ∪ S.band,
            (CellScalars.sigmaWeightedPair
              (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n' p i q) jl.1 jl.2)
              (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n' p i q) jl.1 jl.2)
              (S.symWeight n' jl.1 jl.2) (S.antiWeight n' jl.1 jl.2)).re)
          + ∑ n' ∈ S.resolved,
            vecSq (fun i => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingVelocity c K R a n' p i) jl.1 jl.2)
              / S.velWeight n' jl.1 jl.2
          else 0)) :
    -(CellScalars.farWeighted c K S B κ ζ v G R / R.farShare)
        - CellScalars.rowSquareFar c K S R B μ / (1 - R.farShare)
      ≤ ∑' jl : ℕ × ℕ, CellScalars.sharpFarTerm c K S R B μ κ ζ v G σ τ jl := by
  obtain ⟨ht0, ht1⟩ := hd.farShare_mem
  obtain ⟨_, _, hdeg⟩ := hd.scalars.degrees
  have hper : ∀ jl : ℕ × ℕ,
      -((if S.degNear < max jl.1 jl.2 then
            (∑ n ∈ R.yModes, if (n ∉ S.resolved ∨ S.degHigh < max jl.1 jl.2) then
              symSq (fun a b => B.coef K (fun p => CellScalars.yFolded c K S κ ζ v G n p a b) jl.1 jl.2)
                  / S.symWeight n jl.1 jl.2
                + antiSq (fun a b => B.coef K (fun p => CellScalars.yFolded c K S κ ζ v G n p a b) jl.1 jl.2)
                  / S.antiWeight n jl.1 jl.2
              else 0)
            + ∑ n ∈ S.resolved,
                vecSq (fun a => B.coef K (fun p => CellScalars.yVelocity c K S v G n p a) jl.1 jl.2)
                  / S.velWeight n jl.1 jl.2
          else 0) / R.farShare)
        - (if S.degNear < max jl.1 jl.2 then
          (∑ n' ∈ S.resolved ∪ S.band,
            (CellScalars.sigmaWeightedPair
              (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n' p i q) jl.1 jl.2)
              (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n' p i q) jl.1 jl.2)
              (S.symWeight n' jl.1 jl.2) (S.antiWeight n' jl.1 jl.2)).re)
          + ∑ n' ∈ S.resolved,
            vecSq (fun i => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingVelocity c K R a n' p i) jl.1 jl.2)
              / S.velWeight n' jl.1 jl.2
          else 0) / (1 - R.farShare)
      ≤ CellScalars.sharpFarTerm c K S R B μ κ ζ v G σ τ jl := by
    intro jl
    unfold CellScalars.sharpFarTerm
    by_cases hf : S.degNear < max jl.1 jl.2
    · have hlt : S.degHigh < max jl.1 jl.2 := lt_of_le_of_lt (by omega) hf
      have hc : ∀ n : ℤ, n ∉ S.resolved ∨ S.degHigh < max jl.1 jl.2 := fun _ => Or.inr hlt
      simp only [hf, ite_true]
      have sS := Finset.sum_le_sum fun (n : ℤ) (_ : n ∈ R.yModes) => (show
          -((symSq (fun a b => B.coef K (fun p => CellScalars.yFolded c K S κ ζ v G n p a b) jl.1 jl.2)
                  / S.symWeight n jl.1 jl.2
                + antiSq (fun a b => B.coef K (fun p => CellScalars.yFolded c K S κ ζ v G n p a b) jl.1 jl.2)
                  / S.antiWeight n jl.1 jl.2) / R.farShare)
            - (if n ∈ S.resolved ∪ S.band then
              (CellScalars.sigmaWeightedPair
                (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n p i q) jl.1 jl.2)
                (fun i q => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingFolded c K S R a n p i q) jl.1 jl.2)
                (S.symWeight n jl.1 jl.2) (S.antiWeight n jl.1 jl.2)).re / (1 - R.farShare) else 0)
          ≤ CellScalars.sharpStrainTerm c K S R B μ κ ζ v G σ n jl.1 jl.2 by
        unfold CellScalars.sharpStrainTerm
        rw [ite_eq_left (hc n)]
        exact strain_far (sym_pos hd (hc n)) (anti_pos hd (hc n)) ht0 ht1 (σ n jl.1 jl.2) _ _ _)
      have sV := Finset.sum_le_sum fun (n : ℤ) (hn : n ∈ S.resolved) => (show
          -(vecSq (fun a => B.coef K (fun p => CellScalars.yVelocity c K S v G n p a) jl.1 jl.2)
                  / S.velWeight n jl.1 jl.2 / R.farShare)
            - vecSq (fun i => ∑ a ∈ R.rowSet, ((μ a : ℝ) : ℂ) * B.coef K (fun p => CellScalars.rowCouplingVelocity c K R a n p i) jl.1 jl.2)
              / S.velWeight n jl.1 jl.2 / (1 - R.farShare)
          ≤ CellScalars.sharpVelocityTerm c K S R B μ v G τ n jl.1 jl.2 by
        unfold CellScalars.sharpVelocityTerm
        rw [ite_eq_left hlt.le]
        exact vel_far (vel_pos hd hn hlt.le) ht0 ht1 (τ n jl.1 jl.2) _ _)
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at sS sV
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hd.yModes_contain] at sS
      simp only [← Finset.sum_div] at sS sV
      simp only [hc, ↓reduceIte]
      rw [add_div, add_div]
      linarith
    · simp only [hf, ite_false, zero_div, neg_zero, sub_zero, le_refl]
  have hsN := ((hsY.div_const R.farShare).neg).sub (hsW.div_const (1 - R.farShare))
  have hle := hsN.tsum_le_tsum hper hsF
  have e1 := Summable.tsum_sub ((hsY.div_const R.farShare).neg) (hsW.div_const (1 - R.farShare))
  rw [tsum_neg, tsum_div_const, tsum_div_const] at e1
  unfold CellScalars.farWeighted CellScalars.rowSquareFar
  linarith

end CellFormBoundInternal

theorem cellModeBound_of_sharp (h : CellSharpBoundStatement) : CellModeBoundStatement := by
  intro α hα1 hα2 k N c hc K S B Cl slots R hd hax x hx ζ μ hμ0
  obtain ⟨σ, τ, hsF, hsY, hsW, hmain⟩ := h α hα1 hα2 c hc K S B Cl R hd hax x hx ζ μ hμ0
  have hN := CellFormBoundInternal.near_bound hd x.2.2.2.1 ζ x.1 x.2.1 μ σ τ
  have hF := CellFormBoundInternal.far_bound' hd x.2.2.2.1 ζ x.1 x.2.1 μ σ τ hsF hsY hsW
  unfold CellScalars.sharpForm at hmain
  linarith

theorem cellFormBound_of_sharp (h1 : CellDensityModesStatement) (h5 : CellSharpBoundStatement) :
    CellFormBoundStatement :=
  cellFormBound_of_modes h1 (cellModeBound_of_sharp h5)

end CellAnalysis

end CellCert

end Breakdown
