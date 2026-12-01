/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SharpYSharpSupremum
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis
import PDE.Analysis.Scalar.Powers.Basic

/-!
# The wave sum on a circle is bounded below, from its strain part and its coupling part

## Motivation

The form of a cell contains a double sum over angular modes: the unresolved part of a
perturbation is paired with itself through the modes of the model. The bound for one cell
needs, on almost every circle, a lower bound of this sum by sums of squares of the modes with
the sup bounds of the model as factors. This module splits the sum into three parts and
derives the bound from a bound for each. It serves the analogue with fractional dissipation
(the bound for one cell of the fractional cell system), and the cell layer of the unforced
chain reaches it too (question `unforced`).

## The idea

The term of the modes `n`, `n'` is `pairWave`: the curl of the mode `n` against the strain
mode `n - n'` of the model applied to the curl of the mode `n'` (`strainWave`), plus two
coupling terms with the modes of the gradient of the curl of the model (`couplingWave`). The
coupling part is split again into the diagonal `n' = n`, which sees only the mean over the
circle of the model, and the rest (`offWave`). The loss `supDensity` splits in the same way
into `strainBound · |curl|²`, `meanLoss` and `waveLoss`. The proofs here only add the three
bounds and check that the sums converge, given that the squares of the modes are summable.

## Main results

* **definition** `Breakdown.CellCert.CellAnalysis.SharpCircleBoundParts.strainWave`,
  `Breakdown.CellCert.CellAnalysis.SharpCircleBoundParts.couplingWave`,
  `Breakdown.CellCert.CellAnalysis.SharpCircleBoundParts.offWave`: the strain part and the
  coupling part of the term `(n, n')` at a point `(r, z)`, and the coupling part with the
  diagonal removed.
* **definition** `Breakdown.CellCert.CellAnalysis.SharpCircleBoundParts.meanLoss`,
  `Breakdown.CellCert.CellAnalysis.SharpCircleBoundParts.waveLoss`,
  `Breakdown.CellCert.CellAnalysis.SharpCircleBoundParts.couplingLoss`: the losses
  `√(7/2) · meanGradBound · √(∑|s|²) · √(∑|v|²)` and
  `½ √(7/2) · waveGradBound · (ℓ ∑|s|² + ∑|v|² / ℓ)` of one mode, with `s`, `v` the unresolved
  parts of the gradient mode and of the velocity mode and `ℓ` the split length, and their sum.
* **definition** `Breakdown.CellCert.CellAnalysis.SharpCircleMeanStatement`,
  `Breakdown.CellCert.CellAnalysis.SharpCircleWaveStatement`,
  `Breakdown.CellCert.CellAnalysis.SharpCircleStrainStatement`,
  `Breakdown.CellCert.CellAnalysis.SharpCircleCouplingStatement`: for almost every point of
  the rectangle at which the squares of the unresolved modes are summable, the sums of the
  diagonal coupling terms, of the other coupling terms, of the strain terms and of all
  coupling terms converge, and their real parts are at least minus the matching losses (term
  by term for the diagonal terms, for the double sums in the other three statements).
* **all** `Breakdown.CellCert.CellAnalysis.sharpCircleCoupling_of`: `SharpCircleMeanStatement`
  and `SharpCircleWaveStatement` imply `SharpCircleCouplingStatement`.
* **all** `Breakdown.CellCert.CellAnalysis.sharpCircleBound_of`: `SharpCircleStrainStatement`
  and `SharpCircleCouplingStatement` imply `SharpCircleBoundStatement`: under the same
  summability, minus the sum over `n` of `supDensity` is at most the real part of `waveSum`.

The 14 private lemmas are the algebraic splittings and the summability of the losses.

## Relations

The conclusion `Breakdown.CellCert.CellAnalysis.SharpCircleBoundStatement` and the sum
`Breakdown.CellCert.CellAnalysis.SharpSupremumParts.waveSum` are defined in
`NavierStokes.Unforced.FracCell.SharpYSharpSupremum`. The three statements are proved in
`NavierStokes.Unforced.FracCell.SharpCircleMean`, `NavierStokes.Unforced.FracCell.SharpCircleWave`
and `NavierStokes.Unforced.FracCell.SharpCircleStrain`. The two theorems are used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`;
`NavierStokes.Unforced.FracCell.CircleProduct` imports the module.

## What stays open

The three statements on the parts are hypotheses here; this module proves the implications.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly SharpParts SharpSupremumParts

namespace SharpCircleBoundParts

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (x : FieldTuple k)

def strainWave (n n' : ℤ) (p : ℝ × ℝ) : ℂ :=
  -(∑ a : Fin 3, (starRingEnd ℂ) (curlComp (sharpGrad c K S x n p) a) *
      ∑ b : Fin 3, CellScalars.strainMode c (n - n') p a b * curlComp (sharpGrad c K S x n' p) b)

def couplingWave (n n' : ℤ) (p : ℝ × ℝ) : ℂ :=
  (1 / 2 : ℂ) * entryPairing (couplingMap (CellScalars.curlGradMode c (n - n') p) (sharpVel c K S x n' p))
      (sharpGrad c K S x n p)
    + (1 / 2 : ℂ) * entryPairing (sharpGrad c K S x n' p)
      (couplingMap (CellScalars.curlGradMode c (n' - n) p) (sharpVel c K S x n p))

def couplingLoss (n : ℤ) (p : ℝ × ℝ) : ℝ :=
  Exterior.traceFreeConst * S.meanGradBound p * Real.sqrt (sumSq (sharpGrad c K S x n p))
      * Real.sqrt (vecSq (sharpVel c K S x n p))
    + (1 / 2) * Exterior.traceFreeConst * S.waveGradBound p
      * (S.splitLength * sumSq (sharpGrad c K S x n p) + vecSq (sharpVel c K S x n p) / S.splitLength)

def meanLoss (n : ℤ) (p : ℝ × ℝ) : ℝ :=
  Exterior.traceFreeConst * S.meanGradBound p * Real.sqrt (sumSq (sharpGrad c K S x n p))
      * Real.sqrt (vecSq (sharpVel c K S x n p))

def waveLoss (n : ℤ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2) * Exterior.traceFreeConst * S.waveGradBound p
      * (S.splitLength * sumSq (sharpGrad c K S x n p) + vecSq (sharpVel c K S x n p) / S.splitLength)

def offWave (n n' : ℤ) (p : ℝ × ℝ) : ℂ := if n' = n then 0 else couplingWave c K S x n n' p

end SharpCircleBoundParts

open SharpCircleBoundParts

def SharpCircleMeanStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ᵐ p ∂(volume.restrict K.rect), Summable (fun n : ℤ => sumSq (sharpGrad c K S x n p)) →
        Summable (fun n : ℤ => vecSq (sharpVel c K S x n p)) →
        Summable (fun n : ℤ => couplingWave c K S x n n p) ∧
        ∀ n : ℤ, -meanLoss c K S x n p ≤ (couplingWave c K S x n n p).re

def SharpCircleWaveStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ᵐ p ∂(volume.restrict K.rect), Summable (fun n : ℤ => sumSq (sharpGrad c K S x n p)) →
        Summable (fun n : ℤ => vecSq (sharpVel c K S x n p)) →
        (∀ n : ℤ, Summable (fun n' : ℤ => offWave c K S x n n' p)) ∧
        Summable (fun n : ℤ => ∑' n' : ℤ, offWave c K S x n n' p) ∧
        -(∑' n : ℤ, waveLoss c K S x n p) ≤ (∑' n : ℤ, ∑' n' : ℤ, offWave c K S x n n' p).re

def SharpCircleStrainStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ᵐ p ∂(volume.restrict K.rect), Summable (fun n : ℤ => sumSq (sharpGrad c K S x n p)) →
        Summable (fun n : ℤ => vecSq (sharpVel c K S x n p)) →
        (∀ n : ℤ, Summable (fun n' : ℤ => strainWave c K S x n n' p)) ∧
        Summable (fun n : ℤ => ∑' n' : ℤ, strainWave c K S x n n' p) ∧
        -(∑' n : ℤ, S.strainBound p * curlSq (sharpGrad c K S x n p))
          ≤ (∑' n : ℤ, ∑' n' : ℤ, strainWave c K S x n n' p).re

def SharpCircleCouplingStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox) (S : CellScalars) (B : CellBases) (Cl : CellClasses) {slots : ℕ}
      (R : CellRows N slots k), IsCellData α c K S B Cl R → IsAxisymmetricWeight c K →
    ∀ x : FieldTuple k, IsAdmissible c x →
      ∀ᵐ p ∂(volume.restrict K.rect), Summable (fun n : ℤ => sumSq (sharpGrad c K S x n p)) →
        Summable (fun n : ℤ => vecSq (sharpVel c K S x n p)) →
        (∀ n : ℤ, Summable (fun n' : ℤ => couplingWave c K S x n n' p)) ∧
        Summable (fun n : ℤ => ∑' n' : ℤ, couplingWave c K S x n n' p) ∧
        -(∑' n : ℤ, couplingLoss c K S x n p) ≤ (∑' n : ℤ, ∑' n' : ℤ, couplingWave c K S x n n' p).re

namespace SharpCircleBoundParts

variable {k N : ℕ} (c : FracCellData k N) (K : CellBox) (S : CellScalars) (x : FieldTuple k)

private theorem pairWave_split (n n' : ℤ) (p : ℝ × ℝ) :
    pairWave c n n' p (sharpGrad c K S x n p) (sharpVel c K S x n p) (sharpGrad c K S x n' p)
        (sharpVel c K S x n' p)
      = strainWave c K S x n n' p + couplingWave c K S x n n' p := by
  unfold pairWave waveForm strainWave couplingWave
  ring

private theorem supDensity_split (n : ℤ) (p : ℝ × ℝ) :
    supDensity c K S x n p = S.strainBound p * curlSq (sharpGrad c K S x n p) + couplingLoss c K S x n p := by
  unfold supDensity supremumLoss couplingLoss
  ring

theorem meanLoss_summable (p : ℝ × ℝ) (hg : 0 ≤ S.meanGradBound p)
    (hq : Summable (fun n : ℤ => sumSq (sharpGrad c K S x n p)))
    (hv : Summable (fun n : ℤ => vecSq (sharpVel c K S x n p))) :
    Summable (fun n : ℤ => meanLoss c K S x n p) := by
  have hT : 0 ≤ Exterior.traceFreeConst := by unfold Exterior.traceFreeConst; positivity
  have hTg : 0 ≤ Exterior.traceFreeConst * S.meanGradBound p := mul_nonneg hT hg
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) ((hq.add hv).mul_left
    (Exterior.traceFreeConst * S.meanGradBound p))
  · exact mul_nonneg (mul_nonneg hTg (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · unfold meanLoss
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (sqrt_mul_sqrt_le_add _ _ (sumSq_nonneg _) (vecSq_nonneg _)) hTg

private theorem waveLoss_summable (p : ℝ × ℝ)
    (hq : Summable (fun n : ℤ => sumSq (sharpGrad c K S x n p)))
    (hv : Summable (fun n : ℤ => vecSq (sharpVel c K S x n p))) :
    Summable (fun n : ℤ => waveLoss c K S x n p) :=
  ((hq.mul_left S.splitLength).add (hv.div_const S.splitLength)).mul_left _

private theorem couplingLoss_summable (p : ℝ × ℝ) (hg : 0 ≤ S.meanGradBound p)
    (hq : Summable (fun n : ℤ => sumSq (sharpGrad c K S x n p)))
    (hv : Summable (fun n : ℤ => vecSq (sharpVel c K S x n p))) :
    Summable (fun n : ℤ => couplingLoss c K S x n p) :=
  (meanLoss_summable c K S x p hg hq hv).add (waveLoss_summable c K S x p hq hv)

private theorem coupling_split (n n' : ℤ) (p : ℝ × ℝ) :
    couplingWave c K S x n n' p = (if n' = n then couplingWave c K S x n n p else 0) + offWave c K S x n n' p := by
  unfold offWave
  split_ifs with h
  · subst h; simp
  · simp

end SharpCircleBoundParts

theorem sharpCircleCoupling_of (hM : SharpCircleMeanStatement) (hW : SharpCircleWaveStatement) :
    SharpCircleCouplingStatement := by
  intro α h1 h2 k N c hc K S B Cl slots R hd hw x hx
  filter_upwards [hM α h1 h2 c hc K S B Cl R hd hw x hx, hW α h1 h2 c hc K S B Cl R hd hw x hx]
    with p hm hwv hq hv
  obtain ⟨hm1, hm2⟩ := hm hq hv
  obtain ⟨hw1, hw2, hw3⟩ := hwv hq hv
  have hsingle : ∀ n : ℤ, HasSum (fun n' : ℤ => if n' = n then couplingWave c K S x n n p else 0)
      (couplingWave c K S x n n p) := fun n => hasSum_ite_eq n _
  have hfun : ∀ n : ℤ, (fun n' : ℤ => couplingWave c K S x n n' p)
      = fun n' => (if n' = n then couplingWave c K S x n n p else 0) + offWave c K S x n n' p :=
    fun n => funext fun n' => SharpCircleBoundParts.coupling_split c K S x n n' p
  have hin : ∀ n : ℤ, Summable (fun n' : ℤ => couplingWave c K S x n n' p) := by
    intro n; rw [hfun n]; exact (hsingle n).summable.add (hw1 n)
  have hinner : ∀ n : ℤ, ∑' n' : ℤ, couplingWave c K S x n n' p
      = couplingWave c K S x n n p + ∑' n' : ℤ, offWave c K S x n n' p := by
    intro n; rw [hfun n, (hsingle n).summable.tsum_add (hw1 n), (hsingle n).tsum_eq]
  have hout : Summable (fun n : ℤ => couplingWave c K S x n n p + ∑' n' : ℤ, offWave c K S x n n' p) :=
    hm1.add hw2
  have hml := SharpCircleBoundParts.meanLoss_summable c K S x p (hd.scalars.grad_bounds_nonneg p).1 hq hv
  have hwl := SharpCircleBoundParts.waveLoss_summable c K S x p hq hv
  have hre : Summable (fun n : ℤ => (couplingWave c K S x n n p).re) :=
    (Complex.hasSum_re hm1.hasSum).summable
  have hmean : -(∑' n : ℤ, meanLoss c K S x n p) ≤ ∑' n : ℤ, (couplingWave c K S x n n p).re := by
    rw [← tsum_neg]
    exact hml.neg.tsum_le_tsum hm2 hre
  refine ⟨hin, ?_, ?_⟩
  · simp_rw [hinner]; exact hout
  · simp_rw [hinner]
    rw [hm1.tsum_add hw2, Complex.add_re, Complex.re_tsum hm1]
    have hsplit : ∑' n : ℤ, couplingLoss c K S x n p
        = (∑' n : ℤ, meanLoss c K S x n p) + ∑' n : ℤ, waveLoss c K S x n p := by
      rw [← hml.tsum_add hwl]; rfl
    rw [hsplit]
    linarith

theorem sharpCircleBound_of (hS : SharpCircleStrainStatement) (hC : SharpCircleCouplingStatement) :
    SharpCircleBoundStatement := by
  intro α h1 h2 k N c hc K S B Cl slots R hd hw x hx
  filter_upwards [hS α h1 h2 c hc K S B Cl R hd hw x hx, hC α h1 h2 c hc K S B Cl R hd hw x hx]
    with p hs hcp hq hv
  obtain ⟨hs1, hs2, hs3⟩ := hs hq hv
  obtain ⟨hc1, hc2, hc3⟩ := hcp hq hv
  have hcurl : Summable (fun n : ℤ => S.strainBound p * curlSq (sharpGrad c K S x n p)) :=
    (Summable.of_nonneg_of_le (fun n => curlSq_nonneg _)
      (fun n => curlSq_le _) (hq.mul_left 27)).mul_left _
  have hloss := SharpCircleBoundParts.couplingLoss_summable c K S x p
    (hd.scalars.grad_bounds_nonneg p).1 hq hv
  have hW : waveSum c K S x p = (∑' n : ℤ, ∑' n' : ℤ, strainWave c K S x n n' p)
      + ∑' n : ℤ, ∑' n' : ℤ, couplingWave c K S x n n' p := by
    unfold waveSum
    simp_rw [SharpCircleBoundParts.pairWave_split c K S x]
    rw [← hs2.tsum_add hc2]
    exact tsum_congr fun n => (hs1 n).tsum_add (hc1 n)
  have hD : ∑' n : ℤ, supDensity c K S x n p = (∑' n : ℤ, S.strainBound p * curlSq (sharpGrad c K S x n p))
      + ∑' n : ℤ, couplingLoss c K S x n p := by
    rw [← hcurl.tsum_add hloss]
    exact tsum_congr fun n => SharpCircleBoundParts.supDensity_split c K S x n p
  rw [hW, hD, Complex.add_re]
  linarith

end CellAnalysis

end CellCert

end Breakdown
