/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.UnresolvedRowClassSt
public import NavierStokes.Unforced.FracCell.SharpYChargeRegular

/-!
# Partial sums of the unresolved charge are integrable and below the full charge

## Motivation

The cross term between the rows of a cell and the unresolved angular modes of a perturbation
is bounded with the help of a charge: the integral over the cell of a series over the
unresolved modes. The pointwise estimate handles finitely many modes at a time. This module
proves that the density of every finite partial sum is integrable on the cell and that its
integral is at most the full charge. It serves the analogue with fractional dissipation, in
the bound for one cell (question `unforced`).

## The idea

The density of an unresolved mode `n` is `∑ᵢ 2 wᵢ (aᵢ² · curlSq G_n + bᵢ² · vecSq v_n)`,
with the class weights `wᵢ = rowWeight i > 0` and the deviations `aᵢ = velocityDev i p`,
`bᵢ = curlDev i p`; for the other modes it is zero. So it is nonnegative. The regularity of
the charge (`chargeRegular`) gives that `r` times each density is integrable on the
rectangle, that the integrals are summable, and that the charge is their sum. A finite sum
of nonnegative terms is at most the sum of the series.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.unresolvedChargeFinite_holds`:
  `UnresolvedChargeFiniteStatement` holds. For `1 < α < 5/4`, data with `IsFormData α c`,
  `IsCellData α c K S B Cl R` and `IsAxisymmetricWeight c K`, every admissible tuple `x` and
  every finite set `F` of integers, the function `r · ∑_{n ∈ F} unresolvedChargePoint n` is
  integrable on the rectangle of the cell, and its integral is at most
  `unresolvedRowCharge c K S Cl x`.
* **general lemma**
  `Breakdown.CellCert.CellAnalysis.UnresolvedChargeFinite.Internal.density_nonneg`: if all class
  weights are positive, the density `rowChargeDensity` is nonnegative.

## Relations

The statement and the density `unresolvedChargePoint` are defined in
`NavierStokes.Unforced.FracCell.UnresolvedRowClassSt`. The proof uses
`Breakdown.CellCert.CellAnalysis.chargeRegular` of
`NavierStokes.Unforced.FracCell.SharpYChargeRegular`. The theorem is the fourth hypothesis
of `Breakdown.CellCert.CellAnalysis.unresolvedRowClass_of`. The two are composed in
`Breakdown.CellCert.CellAnalysis.unresolvedRowClass_holds` in
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`.

The module uses the shared lemma `Breakdown.CellCert.CellAnalysis.rect_meas` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

## What stays open

Nothing: the statement is proved for all data of the stated class.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly SharpParts

namespace UnresolvedChargeFinite.Internal

theorem density_nonneg {k N : ℕ} (c : FracCellData k N) (S : CellScalars) (Cl : CellClasses)
    (x : FieldTuple k) (hw : ∀ i, 0 < Cl.rowWeight i) (n : ℤ) (p : ℝ × ℝ) :
    0 ≤ rowChargeDensity c S x Cl n p := by
  unfold rowChargeDensity
  split_ifs
  · exact le_rfl
  · refine Finset.sum_nonneg fun i _ => ?_
    have h0 := (hw i).le
    have hc : 0 ≤ curlSq (fun a b => gradMode c.order n x.2.1 a b p) := by unfold curlSq; positivity
    have hv : 0 ≤ vecSq (modeVec c.order n x.1 p.1 p.2) := by unfold vecSq; positivity
    positivity

end UnresolvedChargeFinite.Internal

open UnresolvedChargeFinite.Internal

theorem unresolvedChargeFinite_holds : UnresolvedChargeFiniteStatement := by
  intro α h1 h2 k N c hc K S B Cl slots R hd hw x hx F
  obtain ⟨-, hI, -, -, hS, -, hE⟩ := chargeRegular α h1 h2 c hc K S B Cl R hd hw x hx
  have hK : IsCellBox K := hd.box
  have hfun : (fun p : ℝ × ℝ => p.1 * ∑ n ∈ F, CellScalars.unresolvedChargePoint c S Cl x n p)
      = fun p => ∑ n ∈ F, p.1 * rowChargeDensity c S x Cl n p := by
    funext p
    rw [Finset.mul_sum]
    rfl
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 * ∑ n ∈ F, CellScalars.unresolvedChargePoint c S Cl x n p)
      K.rect := by
    rw [hfun]
    exact integrable_finsetSum _ fun n _ => hI n
  refine ⟨hint, ?_⟩
  rw [hfun, integral_finsetSum _ fun n _ => hI n, hE]
  refine Summable.sum_le_tsum F (fun n _ => ?_) hS
  refine setIntegral_nonneg (rect_meas K) fun p hp => ?_
  have hp1 : 0 ≤ p.1 := le_trans hK.r_order.1 hp.1.1
  exact mul_nonneg hp1 (density_nonneg c S Cl x (fun i => (hd.class_weights_pos i).2) n p)

end Breakdown.CellCert.CellAnalysis
