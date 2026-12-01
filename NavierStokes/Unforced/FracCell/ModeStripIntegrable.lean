/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.RelStream
public import NavierStokes.Unforced.FracCell.ModeRectIntegrable
public import PDE.Analysis.Order.MinMax

/-!
# Velocity and gradient modes are integrable on strips that start at the axis

## Motivation

Stream values and fluxes of a field are integrals of its modes over strips
`[0, R] × [z₁, z₂]`, without a weight. This module proves that the velocity and gradient modes
of a field of second order are integrable there (`ModeStripIntegrableStatement`). It serves
the analogue with fractional dissipation (question `unforced`), and the cell layer of the
unforced chain reaches it too.

## The idea

A strip `[0, R] × [z₁, z₂]` lies in `[0, R] × [-Z, Z]` with `Z = |z₁| + |z₂|`. On such a set
the angular integral of a kernel applied to a function in `L⁶` is integrable. The velocity is
in `L⁶`, and the gradient times a smooth cutoff is in `L⁶` by the Sobolev inequality; the
cutoff is `1` on the bounded set.

## Main results

* **all** `Breakdown.CellCert.CellFormula.modeStripIntegrable`: `ModeStripIntegrableStatement`
  holds: for a field of second order, every `n` and all real `R`, `z₁`, `z₂`, the modes
  `modeVec m n v · · a` and `gradMode m n G a b` are integrable on `[0, R] × [z₁, z₂]`.

## Relations

`Breakdown.CellCert.CellFormula.ModeStripIntegrableStatement` is defined in
`NavierStokes.Unforced.FracCell.RelStream`. The proof uses
`Breakdown.FracInternal.ModeRectIntegrable.six_int` and
`Breakdown.FracInternal.ModeRectIntegrable.op_six`. The result is used by
`NavierStokes.Unforced.FracCell.MeshDataAffineModes`,
`NavierStokes.Unforced.FracCell.RadialAxisCross`,
`NavierStokes.Unforced.FracCell.SegmentModesGradient`, `NavierStokes.Unforced.FracCell.StripTrace`
and `NavierStokes.Unforced.FracCell.CellAnalysisAssembly`.

The module uses the shared lemmas `PDE.Analysis.Icc_prod_Icc_subset_prod_Icc_abs` of
`PDE.Analysis.Order.MinMax`.

## What stays open

Nothing: the statement is proved for every field of second order.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.FracInternal.ModeStripIntegrable

open Set Real

end Breakdown.FracInternal.ModeStripIntegrable

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis
open Set Real
open Breakdown.FracInternal.ModeRectIntegrable Breakdown.FracInternal.ModeHeightAxis
open Breakdown.FracInternal.ModeStripIntegrable
open Breakdown.CellCert.CellAnalysis.LowEntry.Internal

theorem modeStripIntegrable : ModeStripIntegrableStatement := by
  intro m v G H hs n R z₁ z₂
  set Z : ℝ := |z₁| + |z₂| with hZ
  have hsub := Icc_prod_Icc_subset_prod_Icc_abs R z₁ z₂
  have hSm : MeasurableSet (Icc (0 : ℝ) R ×ˢ Icc z₁ z₂) := measurableSet_Icc.prod measurableSet_Icc
  constructor
  · intro a
    have hint := IntegrableOn.mono_set ((six_int R Z hs.velocity_six (velKernel m n a) (velKernel_cont m n a)
      (velKernel_bound m n a)).const_mul (1 / (2 * π) : ℂ)) hsub
    refine IntegrableOn.congr_fun hint (fun p _ => ?_) hSm
    rw [modeVec_eq]
  · intro a b
    set ρ : ℝ := 2 * |R| + |Z| + 1 with hρ
    have hρ0 : 0 < ρ := by positivity
    have hχ : IsTestScalar (radialCutoff ρ) := ⟨contDiff_radialCutoff hρ0, hasCompactSupport_radialCutoff hρ0⟩
    have hχ1 : ∀ y, |radialCutoff ρ y| ≤ 1 := fun y => by
      rw [abs_of_nonneg (radialCutoff_nonneg ρ y)]
      exact radialCutoff_le_one ρ y
    have h6 := op_six hs hχ hχ1
    have hint := IntegrableOn.mono_set ((six_int R Z h6 (gradKernel m n a b) (gradKernel_cont m n a b)
      (gradKernel_bound m n a b)).const_mul (1 / (2 * π) : ℂ)) hsub
    refine IntegrableOn.congr_fun hint (fun p hp => ?_) hSm
    rw [gradMode_eq]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
    have hp' := hsub hp
    have hn : ‖cylPoint p.1 θ p.2‖ ≤ ρ := by
      refine (CellAnalysis.cyl_norm _ _ _).trans ?_
      have h1 : |p.1| ≤ |R| := by rw [abs_of_nonneg hp'.1.1]; exact hp'.1.2.trans (le_abs_self _)
      have h2 : |p.2| ≤ |Z| :=
        abs_le.2 ⟨by linarith [hp'.2.1, le_abs_self Z, neg_abs_le Z], hp'.2.2.trans (le_abs_self _)⟩
      rw [hρ]
      linarith
    simp only [radialCutoff_eq_one hρ0 hn, one_smul]

end Breakdown.CellCert.CellFormula
