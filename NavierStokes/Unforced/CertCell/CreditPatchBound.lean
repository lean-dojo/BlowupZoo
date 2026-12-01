/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeCreditStatements
public import NavierStokes.Unforced.CertCell.PatchEntryLinks

/-!
# The credit bound of one patch

A credit patch carries a matrix `credit`, and the tree may count `credit(data)` as a gain if it is
at most a charged integral of the velocity mode over the patch. The main result is
`Breakdown.CertCell.Bridge.creditPatchBound`: `PatchCreditHolds`, `StripMomentTraceHolds`,
`TraceHeightHolds` and `ModeHeightDerivHolds` together give `CreditPatchBoundHolds`. That
proposition is the bound for every patch with `IsCreditPatch` and every perturbation with the
reflection symmetry. `NavierStokes.Unforced.CertCell.CellLayerPartProofs` supplies the four
hypotheses.

## Motivation

A credit patch carries a matrix `credit` and a positive definite matrix `testForm` that
dominates a weighted Dirichlet form of its test functions. A condition of the patch says that
`credit` is at most the inverse of `testForm`, composed with the trace map. Why may the tree
count `credit(data)` as a gain? Because it is at most a charged integral of the velocity mode
over the patch. This module proves that bound. It serves the bound of the credit leaves in
the cell layer (question `unforced`).

## The idea

The data of a patch are moments, over the segments of the patch, of the trace at `z = 0` of
the axial velocity mode. By the condition `trace_expansion` of a patch, the trace map sends
the data to the integrals of that trace against `r` times the test functions on the bottom
of the patch (`patchTrace`). The statement `PatchCreditHolds` bounds the inverse test form of
these integrals by `∫_patch charge |v_ξ|² r`: it is the trace inequality on the patch, with the
weight `charge` on the velocity and `1/charge` on the Dirichlet integral of the test function,
in matrix form. The condition `credit_le` of the patch concludes.

## Main results

* **all** `Breakdown.CertCell.Bridge.creditPatchBound`: if `PatchCreditHolds`,
  `StripMomentTraceHolds`, `TraceHeightHolds` and `ModeHeightDerivHolds` hold, then
  `CreditPatchBoundHolds` holds: for every patch `R` with `IsCreditPatch R` and every
  perturbation with the reflection symmetry, `quadForm R.credit (R.data v G)` is at most the
  integral over `R.region` of `R.charge p · |modeVel (flipLabel R.label) v 0 (planePoint p)|² · r`.
* **construction** `Breakdown.CertCell.Bridge.Internal.CreditPatchBound.toEntry`,
  `Breakdown.CertCell.Bridge.Internal.CreditPatchBound.toEntry_valid`: a credit patch as a patch
  entry with no factor rows and the zero credit matrix; it satisfies `IsPatchEntry` when the
  patch satisfies `IsCreditPatch`.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.CreditPatchBound.quadForm_zero`,
  `Breakdown.CertCell.Bridge.Internal.CreditPatchBound.realQuadForm_zero`: the forms of the
  zero matrix vanish.

## Relations

`Breakdown.CertCell.Bridge.CreditPatchBoundHolds` is defined in
`NavierStokes.Unforced.CertCell.BridgeCreditStatements`. The identification of the trace data
is `Breakdown.CertCell.Bridge.Internal.PatchEntryLinks.trace_data`
(`NavierStokes.Unforced.CertCell.PatchEntryLinks`). `Breakdown.CertCell.creditPatchBound_closed`
(`NavierStokes.Unforced.CertCell.CellLayerPartProofs`) supplies the four hypotheses, with
`Breakdown.CertCell.Bridge.patchCredit` for the first.

## What stays open

The four hypotheses are proved in their own modules. That a patch satisfies `IsCreditPatch`,
in particular the conditions `form_bound` and `credit_le`, is a condition on the data of a
cell system.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown.CertCell.Bridge

namespace Internal.CreditPatchBound

def toEntry (R : CreditPatch) : PatchEntry where
  label := R.label
  inner := R.inner
  outer := R.outer
  height := R.height
  charge := R.charge
  chargeLower := R.chargeLower
  chargeUpper := R.chargeUpper
  testCount := R.testCount
  test := R.test
  testSlope := R.testSlope
  testForm := R.testForm
  segmentCount := R.segmentCount
  segment := R.segment
  dataCount := R.dataCount
  dataOf := R.dataOf
  traceMap := R.traceMap
  factorRows := 0
  factor := 0
  factorSlack := 0
  credit := 0

theorem quadForm_zero {n : Type*} [Fintype n] (x : n → ℂ) :
    Coupling.quadForm (0 : Matrix n n ℂ) x = 0 := by
  simp [Coupling.quadForm]

theorem realQuadForm_zero {n : Type*} [Fintype n] (x : n → ℂ) :
    Coupling.realQuadForm (0 : Matrix n n ℝ) x = 0 := by
  simp [Coupling.realQuadForm]

theorem toEntry_valid (R : CreditPatch) (hR : IsCreditPatch R) : IsPatchEntry (toEntry R) where
  inner_pos := hR.inner_pos
  inner_lt_outer := hR.inner_lt_outer
  height_pos := hR.height_pos
  charge_measurable := hR.charge_measurable
  charge_lower_pos := hR.charge_lower_pos
  charge_between := hR.charge_between
  test_slope_bound := hR.test_slope_bound
  test_sides := hR.test_sides
  test_top := hR.test_top
  segments := hR.segments
  segments_cover := hR.segments_cover
  segments_disjoint := hR.segments_disjoint
  segments_inside := hR.segments_inside
  trace_expansion := hR.trace_expansion
  form_posDef := hR.form_posDef
  form_bound := hR.form_bound
  slack_nonneg := le_refl 0
  factor_bound := by
    have e : ((1 + (toEntry R).factorSlack) • (1 : Matrix (Fin (toEntry R).factorRows)
        (Fin (toEntry R).factorRows) ℝ) - (toEntry R).factor * (toEntry R).testForm
          * (toEntry R).factorᵀ) = 0 := by
      ext i
      exact i.elim0
    rw [e]
    exact PosSemidef.zero
  credit_le := fun g => by
    have e : ((toEntry R).factor * (toEntry R).traceMap)ᵀ * ((toEntry R).factor * (toEntry R).traceMap)
        = 0 := by
      show ((0 : Matrix (Fin 0) (Fin R.testCount) ℝ) * R.traceMap)ᵀ
        * ((0 : Matrix (Fin 0) (Fin R.testCount) ℝ) * R.traceMap) = 0
      simp
    rw [e, realQuadForm_zero, zero_div]
    exact (quadForm_zero g).le

end Internal.CreditPatchBound

open Internal.CreditPatchBound in
/-- Four propositions give the bound of the credit form of a patch by a charged integral of the
velocity mode. If `PatchCreditHolds`, `StripMomentTraceHolds`, `TraceHeightHolds` and
`ModeHeightDerivHolds` hold, then for every patch `R` with `IsCreditPatch R` and every perturbation
with the reflection symmetry, `Coupling.quadForm R.credit (R.data v G)` is at most the integral over
the patch of `R.charge p * |modeVel (flipLabel R.label) v 0 (planePoint p)|² * r`. The proof bounds
the credit form by the inverse test form of the trace data (`credit_le`), rewrites the trace data as
the integrals `patchTrace` by `Breakdown.CertCell.Bridge.Internal.PatchEntryLinks.trace_data`, and
applies `PatchCreditHolds`. -/
theorem creditPatchBound (hC : PatchCreditHolds) (hS : StripMomentTraceHolds) (hT : TraceHeightHolds)
    (hD : ModeHeightDerivHolds) : CreditPatchBoundHolds := by
  intro R hR Γ P v G H g hp hflip
  have key := Internal.PatchEntryLinks.trace_data hS hT hD (toEntry R) (toEntry_valid R hR) hp
  have htr : R.traceData (R.data v G) =
      fun i => patchTrace R.label v G R.inner R.outer R.height (fun p => (R.test i p : ℂ)) := by
    refine Eq.trans ?_ key
    funext i
    simp only [CreditPatch.traceData, Matrix.mulVec, dotProduct]
    rfl
  calc Coupling.quadForm R.credit (R.data v G)
      ≤ Coupling.realQuadForm R.testForm⁻¹ (R.traceData (R.data v G)) := hR.credit_le _
    _ = Coupling.realQuadForm R.testForm⁻¹
          (fun i => patchTrace R.label v G R.inner R.outer R.height (fun p => (R.test i p : ℂ))) := by
        rw [htr]
    _ ≤ ∫ p in patch R.inner R.outer R.height,
          R.charge p * cnormSq (modeVel (flipLabel R.label) v 0 (planePoint p)) * p.1 :=
        hC Γ P v G H g hp hflip R.label R.inner R.outer R.height R.charge R.test R.testSlope
          R.testForm hR.inner_pos hR.inner_lt_outer hR.height_pos hR.charge_measurable
          ⟨R.chargeLower, hR.charge_lower_pos, fun p => (hR.charge_between p).1⟩
          ⟨R.chargeUpper, fun p => (hR.charge_between p).2⟩ hR.test_slope_bound hR.test_sides
          hR.test_top hR.form_posDef hR.form_bound
    _ = ∫ p in R.region, R.charge p * cnormSq (modeVel (flipLabel R.label) v 0 (planePoint p)) * p.1 := rfl

end Breakdown.CertCell.Bridge
