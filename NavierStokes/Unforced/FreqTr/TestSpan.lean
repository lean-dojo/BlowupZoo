/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
import PDE.Analysis.Complex.Definitions

/-!
# Every element of the span of test symbols is the symbol of a test field

## Motivation

The dense subspace of the realization is the linear span `testSpan` of the symbols of test
fields. The notion of a realization asks that each of its elements is itself the symbol of a
test field (field `test_spec` of `Breakdown.Realization`), because the transfer theorem
produces initial data in this subspace and the data must be a smooth field with compact
support. The module serves the realization of the equations on the Fourier side (step 1 of
the chain; question `unforced`). Every headline chain reaches it.

## The idea

Test fields form a vector space: sums and scalar multiples of smooth, compactly supported,
divergence-free fields are of the same kind, and zero is a test field. A test field is a decay
field, and the embedding is linear on decay fields. So the set of symbols of test fields is
closed under addition and scalar multiplication and contains zero. An induction over the span
gives the claim.

## Main results

* **all** `Breakdown.Freq.testSpanSpec`: if `EmbedLinear` holds, then for every `x` in
  `testSpan` there is a test field `φ` with `embedX φ = x` (`TestSpanSpec`).

The other five declarations are private.

## Relations

`NavierStokes.Unforced.FreqTr.EmbedNorm` proves the hypothesis `Breakdown.Freq.EmbedLinear`.
`NavierStokes.Unforced.FreqTr.Realization` closes the theorem as
`Breakdown.Freq.testSpan_holds`, which 24 modules use; it supplies the field `test_spec` of
`Breakdown.Freq.realization`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypothesis.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

/-- If `EmbedLinear` holds, then for every `x` in `testSpan` there is a test field `φ` with
`embedX φ = x` (`TestSpanSpec`). `EmbedLinear` says that `embedX` respects sums, differences and
real multiples of decay fields. -/
theorem testSpanSpec (h1 : EmbedLinear) :
    TestSpanSpec := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hy
  | zero =>
    refine ⟨0, isTest_zero, ?_⟩
    have h := h1.2.1 0 0 (isDecayField_of_isTestField isTest_zero) (isDecayField_of_isTestField isTest_zero)
    rw [sub_zero, sub_self] at h
    exact h
  | add a b _ _ ha hb =>
    obtain ⟨φ, hφ, rfl⟩ := ha
    obtain ⟨ψ, hψ, rfl⟩ := hb
    exact ⟨φ + ψ, isTestField_add hφ hψ, h1.1 φ ψ (isDecayField_of_isTestField hφ) (isDecayField_of_isTestField hψ)⟩
  | smul c a _ ha =>
    obtain ⟨φ, hφ, rfl⟩ := ha
    exact ⟨c • φ, isTestField_smul c hφ, h1.2.2 c φ (isDecayField_of_isTestField hφ)⟩

end Breakdown.Freq
