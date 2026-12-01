/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Approximation.Splines.HermiteFactorIntegerControls
public import DeGregorio.Certificates.SlopeResidual.Data

/-!
# Exact integer checks for the two weight factors

For `κ = 1/q`, center `c/800`, and panel `i`, put `t = i-c`.
Multiplication by `2400*q*2^66` clears every denominator in the
candidate Bernstein controls and their certified slope-error radii.
The error numerator comes from the profile's checked residual budget.

The shared Hermite factor library supplies the integer algebra and its exact
decoding for arbitrary mesh and data denominators. `integerFactorUpper` feeds it
the frozen values, candidate slopes, and error budget, `FactorPanelCheck` asks
for the resulting controls to be nonpositive, with strict endpoint controls inside
the region, and `Checks` verifies these signs.
-/

@[expose] public section

namespace DeGregorio.Profiles.FactorCertificate

open GlobalReplay CAS.Splines

/-- The integer upper control for the stored values and slope candidates. -/
def integerFactorUpper (q center : ℤ) (i : ℕ) (k : Fin 4) : ℤ :=
  hermiteFactorNumerator 800 q ((i : ℤ) - center) (valueInteger i) (valueInteger (i + 1))
    (slopeInteger i) (slopeInteger (i + 1)) residualBudget k

/-- All four controls are nonpositive, with strict endpoint controls inside the region. -/
def FactorPanelCheck (q center : ℤ) (first last i : ℕ) : Prop :=
  (∀ k : Fin 4, integerFactorUpper q center i k ≤ 0) ∧
    (first < i → integerFactorUpper q center i 0 < 0) ∧
    (i + 1 < last → integerFactorUpper q center i 3 < 0)

instance (q center : ℤ) (first last i : ℕ) :
    Decidable (FactorPanelCheck q center first last i) := by
  unfold FactorPanelCheck
  infer_instance

end DeGregorio.Profiles.FactorCertificate
