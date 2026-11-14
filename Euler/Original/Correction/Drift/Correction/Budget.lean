/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Correction.Restriction.Budget
public import Euler.Analysis.Sobolev.Transport.Drift.Norm

/-!
# Correction data with a separate drift budget

A `Budget` records the data of the correction problem in §3.6: the coefficient bounds of
the background, bounded by `Pᶜ R₀ⁿ (n!)²`, and the separate small envelope `B₀` for the
transport drift. Restricting to a subinterval keeps all bounds and constants.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.DriftCorrectionBudget

open Set Euler.CorrectionOperators Euler.CorrectionEnergyData Euler.QuadraticSource
  Euler.SobolevDriftNorm Euler.FunctionalVelocity Euler.SobolevTransport

variable (period : ℝ) [Fact (0 < period)]

/-- The full coefficient budget is retained, while the small drift has its own envelope. -/
structure Budget {q : ℕ} {T : ℝ} (hq : 6 ≤ q + 1)
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (N : ℕ) (R : C(Icc (0 : ℝ) T, ℝ)) where
  /-- All full-velocity and coefficient norms, including the residual, are data bounds. -/
  full : SpatialBudget period hq D N R
  /-- The smaller bound used in the shrinking-radius slope. -/
  drift : ℝ
  /-- A norm envelope is nonnegative. -/
  drift_nonneg : 0 ≤ drift
  /-- The weighted norm of the four-component background drift. -/
  drift_bound : ∀ t, weightedDriftNorm period 6 N (R t)
    (velocityMap (velocityComponents D.κ D.direction)) (D.approximation t) ≤ drift

/-- Restricting the time interval preserves both norm bounds and all constants. -/
@[expose] def Budget.restrict {q : ℕ} {T S : ℝ} {hq : 6 ≤ q + 1}
    {D : CorrectionData period (q + 1) (Icc (0 : ℝ) S)}
    {N : ℕ} {R : C(Icc (0 : ℝ) S, ℝ)}
    (B : Budget period hq D N R) (hTS : T ≤ S) :
    Budget period hq (D.comp period (timeInclusion hTS)) N (R.comp (timeInclusion hTS)) where
  full := Euler.CorrectionBudgetRestriction.SpatialBudget.restrict period B.full hTS
  drift := B.drift
  drift_nonneg := B.drift_nonneg
  drift_bound t := B.drift_bound (timeInclusion hTS t)

end Euler.DriftCorrectionBudget
