/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.Notation

public import Euler.Analysis.Smooth.TimeField.Basic
public import Euler.Analysis.Smooth.Limit
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Finite-energy truncation families

The Clay-type class `Euler.EulerExistenceAndSmoothnessR3` bounds neither `v` nor `∇v` on all of
`ℝ³`, so its particle paths are not known to exist on a whole time interval.
`Euler.Comparator.Recovery.CompactVorticity` therefore follows the flows of truncations of `v`.
The structure `Euler.ComparatorBridge.FiniteEnergyTruncationFamily` records what that argument
needs from them: for every radius `R > 0`, a smooth time field on `[0, 1]` that is divergence
free, lies in `L²` with energy bounded uniformly in `R`, and equals `v` on the open ball of radius
`R`. `Euler.EulerExistenceAndSmoothnessR3.finiteEnergyTruncationFamily` builds one from the
radial-potential truncation.

## Main definitions

* `Euler.ComparatorBridge.FiniteEnergyTruncationFamily`: the truncations at all radii, with a
  common energy bound

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/
public section

noncomputable section

open Set MeasureTheory EulerSmoothLimit
open scoped ContDiff

namespace Euler.ComparatorBridge

/-- A family of smooth bounded truncations on a fixed unit time interval,
with uniform kinetic energy and agreement inside the prescribed radius. -/
structure FiniteEnergyTruncationFamily (v : ℝ^3 → ℝ → ℝ^3) where
  /-- The truncation at radius `R`, as a smooth time-dependent field on `[0,1]`. -/
  coefficient : ℝ → SmoothTimeField (Icc (0 : ℝ) 1) ℝ^3 ℝ^3
  /-- The uniform bound on the kinetic energy. -/
  energy : ℝ
  /-- Each truncation is divergence free. -/
  divergence : ∀ R, 0 < R → ∀ t x,
    EulerSmoothLimit.divergence ((coefficient R).field t : ℝ^3 → ℝ^3) x = 0
  /-- Each truncation lies in `L²`. -/
  memLp : ∀ R, 0 < R → ∀ t, MemLp ((coefficient R).field t : ℝ^3 → ℝ^3) 2 volume
  /-- The kinetic energy of every truncation is at most `energy`. -/
  energy_bound : ∀ R, 0 < R → ∀ t,
    (∫ x, ‖(coefficient R).field t x‖ ^ 2) ≤ energy
  /-- The truncation at radius `R` agrees with `v` on the ball of radius `R`. -/
  agrees : ∀ R, 0 < R → ∀ t : Icc (0 : ℝ) 1, ∀ x, ‖x‖ < R →
    (coefficient R).field t x = v x t

end Euler.ComparatorBridge
