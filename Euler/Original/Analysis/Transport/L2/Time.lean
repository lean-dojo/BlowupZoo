/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Transport.L2.Bilinear

/-!
# Time-continuous transport operators

A continuous path of velocities `z` in `H^q` gives a continuous path of transport operators
`H¹ → L²`, pointwise equal to the metric-energy operator `transportOperator`.

## Main definitions

* `Euler.TransportL2Time.transportL2Path`: the operator path.

## Main results

* `Euler.TransportL2Time.transportL2Path_apply`: its value at each time.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.TransportL2Time

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.SobolevMetricTransport Euler.SobolevTransport
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A continuous velocity path determines the continuous path of transport operators
`H¹ → L²`. -/
@[expose] def transportL2Path {q : ℕ} (hq : 3 ≤ q) (κ : ℝ) (m : ℝ^3) (T : ℝ)
    (z : C(Icc (0 : ℝ) T, SobolevSpace period q)) :
    C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period) :=
  (Euler.TransportL2Bilinear.transportL2Bilinear period hq
        (velocityComponents κ m)).compLeftContinuous
    ℝ (Icc (0 : ℝ) T) z

/-- At each time, the transport path is the metric-energy operator of the velocity. -/
theorem transportL2Path_apply {q : ℕ} (hq : 3 ≤ q) (κ : ℝ) (m : ℝ^3) (T : ℝ)
    (z : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : Icc (0 : ℝ) T) :
    transportL2Path period hq κ m T z t = transportOperator period hq κ m (z t) := by rfl

end Euler.TransportL2Time
