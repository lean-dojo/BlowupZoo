/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Time.Correction.Restriction

/-!
# Strong identity for the correction source

The Bochner correction source is almost everywhere equal to the transport of the higher-order
representative plus the lower-order terms of §3.6. So the time field that enters the energy estimate
is the nonlinear correction and not only a limit of approximations.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.TimeCorrectionStrongIdentity

open MeasureTheory Set Euler.CylinderSobolevSpace
  Euler.AsymmetricTransport Euler.SobolevTransport Euler.TimeLp Euler.VolterraConvolution
  Euler.TimeCorrectionSource
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The raw source is the transport of the higher-order representative plus the prescribed
lower-order terms. -/
theorem rawSourceTime_transport_ae {s : ℕ} (hs : 6 ≤ s) (T : ℝ) (hT : 0 ≤ T)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    (C : Fin 3 → C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    (z : C(Icc (0 : ℝ) T, SobolevSpace period (s + 1)))
    (r e : C(Icc (0 : ℝ) T, SobolevSpace period s)) (U : TimeLp T (SobolevSpace period (s + 1)))
    (hU : (fun t ↦ truncateOperator period s (U t)) =ᵐ[timeMeasure T] extendPath T hT e) :
    (rawSourceTime period hs T hT L hL C0 C z r e U : ℝ → SobolevSpace period s) =ᵐ[timeMeasure T]
      fun t ↦ transportBilinear period hs L hL (extendPath T hT z t + U t) (U t) +
        extendPath T hT (orderZeroPath period hs T L hL C0 C z r e) t := by
  filter_upwards [rawSourceTime_ae period hs T hT L hL C0 C z r e U, hU] with t hraw hu
  have ht := asymmetricTransport_eq period hs L hL (extendPath T hT z t + U t) (U t)
  have hv : truncateOperator period s (extendPath T hT z t + U t) =
      truncateOperator period s (extendPath T hT z t) + extendPath T hT e t :=
    (map_add (truncateOperator period s) (extendPath T hT z t) (U t)).trans
      (congrArg
          (fun x : SobolevSpace period s ↦ truncateOperator period s (extendPath T hT z t) + x) hu)
  have ht' :=
      (congrArg (fun x : SobolevSpace period s ↦ asymmetricTransport period hs L hL x (U t))
      hv).symm.trans ht
  exact hraw.trans (congrArg (fun v : SobolevSpace period s ↦ v +
    extendPath T hT (orderZeroPath period hs T L hL C0 C z r e) t) ht')

/-- The continuous transport velocity and its higher Sobolev representative have the same L² value
almost everywhere. -/
theorem transport_velocity_value_ae {s : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (z : C(Icc (0 : ℝ) T, SobolevSpace period (s + 1)))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period s))
    (U : TimeLp T (SobolevSpace period (s + 1)))
    (hU : (fun t ↦ truncateOperator period s (U t)) =ᵐ[timeMeasure T] extendPath T hT e) :
    (fun t ↦ value period (truncateOperator period s (extendPath T hT z t) + extendPath T hT e t))
      =ᵐ[timeMeasure T]
      fun t ↦ value period (extendPath T hT z t + U t) := by
  filter_upwards [hU] with t ht
  rw [← ht]
  exact congrArg (value period)
      (map_add (truncateOperator period s) (extendPath T hT z t) (U t)).symm

end Euler.TimeCorrectionStrongIdentity
