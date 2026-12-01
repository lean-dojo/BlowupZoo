/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Correction.Top.MaximalCauchy
import Euler.Analysis.Time.Lp.Map

/-!
# Maximal regularity for viscous mild solutions

The existence step of §3.6 uses heat maximal regularity: on a compact interval, a viscous
mild solution with `H^q` values and forcing in `L²(I; H^{q-1})` lies in `L²(I; H^{q+1})`.
Here the gained regularity is obtained at every finite order by completeness. The heat
approximations form a Cauchy sequence in the Bochner space `L²(I; H^{q+2})`, their limit
exists because that space is complete, and it restricts almost everywhere to the given
mild solution. The constant is allowed to depend on `ν`; only finiteness is used.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevMaximalRegularity

open MeasureTheory Set Euler.CylinderSobolevSpace Euler.SobolevHeat Euler.TimeLp
  Euler.VolterraConvolution Euler.RegularizedTopBlocks Euler.MaximalTopCauchy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The complete Bochner Sobolev space realizes every strong Cauchy sequence. -/
private theorem exists_sobolev_time_limit (q : ℕ) (T : ℝ)
    (u : ℕ → TimeLp T (SobolevSpace period (2 + q))) (hu : CauchySeq u) :
    ∃ U : TimeLp T (SobolevSpace period (2+q)), Filter.Tendsto u Filter.atTop (𝓝 U) :=
  cauchySeq_tendsto_of_complete hu

/-- Completion supplies the higher-order limit of the viscous approximations. -/
theorem exists_maximal_mild_limit {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q + 1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r))) :
    ∃ U : TimeLp T (SobolevSpace period (2+q)),
      Filter.Tendsto (fun n ↦ pathLp T hT (maximalApproximation period q T n u))
        Filter.atTop (𝓝 U) := by
  have hc : CauchySeq (fun n ↦ pathLp T hT (maximalApproximation period q T n u)) :=
    maximalApproximation_cauchy period ν hν T hT u₀ f u hsol
  exact exists_sobolev_time_limit period q T
      (fun n ↦ pathLp T hT (maximalApproximation period q T n u)) hc

/-- The higher-order limit restricts to the original viscous solution almost everywhere. -/
theorem maximal_limit_restriction {q : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) (U : TimeLp T (SobolevSpace period (2 + q)))
    (hU : Filter.Tendsto (fun n ↦ pathLp T hT (maximalApproximation period q T n u))
      Filter.atTop (𝓝 U)) :
    ((fun t ↦ restrictOperator period (by omega : q + 1 ≤ 2 + q) (U t)) =ᵐ[timeMeasure T]
        extendPath T hT u) :=
  limit_restriction_ae T hT (restrictOperator period (by omega : q+1 ≤ 2+q))
    (fun n ↦ maximalApproximation period q T n u) u U hU
        (maximalApproximation_low_tendsto period q T u)

end Euler.SobolevMaximalRegularity
