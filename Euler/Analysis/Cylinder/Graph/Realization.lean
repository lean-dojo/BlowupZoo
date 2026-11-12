/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Graph.Trace.Basic
import PDE.Analysis.MeasureTheory.LpNorm
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Spatial L² restrictions to phase graphs

A smooth cylinder field whose L² class and angular derivative are known restricts to an L² field on
every continuous phase graph, with `‖w‖² ≤ (2/P) ‖u‖² + 2P ‖v‖²`. The bound is uniform over all
phase graphs, including arbitrarily high oscillation frequencies.

## Main definitions

* `graphRealization`: the L² class of the field on the phase graph

## Main results

* `graph_memLp_of_representatives`: the graph restriction is square integrable
* `graphRealization_ae`: the graph realization is represented by the field on the graph

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderGraphTrace

open Set MeasureTheory Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.TransportDerivatives
open scoped ContDiff Topology

variable (P : ℝ) [Fact (0 < P)]

/-- The L² norm squared through an almost-everywhere representative. -/
private theorem norm_sq_of_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : Lp (ℝ^3) 2 μ) (f : X → ℝ^3)
    (hu : (u : X → ℝ^3) =ᵐ[μ] f) :
    ‖u‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [Lp.norm_sq_eq_integral_norm_sq]
  exact integral_congr_ae (hu.mono (fun _ hx ↦
    congrArg (fun z : ℝ^3 ↦ ‖z‖^2) hx))

variable (f : LiftDomain P → ℝ^3)
  (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x))
  (u v : LiftL2 P)
  (hu : (u : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] f)
  (hv : (v : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] fieldDerivative P (0, 1) f)
  (θ : ℝ^3 → AddCircle P) (hθ : Continuous θ)

include hf hu hv hθ in
/-- The graph restriction is square integrable. -/
theorem graph_memLp_of_representatives :
    MemLp (fun x ↦ f (x,θ x)) 2 volume :=
  (graph_memLp_and_energy_bound P f hf
    ((memLp_congr_ae hu).1 (Lp.memLp u))
    ((memLp_congr_ae hv).1 (Lp.memLp v)) θ hθ).1

/-- The L² class of the field on the phase graph. -/
@[expose] def graphRealization : Lp (ℝ^3) 2 (volume : Measure (ℝ^3)) :=
  (graph_memLp_of_representatives P f hf u v hu hv θ hθ).toLp (fun x ↦ f (x,θ x))

/-- The graph realization is represented by the field on the graph. -/
theorem graphRealization_ae :
    (graphRealization P f hf u v hu hv θ hθ : ℝ^3 → ℝ^3) =ᵐ[volume]
      fun x ↦ f (x,θ x) :=
  (graph_memLp_of_representatives P f hf u v hu hv θ hθ).coeFn_toLp

include hf hu hv hθ in
/-- Every L² representative of the graph restriction satisfies the trace bound. -/
theorem graph_norm_sq_le (w : Lp (ℝ^3) 2 (volume : Measure (ℝ^3)))
    (hw : (w : ℝ^3 → ℝ^3) =ᵐ[volume] fun x ↦ f (x, θ x)) :
    ‖w‖^2 ≤ (2/P)*‖u‖^2+(2*P)*‖v‖^2 := by
  rw [norm_sq_of_ae volume w _ hw,
    norm_sq_of_ae (liftMeasure P) u f hu,
    norm_sq_of_ae (liftMeasure P) v _ hv]
  exact (graph_memLp_and_energy_bound P f hf
    ((memLp_congr_ae hu).1 (Lp.memLp u))
    ((memLp_congr_ae hv).1 (Lp.memLp v)) θ hθ).2

end Euler.CylinderGraphTrace
