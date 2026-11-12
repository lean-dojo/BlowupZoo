/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Analysis.Sobolev.Compatibility.Nonlinear
import Euler.Analysis.Sobolev.Pressure.Time

public import Euler.Analysis.Time.Lp.Multiplier
public import Euler.Original.Analysis.Sobolev.Compatibility.Correction
public import Euler.Original.Correction.Equation.Evolution.Euler
public import Euler.Original.Analysis.Transport.Commutator.AsymmetricTransport
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Transport sources in Bochner time spaces

For a continuous velocity path `b` and a square-integrable path of `H^{s+1}` states, the transport
`b·∇e` loses one derivative and lands in the Bochner space of `H^s`-valued time fields. Together
with the order-zero forcing this gives the raw correction source of the equation (3.51) as a time
field, with the transport-plus-order-zero representative almost everywhere.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

section

namespace Euler.TimeSobolevTransport

open MeasureTheory Set Euler.CylinderSobolevSpace Euler.AsymmetricTransport Euler.TimeLp
  Euler.VolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A continuous velocity path gives a continuous path of asymmetric transport operators. -/
def transportPath {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) (T : ℝ)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period s)) :
    C(Icc (0 : ℝ) T, SobolevSpace period (s + 1) →L[ℝ] SobolevSpace period s) :=
  (asymmetricTransport period hs L hL).compLeftContinuous ℝ (Icc (0 : ℝ) T) u

/-- Nonlinear transport of a higher Sobolev time field belongs to the full energy-order Bochner
space. -/
def transportTime {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) (T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period s))
    (v : TimeLp T (SobolevSpace period (s + 1))) : TimeLp T (SobolevSpace period s) :=
  timeMultiplier T hT (transportPath period hs L hL T u) v

/-- The Bochner transport is asymmetric Sobolev transport almost everywhere in time. -/
private theorem transportTime_ae {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) (T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period s))
    (v : TimeLp T (SobolevSpace period (s + 1))) :
    (transportTime period hs L hL T hT u v : ℝ → SobolevSpace period s) =ᵐ[timeMeasure T]
      fun t ↦ asymmetricTransport period hs L hL (extendPath T hT u t) (v t) :=
  timeMultiplier_ae T hT (transportPath period hs L hL T u) v

end Euler.TimeSobolevTransport

end

section

/-! Energy-order Bochner representatives of the nonlinear correction source and pressure. -/

namespace Euler.TimeCorrectionSource

open MeasureTheory Set InnerProductSpace Euler.CylinderSobolevSpace
  Euler.CylinderSobolev Euler.SpatialSobolevInverse Euler.SobolevCoefficientPressure
  Euler.SobolevNonlinearCompatibility Euler.SobolevCorrectionCompatibility Euler.GevreyOrderZero
  Euler.AsymmetricTransport Euler.SobolevTransport Euler.TimeLp Euler.TimeSobolevTransport
  Euler.VolterraConvolution Euler.CorrectionOperators
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The order-zero source is a continuous path on the energy Sobolev level. -/
@[expose] def orderZeroPath {s : ℕ} (hs : 6 ≤ s) (T : ℝ)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    (C : Fin 3 → C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    (z : C(Icc (0 : ℝ) T, SobolevSpace period (s + 1)))
    (r e : C(Icc (0 : ℝ) T, SobolevSpace period s)) : C(Icc (0 : ℝ) T, SobolevSpace period s) :=
  ⟨fun t ↦ orderZeroSource period hs L hL (C0 t) (fun i ↦ C i t) (z t) (r t) (e t),
    orderZeroSource_continuous period hs L hL C0 C0.continuous (fun t i ↦ C i t)
        (fun i ↦ (C i).continuous)
      z r e z.continuous r.continuous e.continuous⟩

/-- The energy-order raw correction source uses the constructed higher derivative only in its top
transport. -/
@[expose] def rawSourceTime {s : ℕ} (hs : 6 ≤ s) (T : ℝ) (hT : 0 ≤ T)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    (C : Fin 3 → C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    (z : C(Icc (0 : ℝ) T, SobolevSpace period (s + 1)))
    (r e : C(Icc (0 : ℝ) T, SobolevSpace period s))
    (U : TimeLp T (SobolevSpace period (s + 1))) : TimeLp T (SobolevSpace period s) :=
  transportTime period hs L hL T hT
    ((truncateOperator period s).compLeftContinuous ℝ (Icc (0 : ℝ) T) z + e) U +
      pathLp T hT (orderZeroPath period hs T L hL C0 C z r e)

/-- The Bochner raw source has exactly the transport-plus-order-zero representative. -/
theorem rawSourceTime_ae {s : ℕ} (hs : 6 ≤ s) (T : ℝ) (hT : 0 ≤ T)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    (C : Fin 3 → C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    (z : C(Icc (0 : ℝ) T, SobolevSpace period (s + 1)))
    (r e : C(Icc (0 : ℝ) T, SobolevSpace period s))
    (U : TimeLp T (SobolevSpace period (s + 1))) :
    (rawSourceTime period hs T hT L hL C0 C z r e U : ℝ → SobolevSpace period s) =ᵐ[timeMeasure T]
      fun t ↦ asymmetricTransport period hs L hL
        (truncateOperator period s (extendPath T hT z t) + extendPath T hT e t) (U t) +
          extendPath T hT (orderZeroPath period hs T L hL C0 C z r e) t := by
  let b := (truncateOperator period s).compLeftContinuous ℝ (Icc (0 : ℝ) T) z + e
  let F := orderZeroPath period hs T L hL C0 C z r e
  filter_upwards [Lp.coeFn_add (transportTime period hs L hL T hT b U) (pathLp T hT F),
    transportTime_ae period hs L hL T hT b U, pathLp_ae T hT F] with t h1 h2 h3
  simp only [Pi.add_apply] at h1
  exact h1.trans (congrArg₂ (fun x y : SobolevSpace period s ↦ x + y) h2 h3)

/-- Restricting asymmetric transport and its constructed state recovers the original lower-level
nonlinearity. -/
theorem restrict_transport_state {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (b e : SobolevSpace period (q + 1)) (U : SobolevSpace period ((q + 1) + 1))
    (hU : truncateOperator period (q + 1) U = e) :
    truncateOperator period q (asymmetricTransport period (by omega : 6 ≤ q + 1) L hL b U) =
      transportBilinear period hq L hL b e := by
  have hb : restrictOperator period (by omega : q ≤ q + 1) b = truncateOperator period q b := by
    apply value_injective period
    rfl
  have hUr : restrictOperator period (by omega : q + 1 ≤ (q + 1) + 1) U = e := by cas
  have h :=
      restrict_asymmetricTransport period (by omega : 6 ≤ q + 1) hq (by omega : q ≤ q + 1) L hL b U
  have he := congrArg₂ (fun x : SobolevSpace period q ↦ fun y : SobolevSpace period (q + 1) ↦
    asymmetricTransport period hq L hL x y) hb hUr
  exact h.trans (he.trans (asymmetricTransport_eq period hq L hL b e))

/-- The upgraded raw source restricts to the lower-order correction equation. -/
theorem restrict_raw_source {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (A0 : SmoothCoefficient period) (KP0 : CoefficientJet period standardDirection (q + 1) A0)
    (KQ0 : CoefficientJet period standardDirection q A0) (A : Fin 3 → SmoothCoefficient period)
    (KP : ∀ i, CoefficientJet period standardDirection (q + 1) (A i))
    (KQ : ∀ i, CoefficientJet period standardDirection q (A i))
    (z : SobolevSpace period ((q + 1) + 1)) (r e : SobolevSpace period (q + 1))
    (U : SobolevSpace period ((q + 1) + 1)) (hU : truncateOperator period (q + 1) U = e) :
    truncateOperator period q
      (asymmetricTransport period (by omega : 6 ≤ q + 1) L hL
          (truncateOperator period (q + 1) z + e) U +
        orderZeroSource period (by omega : 6 ≤ q + 1) L hL (coefficientSobolevOperator period KP0)
          (fun i ↦ coefficientSobolevOperator period (KP i)) z r e) =
      transportBilinear period hq L hL (truncateOperator period (q + 1) z + e) e +
        orderZeroSource period hq L hL (coefficientSobolevOperator period KQ0)
          (fun i ↦ coefficientSobolevOperator period (KQ i))
          (truncateOperator period (q + 1) z) (truncateOperator period q r)
              (truncateOperator period q e) := by
  rw [map_add]
  exact congrArg₂ (fun x y : SobolevSpace period q ↦ x + y)
    (restrict_transport_state period hq L hL _ e U hU)
    (restrict_orderZeroSource period (by omega : 6 ≤ q + 1) hq (by omega : q ≤ q + 1)
      L hL A0 KP0 KQ0 A KP KQ z r e)

/-- The positive coercive pressure operator is a continuous energy-order time path. -/
@[expose] def positivePressurePath {s : ℕ} (T : ℝ) (G : CoefficientPath period s (Icc (0 : ℝ) T))
    (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ t x v, c * ‖v‖ ^ 2 ≤ ⟪(G.coefficient t).coefficient x v, v⟫_ℝ) :
    C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s) :=
  ⟨fun t ↦ pressureSobolevOperator period (G.jet t) κ m c hc (hpos t),
    by
      exact continuous_iff_continuousAt.mpr
        (fun t ↦ pressureSobolev_continuousAt period G.coefficient G.jet κ m c hc hpos t
          G.continuous.continuousAt)⟩

/-- The signed PDE pressure belongs to the full energy-order Bochner space. -/
@[expose]
def pressureTime {s : ℕ} (T : ℝ) (hT : 0 ≤ T) (G : CoefficientPath period s (Icc (0 : ℝ) T))
    (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ t x v, c * ‖v‖ ^ 2 ≤ ⟪(G.coefficient t).coefficient x v, v⟫_ℝ)
    (F : TimeLp T (SobolevSpace period s)) : TimeLp T (SobolevSpace period s) :=
  -(timeMultiplier T hT (positivePressurePath period T G κ m c hc hpos) F)

/-- The projected mild forcing belongs to the full energy-order Bochner space. -/
@[expose]
def projectedTime {s : ℕ} (T : ℝ) (hT : 0 ≤ T) (G : CoefficientPath period s (Icc (0 : ℝ) T))
    (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ t x v, c * ‖v‖ ^ 2 ≤ ⟪(G.coefficient t).coefficient x v, v⟫_ℝ)
    (F : TimeLp T (SobolevSpace period s)) : TimeLp T (SobolevSpace period s) :=
  -(timeMultiplier T hT
      (pressureProjectionPath period G.coefficient G.jet κ m c hc hpos G.continuous) F)

/-- The signed pressure time field is the unique coercive pressure solve almost everywhere. -/
theorem pressureTime_ae {s : ℕ} (T : ℝ) (hT : 0 ≤ T) (G : CoefficientPath period s (Icc (0 : ℝ) T))
    (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ t x v, c * ‖v‖ ^ 2 ≤ ⟪(G.coefficient t).coefficient x v, v⟫_ℝ)
    (F : TimeLp T (SobolevSpace period s)) :
    (pressureTime period T hT G κ m c hc hpos F : ℝ → SobolevSpace period s) =ᵐ[timeMeasure T]
      fun t ↦
          -(pressureSobolevOperator period (G.jet (projIcc 0 T hT t)) κ m c hc (hpos _) (F t)) := by
  filter_upwards [Lp.coeFn_neg
      (timeMultiplier T hT (positivePressurePath period T G κ m c hc hpos) F),
    timeMultiplier_ae T hT (positivePressurePath period T G κ m c hc hpos) F] with t h1 h2
  simp only [Pi.neg_apply] at h1
  exact h1.trans (congrArg (fun x : SobolevSpace period s ↦ -x) h2)

/-- The projected time field is exactly the pressure-projected nonlinear mild forcing almost
everywhere. -/
theorem projectedTime_ae {s : ℕ} (T : ℝ) (hT : 0 ≤ T) (G : CoefficientPath period s (Icc (0 : ℝ) T))
    (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ t x v, c * ‖v‖ ^ 2 ≤ ⟪(G.coefficient t).coefficient x v, v⟫_ℝ)
    (F : TimeLp T (SobolevSpace period s)) :
    (projectedTime period T hT G κ m c hc hpos F : ℝ → SobolevSpace period s) =ᵐ[timeMeasure T]
      fun t ↦
          -(projectedSourceOperator period (G.jet (projIcc 0 T hT t)) κ m c hc (hpos _) (F t)) := by
  filter_upwards [Lp.coeFn_neg
      (timeMultiplier T hT
      (pressureProjectionPath period G.coefficient G.jet κ m c hc hpos G.continuous) F),
    timeMultiplier_ae T hT
        (pressureProjectionPath period G.coefficient G.jet κ m c hc hpos G.continuous)
        F] with t h1 h2
  simp only [Pi.neg_apply] at h1
  exact h1.trans (congrArg (fun x : SobolevSpace period s ↦ -x) h2)

end Euler.TimeCorrectionSource

end
