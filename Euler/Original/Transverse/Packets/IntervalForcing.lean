/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Packets.Data.Interval
public import Euler.Original.Transverse.Packets.History.Basic
import Euler.Analysis.Cylinder.Time.Precomposition

/-!
# Restricted forcing and the history trace

An admissible forcing restricts to admissible forcing on `[0, τ]` and on `[τ, T]`. The history
coordinate velocity at `τ` is the initial datum `a(t0) = ξ_t(t0)` of the forward equation
(3.30).

## Main definitions

* `Forcing.initial`, `Forcing.tail`: the forcing on the history and forward intervals.
* `HistoryData.terminalInitial`: the terminal history coordinate velocity as initial data.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider

open Set ContinuousLinearMap Euler.TimeIntervalRestriction Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.PacketProfileRecursion
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField}

/-- The raw field shifted in time by `τ`. -/
@[expose] def shiftedRaw (τ : ℝ) (raw : VectorField) : VectorField := fun z ↦ raw (τ+z.1,z.2)

namespace Forcing

variable (G : Forcing P D raw)

/-- The forcing restricted to the history interval `[0, τ]`, with the same raw field. -/
@[expose]
def initial (τ : ℝ) (hτ : 0 < τ) (hτT : τ ≤ D.T) : Forcing P (D.initial τ hτ hτT) raw where
  path := G.path.comp (initialInclusion D.T τ hτT)
  path_orbit := by
    exact timeComp_orbit_contDiff P
      (includePath P D.support D.support_measurable G.path) G.path_orbit
      (initialInclusion D.T τ hτT)
  raw_eq t x θ := by
    have h := G.raw_eq (initialInclusion D.T τ hτT t) x θ
    have he := congrFun (pointField_timeComp P
      (includePath P D.support D.support_measurable G.path) G.path_orbit
      (initialInclusion D.T τ hτT) t) (x,(θ : AddCircle P))
    exact h.trans he.symm
  mean_zero t := G.mean_zero (initialInclusion D.T τ hτT t)

/-- The forcing on the forward interval, in elapsed time `s`: at `s` it is the forcing at the
source time `τ + s`. -/
@[expose] def tail (τ : ℝ) (hτ : 0 ≤ τ) (hτT : τ < D.T) :
    Forcing P (D.tail τ hτ hτT) (shiftedRaw τ raw) where
  path := G.path.comp (tailInclusion D.T τ hτ)
  path_orbit := by
    exact timeComp_orbit_contDiff P
      (includePath P D.support D.support_measurable G.path) G.path_orbit
      (tailInclusion D.T τ hτ)
  raw_eq t x θ := by
    have h := G.raw_eq (tailInclusion D.T τ hτ t) x θ
    have he := congrFun (pointField_timeComp P
      (includePath P D.support D.support_measurable G.path) G.path_orbit
      (tailInclusion D.T τ hτ) t) (x,(θ : AddCircle P))
    exact h.trans he.symm
  mean_zero t := G.mean_zero (tailInclusion D.T τ hτ t)

end Forcing

namespace HistoryData

variable (B : HistoryData D) (G : Forcing P D raw)

/-- The terminal coordinate velocity of the history problem as initial data, with its support,
orbit smoothness and zero angle mean. -/
@[expose] def terminalInitial : InitialData P D where
  value := ⟨B.coordinatePath G ⟨D.T,D.T_pos.le,le_rfl⟩,
    B.coordinatePath_supported G ⟨D.T,D.T_pos.le,le_rfl⟩⟩
  orbit := (ContinuousMap.evalCLM ℝ ⟨D.T,D.T_pos.le,le_rfl⟩ :
    C(Icc (0 : ℝ) D.T,CylinderL2 P U) →L[ℝ] CylinderL2 P U).contDiff.comp (B.coordinatePath_orbit G)
  mean_zero := B.coordinatePath_mean_zero G ⟨D.T,D.T_pos.le,le_rfl⟩

end HistoryData
end Euler.TransversePacketProvider
