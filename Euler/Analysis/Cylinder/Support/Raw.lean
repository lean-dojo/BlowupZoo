/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Translation.SmoothOrbit
import Euler.Analysis.Curl.Classical.PressureCurl

/-!
# Support of smooth representatives

A field in cylinder L² supported over a closed spatial set `S` has a smooth representative that
vanishes outside `S`, with topological support inside `S × T`.

## Main results

* `representative_zero_outside`: the smooth representative vanishes outside a closed support region
* `representative_tsupport_subset`: the topological support of the smooth representative lies over
  the same closed set
* `representative_hasCompactSupport`: compact spatial support remains compact after adjoining the
  periodic angle

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSmoothOrbit

open Set MeasureTheory Euler.LiftedGradientSpace Euler.MetricTransport Euler.LpSupportedSubspace
  Euler.LpCylinderTranslation Euler.LpCylinderPaths

variable (period : ℝ) [Fact (0 < period)]

/-- The smooth representative vanishes outside a closed support region. -/
theorem representative_zero_outside (S : Set ℝ^3) (hS : MeasurableSet S) (hSc : IsClosed S)
    (u : LiftL2 period) (hu : SmoothOrbit period u) (hs : u ∈ Supported period ℝ^3 S hS)
    (x : LiftDomain period) (hx : x.1 ∉ S) : representative period u hu x = 0 := by
  have hset : IsClosed (spatialSet period S) := hSc.preimage continuous_fst
  have hout : (representative period u hu) =ᵐ[(liftMeasure period).restrict (spatialSet period S)ᶜ]
      (fun _ ↦ 0) := by
    apply (ae_restrict_iff' hset.measurableSet.compl).2
    filter_upwards [(mem_supportedSpace_ae _ _ _ u).1 hs,representative_ae period u hu] with y hy he
        hnot
    exact he.symm.trans (hy hnot)
  exact Measure.eqOn_open_of_ae_eq hout hset.isOpen_compl
    (smoothField_continuous period _ (representative_smooth period u hu)).continuousOn
    continuous_const.continuousOn hx

/-- The topological support of the smooth representative lies over the same closed set. -/
theorem representative_tsupport_subset (S : Set ℝ^3) (hS : MeasurableSet S) (hSc : IsClosed S)
    (u : LiftL2 period) (hu : SmoothOrbit period u) (hs : u ∈ Supported period ℝ^3 S hS) :
    tsupport (representative period u hu) ⊆ spatialSet period S := by
  apply closure_minimal _ (hSc.preimage continuous_fst)
  intro x hx
  by_contra hnot
  exact hx (representative_zero_outside period S hS hSc u hu hs x hnot)

/-- Compact spatial support remains compact after adjoining the periodic angle. -/
theorem representative_hasCompactSupport (S : Set ℝ^3) (hS : MeasurableSet S) (hSc : IsCompact S)
    (u : LiftL2 period) (hu : SmoothOrbit period u) (hs : u ∈ Supported period ℝ^3 S hS) :
    HasCompactSupport (representative period u hu) := by
  have hcompact : IsCompact (spatialSet period S) := by
    have he : spatialSet period S = S ×ˢ (univ : Set (AddCircle period)) := by
      ext x
      simp only [spatialSet,mem_preimage,mem_prod,mem_univ,and_true]
    rw [he]
    exact hSc.prod isCompact_univ
  exact hcompact.of_isClosed_subset (isClosed_tsupport _)
    (representative_tsupport_subset period S hS hSc.isClosed u hu hs)

end Euler.CylinderSmoothOrbit
