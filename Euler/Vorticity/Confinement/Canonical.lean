/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Parent.Evolution.Ordinary
import Euler.LocalTheory.Evolution.Restriction

public import Euler.Vorticity.Confinement.Horizons
import Euler.Vorticity.Confinement.Stages
import Euler.Analysis.Sobolev.Limits.H3CurlConvergence
public import Euler.LocalTheory.Continuation.Maximal.Basic

/-!
# Uniformly compact vorticity of the canonical packet solution

The vorticity of the maximal solution `u` of the datum `EulerPacketInduction.initialDatum` stays
in one ball: for every `0 ≤ t < T*`, `curl u(t)` is supported in
`EulerPacketInduction.canonicalVorticityBall`, the closed ball of radius
`2 + particleDisplacementCap`. Fix `S < T*`. Every packet horizon is at least `T*`
(`EulerPacketInduction.lifespan_le_packet_horizon`), so every packet restricts to an evolution on
`[0, S]`. The initial values of the packets converge to the datum in `H³`
(`EulerPacketInduction.tendsto_derivativeSum_sub_initialDatum`), so their vorticities converge to
`curl u` pointwise on `[0, S]` (`EulerOrdinarySobolev.Evolution.curl_tendsto_of_initial_h3`). The
packet vorticities lie in the ball (`EulerPacketInduction.packets_vorticity_support`), and so does
the limit. In `Euler.euler_breakdown_R3` this support bound is the hypothesis of
`Euler.ComparatorBridge.maximalVelocity_eq_of_compactCurlLocalUpgrade` and of
`Euler.ComparatorBridge.finiteLifespan_contradiction_of_compact_vorticity`, which together exclude
global solutions in the Clay-type class. This exclusion is not in the paper.

## Main definitions

* `EulerPacketInduction.canonicalVorticityBall`: the closed ball of radius
  `2 + particleDisplacementCap` around the origin

## Main results

* `EulerPacketInduction.evolution_vorticity_support`: the vorticity of the evolution of the datum
  on `[0, S]`, `S < T*`, lies in the ball
* `EulerPacketInduction.canonical_vorticity_support`: the vorticity of the maximal solution lies in
  the ball at every time
* `EulerPacketInduction.canonical_vorticity_eq_zero_outside`
* `EulerPacketInduction.canonical_vorticity_hasCompactSupport`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

public section

noncomputable section

namespace EulerPacketInduction

open Set Filter EulerLpTranslation EulerLpTranslation.SmoothL2Field Euler.PhysicalL2Scaling
  EulerOrdinarySobolev EulerMeanCutoffCurl Euler.SmoothL2Series
open scoped Topology

/-- The closed ball of radius two plus the particle displacement cap, which contains every
vorticity support of the canonical solution. -/
def canonicalVorticityBall : Set ℝ^3 :=
  Metric.closedBall 0 (2 + particleDisplacementCap constructionScales le_rfl le_rfl)

/-- The canonical vorticity ball is compact. -/
theorem canonicalVorticityBall_compact : IsCompact canonicalVorticityBall :=
  isCompact_closedBall _ _

/-- Each finite-horizon evolution keeps its vorticity in the canonical ball. -/
private theorem evolution_vorticity_support (S : ℝ) (hS : 0 < S) (hSL : S < lifespan.duration)
    (t : Icc (0 : ℝ) S) :
    tsupport (vectorCurl ((lifespan.evolution S hS hSL).velocity t).field) ⊆
      canonicalVorticityBall := by
  let U := lifespan.evolution S hS hSL
  let hST : ∀ n, S ≤ (packets n).parent.T :=
    fun n ↦ hSL.le.trans (lifespan_le_packet_horizon n)
  let V : ℕ → Evolution S hS.le := fun n ↦
    (packets n).state.regularity.ordinaryEvolution.restrictTime S hS.le (hST n)
  have hfield (n : ℕ) (s : Icc (0 : ℝ) S) : ((V n).velocity s).field =
      fun x ↦ (packets n).state.evolution.velocity (s,x) := by
    funext x
    exact ((packets n).state.regularity.velocity_match
      ⟨s,s.property.1,s.property.2.trans (hST n)⟩ x).symm
  have hnorm (n : ℕ) : tensorNorm 3 (U.difference (V n) ⟨0,le_rfl,hS.le⟩) =
      derivativeSum 3 ((fun x ↦ (packets n).state.evolution.velocity (0,x)) -
        initialDatum.field) := by
    rw [tensorNorm_eq_derivativeSum]
    congr 1
    funext x
    rw [Evolution.difference,fieldSub_field]
    change ((V n).velocity ⟨0,le_rfl,hS.le⟩).field x -
      ((lifespan.evolution S hS hSL).velocity ⟨0,le_rfl,hS.le⟩).field x = _
    rw [hfield,lifespan.evolution_initial S hS hSL]
    rfl
  have hinit : Tendsto (fun n ↦ tensorNorm 3
      (U.difference (V n) ⟨0,le_rfl,hS.le⟩)) atTop (𝓝 0) := by
    simpa only [hnorm] using tendsto_derivativeSum_sub_initialDatum 3
  have hsupport (n : ℕ) : tsupport (vectorCurl ((V n).velocity t).field) ⊆
      canonicalVorticityBall := by
    rw [hfield]
    exact packets_vorticity_support n ⟨t,t.property.1,t.property.2.trans (hST n)⟩
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hout
  have hz (n : ℕ) : vectorCurl ((V n).velocity t).field x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm ↦ hout (hsupport n hm))
  have hzero : Tendsto (fun n ↦ vectorCurl ((V n).velocity t).field x) atTop (𝓝 0) := by
    simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ^3)) atTop (𝓝 0))
  exact hx (tendsto_nhds_unique (U.curl_tendsto_of_initial_h3 V hinit t x) hzero)

/-- The maximal velocity keeps its vorticity in the canonical ball at every time. -/
theorem canonical_vorticity_support (t : lifespan.Time) :
    tsupport (vectorCurl (lifespan.maximalVelocity t)) ⊆ canonicalVorticityBall :=
  evolution_vorticity_support (lifespan.intermediateHorizon t)
    (lifespan.intermediateHorizon_pos t) (lifespan.intermediateHorizon_lt t)
    (lifespan.intermediateTime t)

/-- The vorticity of the maximal velocity vanishes outside the canonical ball. -/
theorem canonical_vorticity_eq_zero_outside (t : lifespan.Time) (x : ℝ^3)
    (hx : x ∉ canonicalVorticityBall) : vectorCurl (lifespan.maximalVelocity t) x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (canonical_vorticity_support t hm))

/-- The vorticity of the maximal velocity has compact support at every time. -/
theorem canonical_vorticity_hasCompactSupport (t : lifespan.Time) :
    HasCompactSupport (vectorCurl (lifespan.maximalVelocity t)) :=
  canonicalVorticityBall_compact.of_isClosed_subset (isClosed_tsupport _)
    (canonical_vorticity_support t)

end EulerPacketInduction
