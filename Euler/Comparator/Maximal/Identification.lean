/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Euler.Comparator.Maximal.EvolutionIdentification
import Euler.LocalTheory.Continuation.Maximal.Basic

/-!
# The maximal velocity is every global Comparator solution

Let `L` be a finite lifespan of a field `A`, with maximal velocity `u` on `[0, T*)`, and let `v`
be a global solution of `Euler.EulerExistenceAndSmoothnessR3` from `A`. If the vorticity of `u` is
compactly supported at every time, then `u` and `v` agree on `[0, T*)`. Each time `t < T*` lies in
the partial evolution on `[0, (t + T*)/2]`, which `evolution_field_eq_of_local_evolution`
identifies with `v`. `Euler.ComparatorBridge.compactCurlLocalUpgrade` of
`Euler.Comparator.Recovery.LocalEvolution` discharges the local recovery hypothesis. In
`Euler.euler_breakdown_R3` the support hypothesis is
`EulerPacketInduction.canonical_vorticity_hasCompactSupport`, and the agreement feeds
`Euler.ComparatorBridge.finiteLifespan_contradiction_of_compact_vorticity`.

## Main results

* `Euler.ComparatorBridge.maximalVelocity_eq_of_local_evolution`
* `Euler.ComparatorBridge.maximalVelocity_eq_of_compactCurlLocalUpgrade`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

noncomputable section


open Set EulerSmoothLimit EulerLpTranslation EulerOrdinarySobolev EulerMeanCutoffCurl

namespace Euler.ComparatorBridge

variable {A : SmoothL2Field Space} (L : FiniteLifespan A)
  {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}

/-- A global solution with the same initial field agrees with the maximal velocity on the
whole lifespan, provided local evolutions exist wherever the vorticity is compactly
supported. -/
private theorem maximalVelocity_eq_of_local_evolution
    (h : EulerExistenceAndSmoothnessR3 A.field v p)
    (hcompact : ∀ t : L.Time, HasCompactSupport (vectorCurl (L.maximalVelocity t)))
    (hlocal : HasLocalEvolutionAtCompactCurl v) :
    ∀ t : L.Time, L.maximalVelocity t = (v · (t : ℝ)) := by
  intro t
  let S := L.intermediateHorizon t
  have hS : 0 < S := L.intermediateHorizon_pos t
  have hSL : S < L.duration := L.intermediateHorizon_lt t
  have hc : ∀ s, HasCompactSupport
      (vectorCurl ((L.evolution S hS hSL).velocity s).field) := by
    intro s
    rw [← L.maximalVelocity_eq_evolution S hS hSL s]
    exact hcompact _
  have he := evolution_field_eq_of_local_evolution (L.evolution S hS hSL) h
    (L.evolution_initial S hS hSL) hc hlocal (L.intermediateTime t)
  rw [← L.maximalVelocity_eq_evolution S hS hSL (L.intermediateTime t)] at he
  exact he

/-- The local analytic bridge suffices to identify the Comparator with the
canonical maximal solution, without additional time or space assumptions. -/
theorem maximalVelocity_eq_of_compactCurlLocalUpgrade
    (h : EulerExistenceAndSmoothnessR3 A.field v p)
    (hcompact : ∀ t : L.Time, HasCompactSupport (vectorCurl (L.maximalVelocity t)))
    (hupgrade : CompactCurlLocalUpgrade) :
    ∀ t : L.Time, L.maximalVelocity t = (v · (t : ℝ)) :=
  maximalVelocity_eq_of_local_evolution L h hcompact
    (hasLocalEvolutionAtCompactCurl_of_upgrade h hupgrade)

end Euler.ComparatorBridge
