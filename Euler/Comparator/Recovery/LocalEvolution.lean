/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Euler.Comparator.Maximal.EvolutionIdentification
import Euler.Comparator.Recovery.CompactVorticity
import Euler.Comparator.Recovery.TruncationFamily
import Euler.Comparator.Recovery.SpatialJets
import Euler.Analysis.Curl.Div.CurlTensorRecovery
import Euler.Compactness.Vorticity.TimeUpgrade
import Euler.Compactness.Projected.EulerLaw

/-!
# The concrete local Comparator-to-development conversion

A solution `v` in the Clay-type class `Euler.EulerExistenceAndSmoothnessR3` with compactly
supported initial vorticity is, on a short interval `[0, δ]`, the velocity of an ordinary smooth
Euler evolution `EulerOrdinarySobolev.Evolution`. This is the hypothesis
`Euler.ComparatorBridge.CompactCurlLocalUpgrade` of
`Euler.Comparator.Maximal.EvolutionIdentification`, proved by
`Euler.ComparatorBridge.compactCurlLocalUpgrade`. The class gives no `L²` bounds on the
derivatives of `v`, so these are recovered in three steps. First, the vorticity stays in one
closed ball on `[0, δ]`
(`Euler.EulerExistenceAndSmoothnessR3.local_compact_vorticity_of_truncationFamily`). Second,
`Δv = −curl curl v` is then supported in that ball, and the elliptic recovery of
`Euler.Comparator.Recovery.SpatialJets` bounds every spatial derivative of `v` in `L²`, uniformly
on `[0, δ]` (`Euler.ComparatorBridge.recoveredVelocity_jetLp_uniform`). Third, `v` satisfies the
projected Euler equation weakly against the compact smooth solenoidal tests
(`Euler.ComparatorBridge.comparator_projected_pairing_hasDerivAt`), which are dense in the
solenoidal `L²` fields (`Euler.ComparatorBridge.compactSolenoidalTests_dense`). With the uniform
bounds, `Euler.ComparatorBridge.isSmoothScalarEuler_of_weak_projectedEquation` gives the
scalar-pressure class, and `EulerOrdinarySobolev.exists_evolution_iff_scalar` gives the evolution.
The restart argument of `Euler.Comparator.Maximal.EvolutionIdentification` applies this at every
time of agreement, which identifies `v` with the maximal solution on `[0, T*)` in
`Euler.Comparator.Maximal.Identification`. The paper has no counterpart of this step.

## Main definitions

* `Euler.ComparatorBridge.recoveredVelocity`: the slices `v(t)`, `0 ≤ t ≤ T`, as smooth `L²`
  fields, given a common compact vorticity support

## Main results

* `Euler.ComparatorBridge.recoveredVelocity_jetLp_uniform`: every `L²` jet of the slices is bounded
  uniformly in time
* `Euler.ComparatorBridge.exists_evolution_of_commonCompactCurl`: a common compact vorticity support
  on `[0, T]` gives an evolution on `[0, T]` with velocity `v`
* `Euler.ComparatorBridge.compactCurlLocalUpgrade`: compact initial vorticity gives an evolution on
  a short interval

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

noncomputable section


namespace Euler.ComparatorBridge

open Set MeasureTheory EulerSmoothLimit EulerLpTranslation EulerOrdinarySobolev
  EulerMeanSolenoidal EulerMeanHarmonic EulerMeanCutoffCurl EulerComparatorRecovery
open scoped ContDiff Topology

variable {u₀ : Space → Space} {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}

/-- Ordinary smooth-L² velocity slices recovered from a common compact
vorticity support. The fields are definitionally the Comparator velocity. -/
def recoveredVelocity (h : EulerExistenceAndSmoothnessR3 u₀ v p)
    (T : ℝ) (K : Set Space) (hK : IsCompact K)
    (hsupport : ∀ t ∈ Icc (0 : ℝ) T, tsupport (vectorCurl (v · t)) ⊆ K) :
    Icc (0 : ℝ) T → SmoothL2Field Space := fun t ↦
  SmoothL2Field.ofCurlCompact (v · (t : ℝ))
    (h.velocity_contDiff t t.property.1)
    (h.velocity_memLp t t.property.1)
    (fun x ↦ h.div_free x t t.property.1)
    (hK.of_isClosed_subset (isClosed_tsupport _) (hsupport t t.property))

/-- The recovered smooth L² slice has the original velocity field. -/
@[simp] theorem recoveredVelocity_field (h : EulerExistenceAndSmoothnessR3 u₀ v p)
    (T : ℝ) (K : Set Space) (hK : IsCompact K)
    (hsupport : ∀ t ∈ Icc (0 : ℝ) T, tsupport (vectorCurl (v · t)) ⊆ K)
    (t : Icc (0 : ℝ) T) :
    (recoveredVelocity h T K hK hsupport t).field = (v · (t : ℝ)) := rfl

/-- All spatial L² tensor norms are uniformly bounded on the common
compact-vorticity interval. No time regularity of these norms is assumed. -/
private theorem recoveredVelocity_jetLp_uniform (h : EulerExistenceAndSmoothnessR3 u₀ v p)
    (T : ℝ) (K : Set Space) (hK : IsCompact K)
    (hsupport : ∀ t ∈ Icc (0 : ℝ) T, tsupport (vectorCurl (v · t)) ⊆ K) :
    ∀ n : ℕ, ∃ M : ℝ, ∀ t,
      ‖(recoveredVelocity h T K hK hsupport t).jetLp n‖ ≤ M := by
  intro n
  refine jetLp_norm_uniform_of_coordinate_energy
    (recoveredVelocity h T K hK hsupport) ?_ n
  intro j word
  obtain ⟨B, hB⟩ := h.component_word_energy_uniform_of_commonCompactCurl
    T K hK hsupport j word
  exact ⟨B, fun t ↦ hB t t.property⟩

/-- A Comparator Euler solution with a common compact vorticity support is
represented by an ordinary evolution throughout that interval. -/
private theorem exists_evolution_of_commonCompactCurl
    (h : EulerExistenceAndSmoothnessR3 u₀ v p)
    (T : ℝ) (hT : 0 < T) (K : Set Space) (hK : IsCompact K)
    (hsupport : ∀ t ∈ Icc (0 : ℝ) T, tsupport (vectorCurl (v · t)) ⊆ K) :
    ∃ U : Evolution T hT.le,
      ∀ t : Icc (0 : ℝ) T, (U.velocity t).field = (v · (t : ℝ)) := by
  let A := recoveredVelocity h T K hK hsupport
  have hA (t : Icc (0 : ℝ) T) : (A t).field = (v · (t : ℝ)) := rfl
  have hscalar : IsSmoothScalarEuler (hT := hT.le) A := by
    apply isSmoothScalarEuler_of_weak_projectedEquation hT A
      (comparator_velocity_mem_solenoidal h A hA)
      (tensorNorm_uniform_of_jetLp_uniform A
        (recoveredVelocity_jetLp_uniform h T K hK hsupport))
      compactSolenoidalTests compactSolenoidalTests_dense
    · intro φ _
      exact comparator_weak_pairings_continuous h A hA φ
    · intro φ hφ t ht
      exact comparator_projected_pairing_hasDerivAt h hT A hA φ hφ t ht
  obtain ⟨U, hU⟩ := (exists_evolution_iff_scalar (hT := hT.le) hT A).mpr hscalar
  refine ⟨U, ?_⟩
  intro t
  rw [hU]
  exact hA t

/-- Compact initial vorticity alone supplies the complete local conversion:
the truncations, support propagation, spatial recovery, and time regularity
are all obtained from the Comparator solution assumptions. -/
theorem compactCurlLocalUpgrade : CompactCurlLocalUpgrade := by
  intro u₀ v p h hc
  obtain ⟨δ, B, hδ, hsupport⟩ :=
    h.local_compact_vorticity_of_truncationFamily h.finiteEnergyTruncationFamily hc
  obtain ⟨U, hU⟩ := exists_evolution_of_commonCompactCurl h δ hδ
    (Metric.closedBall (0 : Space) B) (isCompact_closedBall _ _) hsupport
  exact ⟨δ, hδ, U, hU⟩

end Euler.ComparatorBridge
