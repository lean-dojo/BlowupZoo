/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Euler.LocalTheory.Sobolev.HelmholtzField
import Euler.Analysis.Energy.Projected.EulerPairing
import Euler.Compactness.Projected.SolenoidalDensity

/-!
# The projected Euler equation against solenoidal tests

A solenoidal `L²` test field removes the Helmholtz projection from the Euler right-hand side.
For a smooth divergence-free test field this gives the spatial integral against advection.
Compactly supported smooth tests satisfy the `L²` assumption, and on this dense family a solution
in the Clay-type class `Euler.EulerExistenceAndSmoothnessR3` satisfies the weak projected Euler
equation. `Euler.Comparator.Recovery.LocalEvolution` uses the weak equation to show that such a
solution with compact vorticity is an ordinary Euler evolution.

## Main results

* `Euler.CompactProjectedPairing.inner_projectedRhs`: a solenoidal test sees minus the
  advection.
* `Euler.ComparatorBridge.comparator_projected_pairing_hasDerivAt`: the weak projected
  derivative on the compact solenoidal test family.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

noncomputable section

section

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerOrdinarySobolev
  EulerVectorCalculus
open scoped ContDiff

namespace Euler.CompactProjectedPairing

/-- The Helmholtz projection can be removed in a solenoidal pairing. -/
private theorem inner_solenoidalProjection (φ b : L2) (hφ : φ ∈ solenoidalSpace) :
    ⟪φ, solenoidalProjection b⟫_ℝ = ⟪φ, b⟫_ℝ := by
  have hz := pressure_pairing_zero (sub_solenoidalProjection_mem_gradient b) hφ
  rw [real_inner_comm, inner_sub_right] at hz
  exact (sub_eq_zero.mp hz).symm

/-- A solenoidal test sees minus the advection in the projected Euler right-hand side. -/
private theorem inner_projectedRhs (φ : L2) (hφ : φ ∈ solenoidalSpace)
    (A : SmoothL2Field ℝ^3) :
    ⟪φ, (projectedRhs A).toLp⟫_ℝ = -⟪φ, (advectionField A A).toLp⟫_ℝ := by
  rw [projectedRhs_toLp, inner_neg_right, inner_solenoidalProjection _ _ hφ]

end Euler.CompactProjectedPairing

end

section

/-!
### The Comparator solution satisfies the weak projected Euler equation

The test family is the dense family of compact smooth solenoidal fields.
Only pointwise identification of the supplied smooth `L²` fields with the
Comparator velocity is assumed; no time regularity of those fields is used.
-/

open Set Filter MeasureTheory InnerProductSpace EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerOrdinarySobolev
open scoped ContDiff Topology

namespace Euler.ComparatorBridge

/-- The L² pairing with a smooth field is the integral against any almost everywhere
representative. -/
private theorem inner_smoothField_eq_integral
    (g : L2) (φ : ℝ^3 → ℝ^3) (hg : (g : ℝ^3 → ℝ^3) =ᵐ[volume] φ)
    (A : SmoothL2Field ℝ^3) :
    inner ℝ g A.toLp = ∫ x, inner ℝ (φ x) (A.field x) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg, A.toLp_ae] with x hgx hAx
  rw [hgx, hAx]

/-- Every compact smooth solenoidal representative has the clamped
weak projected derivative used by the Sobolev time-upgrade theorem. -/
private theorem comparator_compact_rep_pairing_hasDerivAt
    {u₀ : ℝ^3 → ℝ^3} {v : ℝ^3 → ℝ → ℝ^3} {p : ℝ^3 → ℝ → ℝ}
    (h : EulerExistenceAndSmoothnessR3 u₀ v p) {T : ℝ} (hT : 0 < T)
    (A : Icc (0 : ℝ) T → SmoothL2Field ℝ^3)
    (hA : ∀ s, (A s).field = (v · s))
    (g : solenoidalSpace) (φ : ℝ^3 → ℝ^3)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφdiv : ∀ x, EulerSmoothLimit.divergence φ x = 0)
    (hg : ((g : L2) : ℝ^3 → ℝ^3) =ᵐ[volume] φ)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r ↦ inner ℝ (g : L2) (A (projIcc 0 T hT.le r)).toLp)
      (inner ℝ (g : L2) (projectedRhs (A ⟨t, ht.1.le, ht.2.le⟩)).toLp) t := by
  have hd := comparator_clamped_compact_pairing_hasDerivAt h hT A hA
    (g : L2) φ hφ hφc hφdiv hg t ht
  have hR : -(∫ x, inner ℝ (φ x) (fderiv ℝ (v · t) x (v x t))) =
      inner ℝ (g : L2) (projectedRhs (A ⟨t, ht.1.le, ht.2.le⟩)).toLp := by
    rw [Euler.CompactProjectedPairing.inner_projectedRhs _ g.property,
      inner_smoothField_eq_integral _ φ hg]
    simp only [advectionField_field, hA]
  rwa [hR] at hd

/-- The weak projected derivative on the dense compact solenoidal test family, derived from
the Comparator Euler equation. -/
theorem comparator_projected_pairing_hasDerivAt
    {u₀ : ℝ^3 → ℝ^3} {v : ℝ^3 → ℝ → ℝ^3} {p : ℝ^3 → ℝ → ℝ}
    (h : EulerExistenceAndSmoothnessR3 u₀ v p) {T : ℝ} (hT : 0 < T)
    (A : Icc (0 : ℝ) T → SmoothL2Field ℝ^3)
    (hA : ∀ s, (A s).field = (v · s))
    (g : solenoidalSpace) (hg : g ∈ compactSolenoidalTests)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r ↦ inner ℝ (g : L2) (A (projIcc 0 T hT.le r)).toLp)
      (inner ℝ (g : L2) (projectedRhs (A ⟨t, ht.1.le, ht.2.le⟩)).toLp) t := by
  obtain ⟨φ, hφ, hφc, hφdiv, hgrep⟩ := compactSolenoidalTests_representation g hg
  exact comparator_compact_rep_pairing_hasDerivAt h hT A hA g φ
    hφ hφc hφdiv hgrep t ht

end Euler.ComparatorBridge

end
