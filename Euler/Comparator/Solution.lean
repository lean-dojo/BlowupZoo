/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Core.Geometry.EuclideanNotation
import Euler.Construction.Base.InitialDataBridge
import Euler.Comparator.Recovery.LocalEvolution
import Euler.Comparator.Maximal.Identification
import Euler.Vorticity.Confinement.Canonical
import Euler.Compactness.Vorticity.Contradiction
import Euler.Breakdown.FiniteLifespan
import Euler.Comparator.Maximal.Solution
import Mathlib.Order.CompletePartialOrder

/-!
# The solution of the Euler Comparator challenge

The independent solution to the unforced Euler Comparator challenge.
Its definitions come from `Euler.Comparator.Definitions`, never from the reference
module or its placeholder theorem.
-/

noncomputable section

namespace Euler

open ComparatorBridge EulerPacketInduction Set MeasureTheory
open scoped ENNReal Topology

open scoped Core

/-- A hypothetical global solution agrees with the maximal evolution. Smoothness
on the fixed compact vorticity support would then bound its vorticity up to the
finite endpoint, contradicting the divergent vorticity integral. -/
private theorem initialDatum_no_global_solution :
    ¬ (∃ v p, EulerExistenceAndSmoothnessR3 initialDatum.field v p) := by
  rintro ⟨v, p, h⟩
  exact finiteLifespan_contradiction_of_compact_vorticity lifespan h
    canonicalVorticityBall canonicalVorticityBall_compact
    (maximalVelocity_eq_of_compactCurlLocalUpgrade lifespan h
      canonical_vorticity_hasCompactSupport compactCurlLocalUpgrade)
    canonical_vorticity_eq_zero_outside

/-- Smooth, divergence-free initial data with rapidly decaying derivatives for
which unforced Euler has no global smooth solution with finite, uniformly bounded
energy. The stronger result `exists_compact_smooth_euler_singularity` also gives
a positive maximal lifespan and describes the blowup. -/
theorem euler_breakdown_R3 :
    ∃ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ ∧
      ¬ (∃ v p, EulerExistenceAndSmoothnessR3 u₀ v p) := by
  exact ⟨initialDatum.field,
    initialVelocityConditionDecay_of_compact initialDatum.field initialDatum.smooth
      initialDatum_compact initialDatum_divergence, initialDatum_no_global_solution⟩

-- Match the reference's elaboration of ENNReal suprema independently of import order.
attribute [local instance] CompletePartialOrder.toSupSet

/-- Nonzero, compactly supported smooth initial data with a maximal Sobolev
lifespan `0 < Tstar ≤ 1` and uniformly bounded energy before `Tstar`.

For every positive `T`, a solution in the stated Sobolev class exists on `[0,T]`
exactly when `T < Tstar`. The displayed solution's C¹ norm is uniformly bounded
on shorter intervals, and its vorticity time integral is finite there. At `Tstar`,
the C¹ norm has infinite limsup from below, and the vorticity integral over
`[0,Tstar)` diverges.
The conclusion also excludes every global solution in
`EulerExistenceAndSmoothnessR3`. -/
theorem exists_compact_smooth_euler_singularity :
    ∃ (u₀ : ℝ³ → ℝ³) (Tstar : ℝ) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      InitialVelocityConditionDecay u₀ ∧ HasCompactSupport u₀ ∧ u₀ ≠ 0 ∧
      0 < Tstar ∧ Tstar ≤ 1 ∧
      EulerSobolevExistenceAndSmoothnessR3On (Ico 0 Tstar) u₀ v p ∧
      (∃ E : ℝ, ∀ t ∈ Ico (0 : ℝ) Tstar, (∫ x : ℝ³, ‖v x t‖ ^ 2) < E) ∧
      (∀ T : ℝ, 0 < T →
        ((∃ w q, EulerSobolevExistenceAndSmoothnessR3On (Icc 0 T) u₀ w q) ↔ T < Tstar)) ∧
      (∀ T ∈ Ioo 0 Tstar,
        (⨆ t ∈ Icc (0 : ℝ) T, velocityC1Norm (v · t)) < ⊤ ∧
        (∫⁻ t in Ico (0 : ℝ) T, vorticityNorm (v · t)) < ⊤) ∧
      Filter.limsup (fun t : ℝ ↦ velocityC1Norm (v · t)) (𝓝[<] Tstar) = ⊤ ∧
      (∫⁻ t in Ico (0 : ℝ) Tstar, vorticityNorm (v · t)) = ⊤ ∧
      ¬ (∃ w q, EulerExistenceAndSmoothnessR3 u₀ w q) := by
  refine ⟨initialDatum.field, lifespan.duration, maximalVelocityExtension lifespan,
    maximalPressureExtension lifespan, ?_, initialDatum_compact, initialDatum_nonzero,
    lifespan.duration_pos, lifespan_le_one, maximal_sobolevSolution lifespan,
    maximalVelocityExtension_bounded_energy lifespan, ?_, ?_,
    maximalVelocityExtension_c1_limsup lifespan,
    maximalVelocityExtension_vorticity_integral lifespan, initialDatum_no_global_solution⟩
  · exact initialVelocityConditionDecay_of_compact initialDatum.field initialDatum.smooth
      initialDatum_compact initialDatum_divergence
  · intro T hT
    exact maximal_sobolev_existence_iff lifespan T hT
  · intro T hT
    exact ⟨maximalVelocityExtension_c1_locally_bounded lifespan T hT.1 hT.2,
      maximalVelocityExtension_vorticity_locally_integrable lifespan T hT.1 hT.2⟩

/-- Gradient-only form of the singularity. The same compactly supported datum has a
maximal Sobolev lifespan `0 < Tstar ≤ 1`, the spatial supremum of `‖∇v(·,t)‖` is bounded
on every `[0,T]` with `T < Tstar`, and
`limsup_{t → Tstar⁻} sup_x ‖∇v(x,t)‖ = ∞`.
So the velocity gradient by itself blows up, not only the sum `sup |v| + sup |∇v|`
recorded in `exists_compact_smooth_euler_singularity`. -/
theorem exists_compact_smooth_euler_gradient_blowup :
    ∃ (u₀ : ℝ³ → ℝ³) (Tstar : ℝ) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      InitialVelocityConditionDecay u₀ ∧ HasCompactSupport u₀ ∧ u₀ ≠ 0 ∧
      0 < Tstar ∧ Tstar ≤ 1 ∧
      EulerSobolevExistenceAndSmoothnessR3On (Ico 0 Tstar) u₀ v p ∧
      (∀ T : ℝ, 0 < T →
        ((∃ w q, EulerSobolevExistenceAndSmoothnessR3On (Icc 0 T) u₀ w q) ↔ T < Tstar)) ∧
      (∀ T ∈ Ioo 0 Tstar,
        (⨆ t ∈ Icc (0 : ℝ) T, ⨆ x, ENNReal.ofReal ‖fderiv ℝ (v · t) x‖) < ⊤) ∧
      Filter.limsup (fun t : ℝ ↦ ⨆ x, ENNReal.ofReal ‖fderiv ℝ (v · t) x‖)
        (𝓝[<] Tstar) = ⊤ := by
  refine ⟨initialDatum.field, lifespan.duration, maximalVelocityExtension lifespan,
    maximalPressureExtension lifespan, ?_, initialDatum_compact, initialDatum_nonzero,
    lifespan.duration_pos, lifespan_le_one, maximal_sobolevSolution lifespan,
    fun T hT ↦ maximal_sobolev_existence_iff lifespan T hT,
    fun T hT ↦ maximalVelocityExtension_gradient_locally_bounded lifespan T hT.1 hT.2,
    maximalVelocityExtension_gradient_limsup lifespan⟩
  exact initialVelocityConditionDecay_of_compact initialDatum.field initialDatum.smooth
    initialDatum_compact initialDatum_divergence

end Euler

set_option linter.hashCommand false

/-- info: 'Euler.euler_breakdown_R3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Euler.euler_breakdown_R3

/--
info: 'Euler.exists_compact_smooth_euler_gradient_blowup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Euler.exists_compact_smooth_euler_gradient_blowup

/--
info: 'Euler.exists_compact_smooth_euler_singularity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Euler.exists_compact_smooth_euler_singularity
