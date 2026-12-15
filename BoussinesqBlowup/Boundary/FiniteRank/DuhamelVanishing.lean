module

public import BoussinesqBlowup.Boundary.Interfaces.Bundle
public import BoussinesqBlowup.Boundary.FiniteRank.JetEvolution
import PDE.Analysis.Calculus.HolderInterpolation
import PDE.FDeriv.PartialDeriv.WithinVanishing
import PDE.Fluid.Incompressible.HalfPlane.VelocityBoundary

/-!
# Vanishing of the stopped finite-mode sum

## Motivation
Does integration against a continuous coefficient preserve the zero jets at the origin?

## The idea
The separated representation gives regularity; the value and derivative vanish under the time
integral. Taylor's theorem on the convex half-plane gives a quadratic bound for each fixed time.

## Main results
* `Certificates.vanishesToOrder_duhamelSum_component` (all): every component vanishes quadratically.
* `Certificates.contDiff_duhamelSum_component` (all): each component is three times differentiable.

## Relations
Uses `FiniteRankData.SeparatedSolution.duhamelSum_component_eq` and the zero mode jets.
Both the planar and cylinder observations use this half-plane result.

## What stays open
The Taylor constant need not be uniform in time without a further estimate.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE IncompressibleFlow

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- With the bundle, every component of a Duhamel sum
`∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds` of the modes, for coefficients continuous on `[0, t]`, is a finite
combination of the `C³` spatial states of a separated representation, hence `C³`. -/
theorem Certificates.contDiff_duhamelSum_component
    (C : Certificates P D B) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) (j : Fin 3) :
    ContDiff ℝ 3 ((D.duhamelSum a t).component j) := by
  obtain ⟨R, hfield, -, -, -⟩ := C.separated.exists_separated
  rw [R.duhamelSum_component_eq ht ha j]
  exact R.contDiff_remainderField hfield a t j

/-- **A Duhamel sum of the modes vanishes to second order at the origin**: with the certificate
bundle and coefficients continuous on `[0, t]`, every component of
`∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds` is `O(|x|²)` at the origin within the closed upper half-plane,
since the values and the first derivatives of the modes vanish there. -/
theorem Certificates.vanishesToOrder_duhamelSum_component
    {B : Budgets D} (C : Certificates P D B) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) (j : Fin 3) :
    VanishesToOrder 2 ((D.duhamelSum a t).component j) := by
  have hreg := C.contDiff_duhamelSum_component ht ha j
  obtain ⟨Rs, -, -, -, -⟩ := C.separated.exists_separated
  have hm : ∀ m τ, 0 ≤ τ → (D.solution m τ).component j 0 = 0 ∧
      ∀ i : Fin 2, (∂[i] ((D.solution m τ).component j)) 0 = 0 := fun m τ hτ ↦
    (C.spaceTime.vanishes m τ j hτ).eq_zero_of_two
      (((C.spaceTime.regular m τ j hτ).1.differentiable (by norm_num)) 0)
  have h0 : (D.duhamelSum a t).component j 0 = 0 :=
    FiniteRankData.duhamelSum_component_eq_zero_of_forall ht j fun m τ hτ ↦ (hm m τ hτ).1
  have hd : fderivWithin ℝ ((D.duhamelSum a t).component j) {x | 0 ≤ x 1} 0 = 0 := by
    rw [((hreg.differentiable (by norm_num)) 0).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_closedUpper 0 (by simp)), ← fderivWithin_univ]
    refine PDE.fderivWithin_eq_zero_of_partialDerivWithin fun i ↦ ?_
    rw [PDE.partialDerivWithin_univ]
    exact Rs.partialDeriv_duhamelSum_eq_zero ht ha j i fun m τ hτ ↦ (hm m τ hτ).2 i
  have hO := PDE.isBigO_sq_of_contDiffOn PDE.Analysis.convex_closedUpperHalfPlane
    uniqueDiffOn_closedUpper (by simp) (hreg.contDiffOn.of_le (by norm_num)) h0 hd
  simpa [VanishesToOrder] using hO

end Boussinesq.BoundaryBlowup
