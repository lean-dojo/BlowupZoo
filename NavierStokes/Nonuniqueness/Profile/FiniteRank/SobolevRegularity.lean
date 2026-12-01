/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Decay
public import NavierStokes.Nonuniqueness.Profile.WholeSpaceSobolev
public import PDE.Fluid.Incompressible.LerayProjection

/-!
# Whole-space energy and H¹ realization of decaying finite-rank fields

Inverse-square velocity decay gives `Lᵖ` for every finite `p > 3/2`, in particular finite
kinetic energy, and the nonsingular derivative majorant gives the same for the Cartesian
derivative. The ordinary partial derivatives represent global weak derivatives, since the field
is locally Lipschitz. The components are therefore whole-space H¹ functions whose base and
first derivative representatives are the Cartesian field and its partial derivatives, and the
sum of the diagonal weak derivatives vanishes. The `L²` class lies in the closed solenoidal
subspace. Only a positive scale is assumed.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory Filter SobolevSpace SobolevSpace.GraphSpace IncompressibleFlow
open NavierStokes.SpectralProfile (memLp_fderiv_of_one_add_norm_sq_bound
  memLp_partialDeriv_component_of_memLp_fderiv exists_solenoidal_wholeSpace_H1_of_locallyLipschitz)
open scoped ENNReal Topology Sobolev

namespace DecayingCoefficients

variable {M L : ℕ} (B : DecayingCoefficients M L)

/-- The velocity belongs to every finite whole-space `Lᵖ` with `p > 3/2`. -/
theorem memLp_cartesianVelocity (hscale : 0 < B.scale) {p : ℝ≥0∞} (hp : 3 / 2 < p.toReal) :
    MemLp B.cartesianVelocity p volume := by
  obtain ⟨C, hC, hbound⟩ := B.exists_one_add_norm_sq_bound_cartesianVelocity hscale
  exact PDE.Analysis.Radial.memLp_of_one_add_norm_pow_bound
    B.continuous_cartesianVelocity.aestronglyMeasurable hC (k := 2)
    (Eventually.of_forall hbound) (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)

/-- In particular, every decaying finite field has finite whole-space kinetic energy. -/
theorem memLp_two_cartesianVelocity (hscale : 0 < B.scale) :
    MemLp B.cartesianVelocity 2 volume :=
  B.memLp_cartesianVelocity hscale (p := 2) (by norm_num)

/-- The derivative belongs to every finite whole-space `Lᵖ` with `p > 3/2`. -/
theorem memLp_fderiv_cartesianVelocity (hscale : 0 < B.scale) {p : ℝ≥0∞}
    (hp : 3 / 2 < p.toReal) : MemLp (fderiv ℝ B.cartesianVelocity) p volume :=
  memLp_fderiv_of_one_add_norm_sq_bound
    (B.exists_one_add_norm_sq_bound_fderiv_cartesianVelocity hscale) hp

/-- In particular, every decaying finite field has finite whole-space gradient energy. -/
theorem memLp_two_fderiv_cartesianVelocity (hscale : 0 < B.scale) :
    MemLp (fderiv ℝ B.cartesianVelocity) 2 volume :=
  B.memLp_fderiv_cartesianVelocity hscale (p := 2) (by norm_num)

/-- Scalar partial derivative representatives inherit the derivative `Lᵖ` bounds. -/
theorem memLp_partialDeriv_cartesianVelocity_component (hscale : 0 < B.scale) {p : ℝ≥0∞}
    (hp : 3 / 2 < p.toReal) (i j : Fin 3) :
    MemLp (PDE.partialDeriv j (fun x ↦ B.cartesianVelocity x i)) p volume :=
  memLp_partialDeriv_component_of_memLp_fderiv B.differentiableAt_cartesianVelocity
    (B.memLp_fderiv_cartesianVelocity hscale hp) i j

/-- Every decaying finite field has global H¹ components with its weak derivative
representatives and zero weak divergence. -/
theorem exists_solenoidal_sobolev_cartesianVelocity (hscale : 0 < B.scale) :
    ∃ U : Fin 3 → H¹(ℝ^3),
      (∀ i, baseRepresentative (U i) =ᵐ[domainMeasure 3 Set.univ]
        (fun x ↦ B.cartesianVelocity x i)) ∧
      (∀ i j, (wkpCoordinateCLM (singleDerivIndex 3 j) (U i) : ℝ^3 → ℝ)
        =ᵐ[domainMeasure 3 Set.univ]
          PDE.partialDeriv j (fun x ↦ B.cartesianVelocity x i)) ∧
      negativeDivergence U = 0 :=
  exists_solenoidal_wholeSpace_H1_of_locallyLipschitz B.locallyLipschitz_cartesianVelocity
    B.differentiableAt_cartesianVelocity B.divergence_cartesianVelocity
    (B.memLp_two_cartesianVelocity hscale) (B.memLp_two_fderiv_cartesianVelocity hscale)

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
