/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Decay
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Symmetry
public import NavierStokes.Nonuniqueness.Profile.WholeSpaceVelocity
public import PDE.Fluid.Incompressible.LerayProjection

/-!
# Whole-space energy and the odd energy space

Inverse-square velocity decay gives `Lᵖ` for every finite `p > 3/2`, in particular finite
kinetic energy, and the nonsingular derivative majorant gives the same for the Cartesian
derivative. The field is continuously differentiable, so its classical partial derivatives are
its weak derivatives, and with zero divergence it is the representative of a divergence-free
element `velocityH1` of the whole-space velocity space `H¹(ℝ³)³`. That element lies in the odd
sector `Nonuniqueness.oddSectorH1`, its mass and gradient coordinates are the components of the
field and their classical partial derivatives almost everywhere, and its squared norm is the
kinetic energy plus the gradient energy. The `L²` class lies in the closed solenoidal subspace.
Only a positive scale is assumed.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory Filter SobolevSpace SobolevSpace.GraphSpace IncompressibleFlow
open NavierStokes.SpectralProfile (memLp_fderiv_of_one_add_norm_sq_bound
  memLp_partialDeriv_component_of_memLp_fderiv
  exists_solenoidal_velocityH1_of_locallyLipschitz)
open scoped ENNReal Topology Sobolev SobolevSpace.WholeSpaceHilbert

namespace OddCoefficients

variable {M L : ℕ} (B : OddCoefficients M L)

/-- The velocity belongs to every finite whole-space `Lᵖ` with `p > 3/2`. -/
theorem memLp_cartesianVelocity (hscale : 0 < B.scale) {p : ℝ≥0∞} (hp : 3 / 2 < p.toReal) :
    MemLp B.cartesianVelocity p volume := by
  obtain ⟨C, hC, hbound⟩ := B.exists_one_add_norm_sq_bound_cartesianVelocity hscale
  exact PDE.Analysis.Radial.memLp_of_one_add_norm_pow_bound
    B.continuous_cartesianVelocity.aestronglyMeasurable hC (k := 2)
    (Eventually.of_forall hbound) (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)

/-- In particular, every finite field has finite whole-space kinetic energy. -/
theorem memLp_two_cartesianVelocity (hscale : 0 < B.scale) :
    MemLp B.cartesianVelocity 2 volume :=
  B.memLp_cartesianVelocity hscale (p := 2) (by norm_num)

/-- The derivative belongs to every finite whole-space `Lᵖ` with `p > 3/2`. -/
theorem memLp_fderiv_cartesianVelocity (hscale : 0 < B.scale) {p : ℝ≥0∞}
    (hp : 3 / 2 < p.toReal) : MemLp (fderiv ℝ B.cartesianVelocity) p volume :=
  memLp_fderiv_of_one_add_norm_sq_bound
    (B.exists_one_add_norm_sq_bound_fderiv_cartesianVelocity hscale) hp

/-- In particular, every finite field has finite whole-space gradient energy. -/
theorem memLp_two_fderiv_cartesianVelocity (hscale : 0 < B.scale) :
    MemLp (fderiv ℝ B.cartesianVelocity) 2 volume :=
  B.memLp_fderiv_cartesianVelocity hscale (p := 2) (by norm_num)

/-- Scalar partial derivative representatives inherit the derivative `Lᵖ` bounds. -/
theorem memLp_partialDeriv_cartesianVelocity_component (hscale : 0 < B.scale) {p : ℝ≥0∞}
    (hp : 3 / 2 < p.toReal) (i j : Fin 3) :
    MemLp (PDE.partialDeriv j (fun x ↦ B.cartesianVelocity x i)) p volume :=
  memLp_partialDeriv_component_of_memLp_fderiv B.differentiableAt_cartesianVelocity
    (B.memLp_fderiv_cartesianVelocity hscale hp) i j

/-- The field is the representative of a divergence-free element of the whole-space velocity
space whose gradient coordinates are its classical partial derivatives. -/
theorem exists_solenoidal_velocityH1 (hscale : 0 < B.scale) :
    ∃ w : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)), Stationary.divergenceCLM w = 0 ∧
      Stationary.representative w =ᵐ[volume] B.cartesianVelocity ∧
      ∀ i j, (Stationary.gradientCLM w i j : ℝ^3 → ℝ) =ᵐ[volume]
        PDE.partialDeriv j (fun x ↦ B.cartesianVelocity x i) :=
  exists_solenoidal_velocityH1_of_locallyLipschitz B.locallyLipschitz_cartesianVelocity
    B.differentiableAt_cartesianVelocity B.divergence_cartesianVelocity
    (B.memLp_two_cartesianVelocity hscale) (B.memLp_two_fderiv_cartesianVelocity hscale)

/-- The field as an element of the whole-space velocity space `H¹(ℝ³)³`. -/
def velocityH1 (hscale : 0 < B.scale) : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)) :=
  (B.exists_solenoidal_velocityH1 hscale).choose

/-- The element has zero weak divergence. -/
theorem divergenceCLM_velocityH1 (hscale : 0 < B.scale) :
    Stationary.divergenceCLM (B.velocityH1 hscale) = 0 :=
  (B.exists_solenoidal_velocityH1 hscale).choose_spec.1

/-- The representative of the element is the Cartesian field almost everywhere. -/
theorem representative_velocityH1 (hscale : 0 < B.scale) :
    Stationary.representative (B.velocityH1 hscale) =ᵐ[volume] B.cartesianVelocity :=
  (B.exists_solenoidal_velocityH1 hscale).choose_spec.2.1

/-- The gradient coordinates of the element are the classical partial derivatives almost
everywhere. -/
theorem gradientCLM_velocityH1_ae (hscale : 0 < B.scale) (i j : Fin 3) :
    (Stationary.gradientCLM (B.velocityH1 hscale) i j : ℝ^3 → ℝ) =ᵐ[volume]
      PDE.partialDeriv j (fun x ↦ B.cartesianVelocity x i) :=
  (B.exists_solenoidal_velocityH1 hscale).choose_spec.2.2 i j

/-- The element lies in the odd sector of the whole-space velocity space. -/
theorem velocityH1_mem_oddSectorH1 (hscale : 0 < B.scale) :
    B.velocityH1 hscale ∈ Nonuniqueness.oddSectorH1 :=
  B.isOddAxisymmetric_cartesianVelocity.congr_ae (B.representative_velocityH1 hscale).symm

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
