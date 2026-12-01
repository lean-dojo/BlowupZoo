/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.CartesianReconstruction
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.LocalLipschitz
public import NavierStokes.Nonuniqueness.Profile.Smoothness
public import PDE.Analysis.Calculus.Radial.OriginDifferentiability
public import PDE.Fluid.Incompressible.RemovableDivergence

/-!
# Regularity of the odd finite-rank fields through the origin

Every physical factor of the layout is a smooth even function of the radius. Each mode splits
into such factors times smooth Cartesian angular kernels: a later meridional column into its
radial and polar factors, which vanish at the origin; the first column into the factor `F + G`,
which vanishes at the origin, the centred polar factor `G - G(0)` times the axial unit vector,
and the constant axial vector `-G(0) e₃`; a swirl column into its factor, which vanishes at the
origin. An even factor vanishing at the origin vanishes to second order, so every such product
is continuously differentiable on the whole space with zero derivative at the origin
(`PDE.Analysis.Radial.contDiff_one_radial_smul_normalize_of_even`).

Hence the Cartesian field is continuously differentiable on all of space, its derivative
vanishes at the origin, and it is smooth off the origin, including on the symmetry axis. Its
divergence is continuous and vanishes off the origin, so it vanishes everywhere, and the field
is distributionally divergence free. The second derivatives are not continuous at the origin
in general: a column of odd degree at least five carries a term of order `r²` whose angular
dependence is not that of a polynomial.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open Polynomial Metric PDE.FDeriv.Spherical
open NavierStokes.SpectralProfile (radialAngularKernel polarAngularKernel swirlAngularKernel
  contDiff_radialAngularKernel contDiff_polarAngularKernel contDiff_swirlAngularKernel
  contDiff_radialAngularKernel_infty contDiff_polarAngularKernel_infty
  contDiff_swirlAngularKernel_infty contDiffAt_radial_smul_normalize)
open NavierStokes.SpectralProfile.Eigenpair (angularPolynomial angularPolynomial_first
  physicalRadialMode contDiff_physicalRadialMode_infty)
open PDE.Analysis.Radial (contDiff_one_radial_smul_normalize_of_even
  hasFDerivAt_radial_smul_normalize_zero_of_even)
open scoped NNReal Topology BigOperators

/-- Every physical factor of the layout is smooth. -/
theorem contDiff_physicalOddRadialMode {N : ℕ} (scale : ℝ) (l : ℕ) (c : Fin N → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalOddRadialMode scale l c) :=
  contDiff_physicalRadialMode_infty scale 0 _

/-- Every physical factor of the layout is twice continuously differentiable. -/
theorem contDiff_two_physicalOddRadialMode {N : ℕ} (scale : ℝ) (l : ℕ) (c : Fin N → ℝ) :
    ContDiff ℝ 2 (physicalOddRadialMode scale l c) :=
  (contDiff_physicalOddRadialMode scale l c).of_le (by simp)

namespace OddCoefficients

variable {M L : ℕ} (B : OddCoefficients M L)

/-- The meridional mode splits into physical radial factors and normalized angular kernels. -/
theorem cartesianMeridionalMode_split (l : Fin L) (x : ℝ^3) :
    B.cartesianMeridionalMode l x =
      physicalOddRadialMode B.scale l (fun m ↦ B.radial m l) ‖x‖ •
        radialAngularKernel (angularPolynomial L l) (NormedSpace.normalize x) +
      physicalOddRadialMode B.scale l (oddPolarCoefficients (fun m ↦ B.radial m l) l) ‖x‖ •
        polarAngularKernel (angularPolynomial L l) (NormedSpace.normalize x) := by
  exact NavierStokes.SpectralProfile.meridionalField_split _ _ _ x

/-- The first meridional mode splits into the factor `F + G`, which vanishes at the origin, the
centred polar factor along the axis, and the constant axial vector `-G(0) e₃`. -/
theorem cartesianMeridionalMode_first_split (l : Fin L) (hl : l.val = 0) (x : ℝ^3) :
    B.cartesianMeridionalMode l x =
      (physicalOddRadialMode B.scale l (fun m ↦ B.radial m l) ‖x‖ +
          physicalOddRadialMode B.scale l (oddPolarCoefficients (fun m ↦ B.radial m l) l) ‖x‖) •
        radialAngularKernel X (NormedSpace.normalize x) -
      (physicalOddRadialMode B.scale l (oddPolarCoefficients (fun m ↦ B.radial m l) l) ‖x‖ -
          physicalOddRadialMode B.scale l (oddPolarCoefficients (fun m ↦ B.radial m l) l) 0) •
        EuclideanSpace.single (2 : Fin 3) 1 -
      physicalOddRadialMode B.scale l (oddPolarCoefficients (fun m ↦ B.radial m l) l) 0 •
        EuclideanSpace.single (2 : Fin 3) 1 := by
  rw [cartesianMeridionalMode, angularPolynomial_first l hl]
  ext i
  simp only [meridionalField, radialAngularKernel, eval_X, derivative_X, eval_one,
    NormedSpace.normalize, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    polarCosine, div_eq_mul_inv]
  ring

/-- The swirl mode is its physical radial factor times a normalized angular kernel. -/
theorem cartesianAzimuthalMode_split (l : Fin L) (x : ℝ^3) :
    B.cartesianAzimuthalMode l x =
      physicalOddRadialMode B.scale vanishingCosineBranch (fun m ↦ B.swirl m l) ‖x‖ •
        swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ) + 1)) (NormedSpace.normalize x) := by
  exact NavierStokes.SpectralProfile.azimuthalField_split _ _ x

/-- The first column has `F(0) + G(0) = 0`. -/
private theorem first_sum_zero (l : Fin L) (hl : l.val = 0) :
    physicalOddRadialMode B.scale l (fun m ↦ B.radial m l) 0 +
      physicalOddRadialMode B.scale l (oddPolarCoefficients (fun m ↦ B.radial m l) l) 0 = 0 := by
  rw [physicalOddRadialMode_polar_zero_first _ _ l hl, physicalOddRadialMode_zero, hl]
  simp

/-- Each meridional mode is continuously differentiable on the whole space. -/
theorem contDiff_one_cartesianMeridionalMode (l : Fin L) :
    ContDiff ℝ 1 (B.cartesianMeridionalMode l) := by
  set F := physicalOddRadialMode B.scale l (fun m ↦ B.radial m l)
  set G := physicalOddRadialMode B.scale l (oddPolarCoefficients (fun m ↦ B.radial m l) l)
  have hF := contDiff_two_physicalOddRadialMode B.scale l (fun m ↦ B.radial m l)
  have hG := contDiff_two_physicalOddRadialMode B.scale l
    (oddPolarCoefficients (fun m ↦ B.radial m l) l)
  have hFe : ∀ r, F (-r) = F r := physicalOddRadialMode_neg B.scale l _
  have hGe : ∀ r, G (-r) = G r := physicalOddRadialMode_neg B.scale l _
  by_cases hl : l.val = 0
  · rw [show B.cartesianMeridionalMode l = _ from
      funext (B.cartesianMeridionalMode_first_split l hl)]
    have h1 := contDiff_one_radial_smul_normalize_of_even (f := fun r ↦ F r + G r)
      (hF.add hG) (fun r ↦ by rw [hFe, hGe]) (B.first_sum_zero l hl)
      (contDiff_radialAngularKernel X)
    have h2 := contDiff_one_radial_smul_normalize_of_even (f := fun r ↦ G r - G 0)
      (H := fun _ : ℝ^3 ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (hG.sub contDiff_const) (fun r ↦ by rw [hGe]) (sub_self _) contDiff_const
    exact (h1.sub h2).sub contDiff_const
  · rw [show B.cartesianMeridionalMode l = _ from funext (B.cartesianMeridionalMode_split l)]
    have hl' : (l : ℕ) ≠ 0 := hl
    exact (contDiff_one_radial_smul_normalize_of_even hF hFe
      (physicalOddRadialMode_zero_of_ne_zero _ hl' _)
      (contDiff_radialAngularKernel (angularPolynomial L l))).add
      (contDiff_one_radial_smul_normalize_of_even hG hGe
        (physicalOddRadialMode_zero_of_ne_zero _ hl' _)
        (contDiff_polarAngularKernel (angularPolynomial L l)))

/-- Each swirl mode is continuously differentiable on the whole space. -/
theorem contDiff_one_cartesianAzimuthalMode (l : Fin L) :
    ContDiff ℝ 1 (B.cartesianAzimuthalMode l) := by
  rw [show B.cartesianAzimuthalMode l = _ from funext (B.cartesianAzimuthalMode_split l)]
  exact contDiff_one_radial_smul_normalize_of_even
    (contDiff_two_physicalOddRadialMode B.scale _ _) (physicalOddRadialMode_neg B.scale _ _)
    (physicalOddRadialMode_zero_of_ne_zero _ vanishingCosineBranch_ne_zero _)
    (contDiff_swirlAngularKernel _)

/-- The Cartesian field is continuously differentiable on the whole space, including the origin
and the symmetry axis. -/
theorem contDiff_one_cartesianVelocity : ContDiff ℝ 1 B.cartesianVelocity := by
  change ContDiff ℝ 1 (fun x ↦ ∑ l : Fin L,
    (B.cartesianMeridionalMode l x + B.cartesianAzimuthalMode l x))
  exact ContDiff.sum fun l _ ↦
    (B.contDiff_one_cartesianMeridionalMode l).add (B.contDiff_one_cartesianAzimuthalMode l)

/-- The Cartesian field is locally Lipschitz. -/
theorem locallyLipschitz_cartesianVelocity : LocallyLipschitz B.cartesianVelocity :=
  B.contDiff_one_cartesianVelocity.locallyLipschitz

/-- The Cartesian field is continuous on all of space. -/
theorem continuous_cartesianVelocity : Continuous B.cartesianVelocity :=
  B.contDiff_one_cartesianVelocity.continuous

/-- The Cartesian field is differentiable everywhere. -/
theorem differentiable_cartesianVelocity : Differentiable ℝ B.cartesianVelocity :=
  B.contDiff_one_cartesianVelocity.differentiable one_ne_zero

/-- The Cartesian derivative is continuous on all of space. -/
theorem continuous_fderiv_cartesianVelocity : Continuous (fderiv ℝ B.cartesianVelocity) :=
  B.contDiff_one_cartesianVelocity.continuous_fderiv one_ne_zero

/-- On each finite radius ball the derivative is bounded. -/
theorem exists_bound_fderiv_cartesianVelocity (R : ℝ) :
    ∃ K : ℝ≥0, ∀ x : ℝ^3, ‖x‖ ≤ R → ‖fderiv ℝ B.cartesianVelocity x‖ ≤ K := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ^3) R).exists_bound_of_continuousOn
    B.continuous_fderiv_cartesianVelocity.continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩, fun x hx ↦ ?_⟩
  have hmem : x ∈ closedBall (0 : ℝ^3) R := by
    rwa [mem_closedBall, dist_zero_right]
  exact (hC x hmem).trans (le_max_left _ _)

/-- Each meridional mode is smooth away from the origin, including on the symmetry axis. -/
theorem contDiffAt_cartesianMeridionalMode (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (B.cartesianMeridionalMode l) x := by
  rw [show B.cartesianMeridionalMode l = _ from funext (B.cartesianMeridionalMode_split l)]
  exact (contDiffAt_radial_smul_normalize (contDiff_physicalOddRadialMode B.scale l _)
    (contDiff_radialAngularKernel_infty (angularPolynomial L l)) hx).add
    (contDiffAt_radial_smul_normalize (contDiff_physicalOddRadialMode B.scale l _)
      (contDiff_polarAngularKernel_infty (angularPolynomial L l)) hx)

/-- Each swirl mode is smooth away from the origin, including on the symmetry axis. -/
theorem contDiffAt_cartesianAzimuthalMode (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (B.cartesianAzimuthalMode l) x := by
  rw [show B.cartesianAzimuthalMode l = _ from funext (B.cartesianAzimuthalMode_split l)]
  exact contDiffAt_radial_smul_normalize (contDiff_physicalOddRadialMode B.scale _ _)
    (contDiff_swirlAngularKernel_infty _) hx

/-- The Cartesian field has every classical derivative off the origin. -/
theorem contDiffAt_cartesianVelocity {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) B.cartesianVelocity x := by
  unfold cartesianVelocity
  apply ContDiffAt.sum
  intro l _
  exact (B.contDiffAt_cartesianMeridionalMode l hx).add
    (B.contDiffAt_cartesianAzimuthalMode l hx)

/-- The finite field is incompressible in distributions on all of space. -/
theorem distributionallyDivergenceFree_cartesianVelocity :
    IncompressibleFlow.DistributionallyDivergenceFree B.cartesianVelocity := by
  apply IncompressibleFlow.distributionallyDivergenceFree_of_continuous_off_countable
    (n := 2) (s := {0}) B.continuous_cartesianVelocity (Set.countable_singleton 0)
  · intro x hx
    exact B.differentiableAt_cartesianVelocity (by simpa only [Set.mem_singleton_iff] using hx)
  · intro x hx
    exact B.divergence_cartesianVelocity (by simpa only [Set.mem_singleton_iff] using hx)

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
