/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral
public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntegral.Canonical
public import DeGregorio.Certificates.Residual.Convolution.DerivativeIntegral
public import DeGregorio.Certificates.Residual.Convolution.GlobalRemainder
public import DeGregorio.Dynamics.Continuation.PhysicalAssembly
public import DeGregorio.Dynamics.Physical.InitialTrace
public import DeGregorio.Stability.Forcing.Energy
public import DeGregorio.Stability.Nonlocal.Canonical.Profile
public import DeGregorio.Stability.Refined.Canonical.Certificate

/-!
# Outline of expanding blowup from smooth compact initial data

The De Gregorio model with `a = 1` on the real line is

  `ω_t + u ω_x = u_x ω`,  `u_x = H ω`,

where `H` is the Hilbert transform. The velocity `u` transports the vorticity `ω`
and the factor `u_x` stretches it. Chen, Hou and Huang proved that smooth compactly
supported data can develop an expanding, asymptotically self-similar singularity with
scaling exponent `-1` (Theorem 1 of their paper, in the sense of their Definition 1.1).
This module assembles the certificates and analytic steps proving existence.
`DeGregorio.Blowup` adds uniqueness and joint smoothness of the solution.

## Main results

* `canonical_forcing_energy_le`: the residual of `f₀` in the stationary equation has squared
  weighted energy at most `forcingEnergyUpper = 29663 / (12 × 10¹²)`, about `2.472 × 10⁻⁹`.
* `DeGregorio.blowup`: Theorem 1 of Chen, Hou and Huang. There
  is a smooth, odd, compactly supported datum and a classical solution of the physical
  equation on `(0, T)` with that datum as initial trace, jointly `C¹` on `ℝ × [0, T)` and
  satisfying the equation at `t = 0` with its right time derivative, such that `T` is finite
  and `‖ω(·, t)‖_∞ → ∞` as `t → T`. In the rescaled coordinates the
  vorticity converges in `L²` and in the singular weighted `L²` to a nonzero, odd,
  compactly supported stationary `H¹` profile and the spatial scale tends to infinity.
  The spatial and vorticity scales are driven by one rate, so the similarity exponent
  `-c_l / c_ω` is `-1`.

## How it works

We follow the proof of Chen, Hou and Huang. They pass to dynamically rescaled variables
`ω(x, t) = C_ω(τ)⁻¹ ω̃(x / C_l(τ), τ)` with equal rates `c_l = c_ω = -ũ(10)/10` (their
(3.1) and (4.2)), compute an approximate stationary profile numerically, and show by weighted
`L²` and `H¹` energy estimates that `ω̃` stays close to it. Our profile `f₀` is the cubic
Hermite spline built from their published profile data.

The theorem has no hypotheses. The proof of `DeGregorio.blowup` is the following sequence of
steps.

1. `canonical_forcing_energy_le` (this module) bounds the squared weighted energy of the residual
   of `f₀` in the stationary equation by five weighted integrals of the residual and its
   derivative; by `Certificates.stabilityBudget_valid` (`Certificates.ScalarClosure`) the bound
   lies below `maxForcingEnergy`.
2. `Stability.Nonlocal.Canonical.profileCertificate` (`Stability.Nonlocal.Canonical.Profile`):
   bounds on the coefficients of the operator linearized at `f₀`, a positive damping reserve, and
   `tr(X⁴) < 16` for the Gram matrix `X` of six weighted moments, which controls the nonlocal
   term.
3. `Stability.Refined.Canonical.refined_certificate` (`Stability.Refined.Canonical.Certificate`):
   the corresponding comparison margins, density bound and second Gram trace bound for the
   derivative energy.
4. `exists_normalized_local_trajectory_below_threshold` (`Dynamics.Initialization.Basic`): a
   smooth, odd, compactly supported datum whose difference from `f₀` has squared paper energy
   below `E_*² = 1/4000000`, with its local normalized trajectory (`LocalInitialization`).
5. `LocalInitialization.exists_global_of_fixed_profile_bounds`
   (`Dynamics.Continuation.GlobalExistence`): with steps 1 to 3, trapping keeps the energy at
   most `E_*²`, so the local trajectory extends to a global normalized trajectory `g`.
6. `LocalInitialization.physical_stationary_blowup` (`Dynamics.Continuation.PhysicalAssembly`):
   the time derivative decays, the rescaled vorticity converges to a nonzero stationary profile,
   and the physical fields reconstructed from `g` start from the datum and blow up at their
   finite lifetime `T` (`PhysicalStationaryBlowup`).
7. `LocalInitialization.forwardRate_le` (this module): the common rate of `g` is at most
   `-67/100`, since its energy stays at most `E_*²` (`LocalInitialization.energy_le`).
8. `LocalInitialization.physical_initial_regularity` (`Dynamics.Physical.InitialTrace`): the
   physical vorticity is jointly `C¹` on `ℝ × [0, T)` and satisfies the equation at `t = 0`.

`DeGregorio.Blowup` uses this existence theorem to prove `DeGregorio.blowup_unique`, adding
classicality from the datum, joint smoothness, and uniqueness in the normalized classical class.

The directories carry out the steps of the paper:

* `Profiles` turns the 8001 published samples into the exact reference `f₀`: thirty checked
  binary64 smoothing sweeps, the exact Hermite slope solve on the mesh `i/800`, odd reflection
  and the normalized Hilbert velocity. It also holds the singular energy weights, the smooth
  initial data and the estimates for functions near `f₀`.
* `Certificates` checks the finite inequalities about `f₀`: the slope error `5/2⁵⁵`, the signs
  of the profile and its factors, the weight floors, the five residual integrals and the
  scalar budget of `Certificates.ScalarClosure`.
* `LinearStability` holds the weighted energy estimates for the rescaled equation (Sections 4.2
  and 4.4 of the paper), with the profile, weights and certificates as inputs. It imports no
  numerical data.
* `Stability` proves linear production at most `-(3/20) E²`
  (`Stability.linearEnergyProduction_le_energy_of_spatial_certificates`), the cubic nonlinear
  bound, the forcing budget, the energy evolution along a trajectory and the decay of the time
  derivative at rate `1/125` (`Stability.TimeDerivative`).
* `Dynamics` starts from the smooth datum (`Dynamics.Initialization`,
  `Dynamics.LocalTrajectory`), continues the solution for all rescaled time while its energy
  stays below `1/2000` (`Dynamics.Continuation`), passes to a nonzero stationary
  limit (`IsClassicalRescaledSolutionOn.exists_nonzero_stationary_limit_of_energy_bound`),
  returns to physical time with a finite lifetime (`Dynamics.Physical`) and proves the
  self-similar statements (`Dynamics.Similarity`). `Dynamics.Continuation.PhysicalAssembly`
  joins these stages.

The energy closes because the residual budget `29663 / (12 × 10¹²)`, about `2.47192 × 10⁻⁹`,
lies below `maxForcingEnergy = 2.5 × 10⁻⁹`, the largest squared forcing that the decay `3/10`,
the cubic coefficient `100` and the radius `1/2000` allow. The limit is nonzero because `f₀`
takes the value `-5764596871675169 / 2⁶²` at the first knot `x = 1/800`, and every limit
within the trapped energy of `f₀` stays below `-1/1000` there.

Chen, Hou and Huang verified their numerical inequalities with interval arithmetic in MATLAB
and INTLAB. We check finite rational and binary64 inequalities with `cega`, in the kernel under
the default certificate profile, and analytic soundness theorems turn those checks into
inequalities for real functions on whole intervals, with the error between candidate data and the
exact profile included. The canonical
forcing bound is one instance of the parameterized five-integral estimate
`weightedEnergySquared_canonicalResidual_le_of_integral_bounds`.

Further statements of the paper about the same solution are proved as well: the blowup rate and
the self-similar form (1.5) in
`Dynamics.Similarity.Asymptotics`, Remarks 1.3 and 1.4 in `Dynamics.Similarity.Quotient`, and
the weighted `H¹` bound of the limit and its slope at the origin in
`Dynamics.Convergence.Derivative` and `Dynamics.Convergence.Origin`.
`DeGregorioBlowup.deGregorio_blowup_extended` in `Comparator.Extended` collects them with the
definitions of the Comparator statement file.

## Implementation notes

The equation-level theory is LeanPDE's `PDE.Fluid.DeGregorio`
(https://github.com/Robertboy18/PDEAtlas): the model with its Hilbert velocity, characteristics,
Picard local existence, uniqueness, reflection, energy identities, dynamic rescaling and the
smoothness bootstrap. This library adds the reference profile, its certificates, the weighted
stability estimates and the blowup argument. Uniqueness in the class `IsClassicalSolutionFrom`
is LeanPDE's `PDE.Fluid.DeGregorio.Uniqueness.Classical`, applied in
`Dynamics.Classical.Uniqueness`. Smoothness comes from LeanPDE's bootstrap along
characteristics, `PDE.Fluid.DeGregorio.Iteration.Smoothness.Bootstrap`, applied slab by slab
in `Dynamics.Classical.Smoothness`, and joint smoothness in space and time from
`PDE.Fluid.DeGregorio.Regularity.Joint`. The `cas` and `cega` tactics and the exact rational
and binary64 numerics are SymLean's (https://github.com/Robertboy18/SymLean), the binary64
formats in which we replay the published data are FloatLib's
(https://github.com/lean-dojo/FloatLib), and the analysis rests on Mathlib. LeanPDE, SymLean and
Mathlib are released under the Apache 2.0 license, FloatLib under the MIT license.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Theorem 1, Definition 1.1 and Remarks 1.3 and 1.4; the proof is Section 4 and the
  supplementary material.
* P. Constantin, P. D. Lax and A. Majda, *A simple one-dimensional model for the
  three-dimensional vorticity equation*, Comm. Pure Appl. Math. 38 (1985), no. 6, 715–724,
  [doi:10.1002/cpa.3160380605](https://doi.org/10.1002/cpa.3160380605).
  The model with `a = 0`.
* S. De Gregorio, *On a one-dimensional model for the three-dimensional vorticity equation*,
  J. Stat. Phys. 59 (1990), no. 5–6, 1251–1263,
  [doi:10.1007/BF01334750](https://doi.org/10.1007/BF01334750). The model with `a = 1`.
* S. De Gregorio, *A partial differential equation arising in a 1D model for the 3D vorticity
  equation*, Math. Methods Appl. Sci. 19 (1996), no. 15, 1233–1255,
  [doi:10.1002/(SICI)1099-1476(199610)19:15<1233::AID-MMA828>3.0.CO;2-W](https://doi.org/10.1002/%28SICI%291099-1476%28199610%2919%3A15%3C1233%3A%3AAID-MMA828%3E3.0.CO%3B2-W).
  A further study of the model.
* H. Okamoto, T. Sakajo and M. Wunsch, *On a generalization of the Constantin–Lax–Majda equation*,
  Nonlinearity 21 (2008), no. 10, 2447–2461,
  [doi:10.1088/0951-7715/21/10/013](https://doi.org/10.1088/0951-7715/21/10/013).
  The family with a real parameter `a`.
* The mathlib Community, *The Lean mathematical library*, in Proceedings of the 9th ACM SIGPLAN
  International Conference on Certified Programs and Proofs (CPP 2020), ACM, 2020, 367–381,
  [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824).
-/


public noncomputable section

open MeasureTheory Set PDE.Analysis
open _root_.DeGregorio _root_.DeGregorio.LinearStability
open scoped ContDiff

namespace DeGregorio.Dynamics

open Profiles Stability Certificates

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10

/-- The stationary residual `F₀` of the reference profile `f₀`, with its own
normalization rate `c₀ = -u₀(10)/10`, has squared energy bounded by the
exact combination of the five certified residual integrals. -/
theorem canonical_forcing_energy_le :
    weightedEnergySquared originCutoff rightCutoff f₀
      (stationaryResidual 1 c₀ c₀ f₀ u₀) ≤ forcingEnergyUpper := by
  rw [← canonicalResidual_eq_stationaryResidual]
  exact (weightedEnergySquared_canonicalResidual_le_of_integral_bounds
    Residual.integral_canonicalResidual_leftWeighted_sq_le
    Residual.RightNormalizedIntegral.integral_canonical_sq_le
    Residual.Convolution.integral_canonicalResidual_sq_le
    Residual.Convolution.integral_canonicalResidualDeriv_leftWeighted_sq_le
    Residual.Convolution.integral_canonicalResidualDeriv_sq_le)

/-- The paper energy of `g(·, s) - f₀` stays at most `E_*²` at every forward time. -/
theorem LocalInitialization.energy_le (p : LocalInitialization (energyThreshold ^ 2))
    (g : GlobalNormalizedH2Trajectory p.datum) {s : ℝ} (hs : 0 ≤ s) :
    weightedEnergySquared originCutoff rightCutoff f₀
      (fun x ↦ g.fields.vorticity x s - f₀ x) ≤ energyThreshold ^ 2 :=
  p.global_weightedEnergySquared_le_threshold g le_rfl
    Stability.Nonlocal.Canonical.profileCertificate.toNonlocalCertificate
    Stability.Refined.Canonical.refined_certificate
    (canonical_forcing_energy_le.trans_lt stabilityBudget_valid.forcing_lt) hs

/-- The common normalization rate is at most `-67/100` at every forward time. -/
theorem LocalInitialization.forwardRate_le (p : LocalInitialization (energyThreshold ^ 2))
    (g : GlobalNormalizedH2Trajectory p.datum) {τ : ℝ} (hτ : 0 ≤ τ) :
    g.forwardRate τ ≤ -(67 / 100) := by
  rw [g.forwardRate_of_nonneg hτ]
  exact (p.global_rate_le_neg_of_energy g hτ (p.energy_le g hτ)).trans_eq (by norm_num)

/-- Theorem 1 of Chen, Hou and Huang. There are a smooth, odd, compactly supported
datum `p.datum`, whose difference from `f₀` has squared paper energy below `1/4000000`,
and a global rescaled trajectory `g` extending its local solution, such that the
physical fields reconstructed from `g` solve the De Gregorio equation on `(0, T)` and start
from `p.datum` with the normalized principal-value velocity, and the physical vorticity blows
up at the finite lifetime `T`: its uniform norm diverges and, in the evolving coordinates, it
converges in `L²` and weighted `L²` to a nonzero compactly supported stationary `H¹` profile
(`PhysicalStationaryBlowup`). The physical vorticity is jointly `C¹` on `ℝ × [0, T)` and
satisfies the equation at `t = 0` with its right time derivative. -/
theorem _root_.DeGregorio.blowup :
    ∃ (p : LocalInitialization (Certificates.energyThreshold ^ 2))
      (g : GlobalNormalizedH2Trajectory p.datum),
      let data := DynamicRescalingData.ofRates g.forwardRate g.forwardRate
      let fields := EvolvedSpatial.actualFields g.fields.vorticity
      let physical := physicallyReconstructedFields data fields
      (∀ t ∈ Ico 0 p.duration,
        (∀ x, g.fields.vorticity x t = p.fields.vorticity x t) ∧
        (∀ x, g.fields.velocity x t = p.fields.velocity x t) ∧ g.rate t = p.rate t) ∧
      Nonempty (PhysicalStationaryBlowup fields g.forwardRate g.forwardRate
        (Ioo 0 data.lifetime)) ∧
        (fun x ↦ physical.vorticity x 0) = p.datum ∧
        (fun x ↦ physical.velocity x 0) = hilbertPVVelocity p.datum ∧
        ContDiff ℝ ∞ (fun x ↦ physical.vorticity x 0) ∧
        HasCompactSupport (fun x ↦ physical.vorticity x 0) ∧
        (∀ x, ContinuousWithinAt (Function.uncurry physical.vorticity)
          (univ ×ˢ Ici 0) (x, 0)) ∧
        ContDiffOn ℝ 1 (Function.uncurry physical.vorticity) (univ ×ˢ Ico 0 data.lifetime) ∧
        ∀ x, HasDerivWithinAt (physical.vorticity x)
          (deriv (fun y ↦ physical.velocity y 0) x * p.datum x -
            physical.velocity x 0 * deriv p.datum x) (Ici 0) 0 := by
  have hforcing := canonical_forcing_energy_le.trans_lt stabilityBudget_valid.forcing_lt
  obtain ⟨p⟩ := exists_normalized_local_trajectory_below_threshold
  obtain ⟨g, hagree⟩ := p.exists_global_of_fixed_profile_bounds le_rfl
    Stability.Nonlocal.Canonical.profileCertificate.toNonlocalCertificate
    Stability.Refined.Canonical.refined_certificate hforcing
  obtain ⟨hblowup, hw, hu, hsmooth, hcompact, htrace⟩ :=
    p.physical_stationary_blowup g le_rfl Stability.Nonlocal.Canonical.profileCertificate
      Stability.Refined.Canonical.refined_certificate hforcing
  have hrate : ∀ τ ∈ Ici (0 : ℝ), g.forwardRate τ ≤ -(67 / 100) := fun _ hτ ↦
    p.forwardRate_le g hτ
  obtain ⟨hC1, hinitial⟩ := p.physical_initial_regularity g (by norm_num) hrate
  exact ⟨p, g, hagree, hblowup, hw, hu, hsmooth, hcompact, htrace, hC1, hinitial⟩

end DeGregorio.Dynamics
