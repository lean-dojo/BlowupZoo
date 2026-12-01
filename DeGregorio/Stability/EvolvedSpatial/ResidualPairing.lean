/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Fourier.HilbertTransform.RealPair.Sobolev.ClassicalDerivative
public import DeGregorio.Stability.EvolvedSpatial.EnergyDerivative
public import DeGregorio.LinearStability.Evolution.LinearDerivative

/-!
# Splitting the evolved residual

Subtracting the reference profile separates the linear, nonlinear, and
stationary residuals. The same decomposition applies to the derivative
pairing in the weighted energy production.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Equations (4.4) and (4.5): the linearization around `ω̄`, with the nonlinear term `N(ω)` and
  the residual `F(ω̄)`.
-/

/-!
## Velocity, rate, and residual splitting

The fixed velocity and perturbation velocity are normalized Hilbert
primitives. Their sum is the evolving velocity, and their endpoint rates add.
The residual expansion is used only inside the open support interval.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology NNReal

namespace DeGregorio.Stability.EvolvedSpatial

open _root_.DeGregorio _root_.DeGregorio.LinearStability Profiles

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10

variable {g : ℝ → ℝ → ℝ} {t : ℝ}

local notation "q" => (fun x : ℝ ↦ g x t - f₀ x)
local notation "u" => hilbertPVVelocity q
local notation "c" => -u 10 / 10

/-- The evolving velocity splits into the fixed and perturbation
Hilbert primitives, including at the endpoints. -/
theorem actual_velocity_eq_add
    (hg : ContDiff ℝ 2 (fun x ↦ g x t))
    (hc : HasCompactSupport (fun x ↦ g x t)) :
    (fun x ↦ (actualFields g).velocity x t) = fun x ↦ u₀ x + u x := by
  obtain ⟨kf, hf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  obtain ⟨kg, hgl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hg (by norm_num)
  have hfc := hasCompactSupport_interpolatedProfile exactSlopes
  have h := hilbertPVVelocity_add_of_lipschitzWith_compactSupport hf hfc
    (hgl.sub hf) (hc.sub hfc)
  have heq : (fun x ↦ f₀ x + q x) = fun x ↦ g x t := by
    funext x
    dsimp
    ring
  simpa only [heq, actualFields, interpolatedVelocity] using h

/-- Endpoint normalization makes the two rates add exactly. -/
theorem actualRate_eq_add
    (hg : ContDiff ℝ 2 (fun x ↦ g x t))
    (hc : HasCompactSupport (fun x ↦ g x t)) :
    actualRate g t = c₀ + c := by
  have h := congrFun (actual_velocity_eq_add hg hc) 10
  unfold actualRate
  rw [h]
  ring

/-- The residual splits into fixed forcing, linear perturbation, and
quadratic self-interaction on the open support. -/
theorem actualResidual_eq_sum
    (hg : ContDiff ℝ 2 (fun x ↦ g x t))
    (hc : HasCompactSupport (fun x ↦ g x t))
    {x : ℝ} (hx : x ∈ Ioo 0 10) :
    actualResidual g t x =
      stationaryResidual 1 c₀ c₀ f₀ u₀ x +
        linearizedTransport 1 c₀ c₀ c c f₀ u₀ q u x +
        stationaryResidual 1 c c q u x := by
  obtain ⟨kf, hf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  obtain ⟨kg, hgl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hg (by norm_num)
  have hfc := hasCompactSupport_interpolatedProfile exactSlopes
  have hqi := (contDiffOn_two_sub_interpolatedProfile hg).contDiffAt
    (Ioo_mem_nhds (by linarith [hx.1]) hx.2)
  have hfi := contDiffOn_two_interpolatedProfile_exactSlopes.contDiffAt
    (Ioo_mem_nhds (by linarith [hx.1]) hx.2)
  have heq : (fun x ↦ g x t) = fun x ↦ f₀ x + q x := by
    funext x
    dsimp
    ring
  unfold actualResidual
  rw [actualRate_eq_add hg hc, actual_velocity_eq_add hg hc, heq]
  exact stationaryResidual_add 1 c₀ c₀ c c f₀ u₀ q u x
    (hfi.differentiableAt (by norm_num))
    ((contDiff_one_interpolatedVelocity exactSlopes).differentiable one_ne_zero x)
    (hqi.differentiableAt (by norm_num))
    (hasDerivAt_hilbertPVVelocity_of_lipschitzWith_compactSupport
      (hgl.sub hf) (hc.sub hfc) x).differentiableAt

end DeGregorio.Stability.EvolvedSpatial
end
end

/-!
## Interior residual calculus

Residuals and their classical derivatives are split only inside the support.
No differentiability across a compact profile endpoint is used.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology

namespace DeGregorio.Stability.EvolvedSpatial

open _root_.DeGregorio _root_.DeGregorio.LinearStability Profiles

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10

variable {g : ℝ → ℝ → ℝ} {t : ℝ}
local notation "q" => (fun x : ℝ ↦ g x t - f₀ x)
local notation "u" => hilbertPVVelocity q
local notation "c" => -u 10 / 10

/-- The classical derivative of the residual has the same three-way
split. The two velocity curvature regularity hypotheses are interior conditions. -/
theorem deriv_actualResidual_eq_sum
    (hg : ContDiff ℝ 2 (fun x ↦ g x t))
    (hc : HasCompactSupport (fun x ↦ g x t))
    {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hvX : DifferentiableAt ℝ (deriv u₀) x)
    (huX : DifferentiableAt ℝ (deriv u) x) :
    deriv (actualResidual g t) x =
      deriv (stationaryResidual 1 c₀ c₀ f₀ u₀) x +
        deriv (linearizedTransport 1 c₀ c₀ c c f₀ u₀ q u) x +
        deriv (stationaryResidual 1 c c q u) x := by
  obtain ⟨kf, hf⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  obtain ⟨kg, hgl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hg (by norm_num)
  have hi : x ∈ Ioo (-10 : ℝ) 10 := ⟨by linarith [hx.1], hx.2⟩
  have hq2 := (contDiffOn_two_sub_interpolatedProfile hg).contDiffAt (isOpen_Ioo.mem_nhds hi)
  have hf2 := contDiffOn_two_interpolatedProfile_exactSlopes.contDiffAt (isOpen_Ioo.mem_nhds hi)
  have hqd := (hq2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfd := (hf2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hqdiff := hq2.differentiableAt two_ne_zero
  have hfdiff := hf2.differentiableAt two_ne_zero
  have hudiff := (hasDerivAt_hilbertPVVelocity_of_lipschitzWith_compactSupport
    (hgl.sub hf) (hc.sub (hasCompactSupport_interpolatedProfile exactSlopes)) x).differentiableAt
  have hvdiff := (contDiff_one_interpolatedVelocity exactSlopes).differentiable one_ne_zero x
  have hF := differentiableAt_stationaryResidual_equal_rates («c» := c₀) hfdiff hfd hvdiff hvX
  have hN := differentiableAt_stationaryResidual_equal_rates («c» := c) hqdiff hqd hudiff huX
  have hL := differentiableAt_linearizedTransport_equal_rates
    (a := c₀) («c» := c) hfdiff hfd hvdiff hvX hqdiff hqd hudiff huX
  have heq : actualResidual g t =ᶠ[𝓝 x] fun y ↦
      stationaryResidual 1 c₀ c₀ f₀ u₀ y +
        linearizedTransport 1 c₀ c₀ c c f₀ u₀ q u y +
        stationaryResidual 1 c c q u y :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun y hy ↦ actualResidual_eq_sum hg hc hy
  rw [heq.deriv_eq]
  exact ((hF.hasDerivAt.fun_add hL.hasDerivAt).fun_add hN.hasDerivAt).deriv

end DeGregorio.Stability.EvolvedSpatial
end
end
