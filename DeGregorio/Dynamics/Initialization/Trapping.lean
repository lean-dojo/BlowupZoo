/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Initialization.Energy
public import DeGregorio.Dynamics.Initialization.EnergyEvolution
public import DeGregorio.Stability.EvolvedSpatial.EnergyEvolution
public import DeGregorio.Stability.Bootstrap.Scalar

/-!
# Weighted trapping for the constructed local trajectory

The constructed solution supplies the spatial domains, mixed derivatives,
and weighted majorants. The spatial production estimate and scalar barrier
then preserve the paper threshold throughout its closed local lifespan.
The inputs are estimates for the fixed reference. Continuity and strict
initial smallness start the barrier at a positive time, so the solution is
used only at nonnegative times.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 11, the bootstrap with the threshold `E_* = 5 · 10⁻⁴`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis PDE.Common
open _root_.DeGregorio _root_.DeGregorio.LinearStability
open scoped Topology

namespace DeGregorio.Dynamics

open Profiles Stability EvolvedSpatial Certificates

local notation "f" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "F" => stationaryResidual 1 c₀ c₀ f u₀

/-- The perturbation velocity inherits interior second differentiability
from the constructed C² velocity and the fixed reference velocity. -/
private theorem LocalInitialization.differentiableAt_deriv_perturbation_velocity
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration)
    (hvX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u₀) x)
    {x : ℝ} (hx : x ∈ Ioo 0 10) :
    DifferentiableAt ℝ
      (deriv (hilbertPVVelocity (fun y ↦ p.fields.vorticity y τ - f y))) x := by
  have hcc := Ioo_subset_Icc_self hτ
  have hsplit := actual_velocity_eq_add
    (p.spatial_vorticity_two τ hcc) (p.hasCompactSupport_vorticity hcc)
  have hu : hilbertPVVelocity (fun y ↦ p.fields.vorticity y τ - f y) =
      fun y ↦ p.fields.velocity y τ - u₀ y := by
    funext y
    have h := congrFun hsplit y
    change hilbertPVVelocity (fun z ↦ p.fields.vorticity z τ) y = _ at h
    rw [← p.velocity_eq_hilbertPVVelocity hτ] at h
    linarith
  have hd : deriv (hilbertPVVelocity (fun y ↦ p.fields.vorticity y τ - f y)) =
      fun y ↦ deriv (fun z ↦ p.fields.velocity z τ) y - deriv u₀ y := by
    rw [hu]
    funext y
    exact deriv_sub ((p.spatial_velocity τ hcc).differentiable two_ne_zero y)
      ((contDiff_one_interpolatedVelocity exactSlopes).differentiable one_ne_zero y)
  rw [hd]
  exact ((p.spatial_velocity τ hcc).differentiable_deriv_two x).sub (hvX x hx)

/-- The local paper energy `E²` of the constructed solution satisfies
`(E²)' ≤ -(3/10) E² + 200 E³ + 2 error E` at every interior time, where `error`
bounds the forcing norm. Regularity, weighted domains and time differentiability
come from the initializer construction. -/
private theorem LocalInitialization.weightedEnergySquared_differential_inequality
    {ε error : ℝ} (p : LocalInitialization ε) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 p.duration)
    (nonlocalCert : NonlocalCertificate c₀) (refinedCert : RefinedCertificate)
    (hvX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u₀) x)
    (herror : √(weightedEnergySquared originCutoff rightCutoff f F) ≤ error) :
    deriv (fun t ↦ weightedEnergySquared originCutoff rightCutoff f
      (fun x ↦ p.fields.vorticity x t - f x)) τ ≤
        -energyDecay * weightedEnergySquared originCutoff rightCutoff f
          (fun x ↦ p.fields.vorticity x τ - f x) +
        2 * nonlinearCoefficient * √(weightedEnergySquared originCutoff rightCutoff f
          (fun x ↦ p.fields.vorticity x τ - f x)) ^ 3 +
        2 * error * √(weightedEnergySquared originCutoff rightCutoff f
          (fun x ↦ p.fields.vorticity x τ - f x)) := by
  have hcc := Ioo_subset_Icc_self hτ
  have hg := p.spatial_vorticity_two τ hcc
  have ho := (p.trajectory.odd τ hcc).1
  have hs := fun x hx ↦ p.eq_zero_of_ten_le hcc (x := x) hx
  have he := p.weightedEnergyIntegrable hcc
  have huX := fun x hx ↦ p.differentiableAt_deriv_perturbation_velocity hτ hvX (x := x) hx
  have hd := p.hasDerivAt_weightedEnergySquared hτ
  rw [actualResidualPairing_eq_weightedEnergyProduction hg ho hs he
    nonlocalCert refinedCert canonicalNonlinearWeightCertificate hvX huX
    weightedEnergyIntegrable_stationaryResidual] at hd
  rw [hd.deriv]
  have hb := SpatialNonlinear.weightedEnergyProduction_le hg ho hs he
    nonlocalCert refinedCert huX herror
  dsimp only [energyDecay, nonlinearCoefficient] at hb ⊢
  linarith

/-- Fixed-reference stability estimates keep the paper energy of the
constructed solution at most `E_*²` on its whole closed local interval. -/
theorem LocalInitialization.weightedEnergySquared_le_threshold
    {ε : ℝ} (p : LocalInitialization ε) (hε : ε ≤ energyThreshold ^ 2)
    (nonlocalCert : NonlocalCertificate c₀) (refinedCert : RefinedCertificate)
    (hvX : ∀ x ∈ Ioo 0 10, DifferentiableAt ℝ (deriv u₀) x)
    (herror : weightedEnergySquared originCutoff rightCutoff f F < maxForcingEnergy) :
    ∀ τ ∈ Icc 0 p.duration, weightedEnergySquared originCutoff rightCutoff f
      (fun x ↦ p.fields.vorticity x τ - f x) ≤ energyThreshold ^ 2 := by
  let e : ℝ → ℝ := fun t ↦ weightedEnergySquared originCutoff rightCutoff f
    (fun x ↦ p.fields.vorticity x t - f x)
  let error := √(weightedEnergySquared originCutoff rightCutoff f F)
  have hbudget : error ^ 2 < maxForcingEnergy := by
    dsimp only [error]
    rw [Real.sq_sqrt (weightedEnergySquared_nonneg originCutoff rightCutoff f F
      (fun _ hx ↦ profileCombination_exactSlopes_neg hx)
      (fun _ hx ↦ interpolatedProfile_exactSlopes_neg hx))]
    exact herror
  obtain ⟨S, hS, hST, hsmall⟩ := p.exists_initial_energy_interval
  have he : ContinuousOn e (Icc 0 p.duration) :=
    continuousOn_iff_continuous_domRestrict.mpr p.continuous_weightedEnergySquared
  intro τ hτ
  by_cases hτS : τ ≤ S
  · exact (hsmall τ ⟨hτ.1, hτS⟩).le.trans hε
  have hSτ : S < τ := lt_of_not_ge hτS
  have hinside (t : ℝ) (ht : t ∈ Ico S τ) : t ∈ Ioo 0 p.duration :=
    ⟨hS.trans_le ht.1, ht.2.trans_le hτ.2⟩
  have hb := energySquared_le_threshold_of_small_forcing
    (e := e) (rate := deriv e) (error := error)
    (he.mono (Icc_subset_Icc hS.le hτ.2))
    (fun t ht ↦ (p.hasDerivAt_weightedEnergySquared (hinside t ht)).differentiableAt.hasDerivAt
      |>.hasDerivWithinAt)
    (fun t ht _ ↦ p.weightedEnergySquared_differential_inequality (hinside t ht)
      nonlocalCert refinedCert hvX (le_refl error))
    hbudget ((hsmall S (right_mem_Icc.mpr hS.le)).le.trans hε)
  exact hb τ (right_mem_Icc.mpr hSτ.le)

end DeGregorio.Dynamics
