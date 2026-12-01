/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.LocalTrajectory.Domains
public import DeGregorio.Dynamics.LocalTrajectory.OriginBounds
public import DeGregorio.Dynamics.LocalTrajectory.SecondTraces
public import DeGregorio.Dynamics.LocalTrajectory.Sobolev
public import DeGregorio.Dynamics.LocalTrajectory.Velocity
public import DeGregorio.Dynamics.Normalization
public import DeGregorio.Profiles.Initialization

/-!
# Smooth small-energy data and a normalized local solution

The certified smoother gives arbitrarily small canonical paper energy while
preserving oddness, compact support and the exact origin polynomial. The
physical H² Picard construction then produces the solution. Its endpoint
characteristic constructs the normalization clock, and characteristic
transport gives fixed normalized support on a positive time interval.

The conserved slope and propagated origin jet give finite spatial paper
energy throughout the closed local interval. The normalized vorticity has a
uniformly bounded weak H² graph with continuous L² base curve. Propagating an
H² graph for its first derivative gives C² spatial slices and jointly
continuous second derivatives. The velocity also has C² spatial slices and
continuous curvature traces. Small energy holds at the initial time. The
trajectory, scale laws, parity, support and normalization are all constructed.

## Main definitions

* `LocalInitialization ε`: a smooth, odd, compactly supported datum within
  squared paper energy `ε` of the reference, with its normalized local solution
  and the regularity facts used later.

## Main results

* `exists_normalized_local_trajectory`: such data exist for every `ε > 0`.

This is local classical existence in C². `Initialization.Energy` propagates the strict
initial energy bound for a positive time. The weighted time domains and production bounds of
the time-energy argument are in `Initialization.Time.Domain`, `Initialization.Time.Production`
and `Initialization.ProductionBounds`, and `Initialization.Trapping` applies the local trapping
estimate to the constructed trajectory.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.1.3, the odd initial perturbation `ω₀` with `ω₀ + ω̄ ∈ C_c^∞` and `ω_{0,x}(0) = 0`, and
  the local well-posedness that the paper calls standard; Section 4.4.1, the last paragraph, the
  small initial perturbation supported in `[-L, L]`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis PDE.Common
open _root_.DeGregorio _root_.DeGregorio.Iteration SobolevSpace.GraphSpace
open scoped Topology NNReal ENNReal ContDiff Sobolev

namespace DeGregorio.Dynamics

open Profiles Stability

local notation "f" => interpolatedProfile exactSlopes

/-- A smooth odd compactly supported datum supported in `(-10, 10)`, equal to the
first reference cubic near zero, together with its endpoint-normalized local
solution on `[0, duration]`, the regularity used by the continuation and energy
arguments, and squared paper energy of the initial perturbation below `ε`. -/
structure LocalInitialization (ε : ℝ) where
  /-- The smooth compact datum. -/
  datum : ℝ → ℝ
  /-- Rescaled lifespan. -/
  duration : ℝ
  /-- Normalized vorticity and velocity. -/
  fields : Fields
  /-- Their common endpoint-normalized rate. -/
  rate : ℝ → ℝ
  /-- Smoothness of the initial datum. -/
  smooth : ContDiff ℝ ∞ datum
  /-- Compact initial support. -/
  compact : HasCompactSupport datum
  /-- Odd initial data. -/
  odd : Function.Odd datum
  /-- Initial support has a margin inside the normalized endpoints. -/
  support : tsupport datum ⊆ Ioo (-10) 10
  /-- The exact origin polynomial is retained. -/
  origin_germ : datum =ᶠ[𝓝 0]
    (((referenceInput exactSlopes).polynomialData referenceMesh).piece 0).eval
  /-- The canonical slope is retained. -/
  slope : deriv datum 0 = deriv f 0
  /-- The perturbation has zero origin slope. -/
  perturbation_slope : deriv (fun x ↦ datum x - f x) 0 = 0
  /-- The initial perturbation divided by `x²` belongs to every `Lᵖ`. -/
  quotient_memLp : ∀ r : ℝ≥0∞,
    MemLp (fun x ↦ (fields.vorticity x 0 - f x) / x ^ 2) r volume
  /-- The rescaled PDE, normalization, initial trace, oddness and fixed support. -/
  trajectory : IsNormalizedLocalTrajectory datum fields rate duration
  /-- Characteristic stretching preserves the canonical origin slope. -/
  origin_slope_on_Icc : ∀ τ ∈ Icc 0 duration,
    deriv (fun x ↦ fields.vorticity x τ) 0 = deriv f 0
  /-- Characteristic cancellation propagates a second derivative at the origin. -/
  origin_second_jet : ∀ τ ∈ Icc 0 duration,
    DifferentiableAt ℝ (deriv (fun x ↦ fields.vorticity x τ)) 0
  /-- The origin derivative remainder has one linear bound throughout the local interval. -/
  origin_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Icc 0 duration, ∀ x,
    ‖deriv (fun y ↦ fields.vorticity y τ) x - deriv f 0‖ ≤ C * |x|
  /-- The first spatial derivative is jointly continuous on the closed slab. -/
  continuous_spatial_deriv : Continuous (fun p : ℝ × Icc (0 : ℝ) duration ↦
    deriv (fun y ↦ fields.vorticity y p.2) p.1)
  /-- Smooth compact data propagate two classical spatial derivatives. -/
  spatial_vorticity_two : ∀ τ ∈ Icc 0 duration, ContDiff ℝ 2 (fun y ↦ fields.vorticity y τ)
  /-- The second vorticity derivative is continuous through both time endpoints. -/
  continuous_spatial_second_deriv : Continuous (fun p : ℝ × Icc (0 : ℝ) duration ↦
    deriv (deriv (fun y ↦ fields.vorticity y p.2)) p.1)
  /-- The second spatial derivative is uniformly bounded on the closed slab. -/
  spatial_second_deriv_bound : ∃ C ≥ 0, ∀ τ ∈ Icc 0 duration, ∀ x,
    ‖deriv (deriv (fun y ↦ fields.vorticity y τ)) x‖ ≤ C
  /-- The normalized Hilbert derivative is continuous on the same closed slab. -/
  continuous_velocity_deriv : Continuous (fun p : ℝ × Icc (0 : ℝ) duration ↦
    deriv (fun y ↦ fields.velocity y p.2) p.1)
  /-- The Hilbert velocity has two classical spatial derivatives. -/
  spatial_velocity : ∀ τ ∈ Icc 0 duration, ContDiff ℝ 2 (fun y ↦ fields.velocity y τ)
  /-- The second velocity derivative is continuous through both time endpoints. -/
  continuous_velocity_second_deriv : Continuous (fun p : ℝ × Icc (0 : ℝ) duration ↦
    deriv (deriv (fun y ↦ fields.velocity y p.2)) p.1)
  /-- The weak H² graph of the same normalized vorticity at every closed time. -/
  sobolevGraph : Icc (0 : ℝ) duration → W^{2,2}(ℝ^1)
  /-- The Sobolev graph represents the normalized vorticity. -/
  sobolev_representative : ∀ τ,
    (oneDimensionalPushforwardL2 (wkpBaseCoordinateCLM (sobolevGraph τ)) : ℝ → ℝ)
      =ᵐ[volume] fun x ↦ fields.vorticity x τ
  /-- The scale-dependent pullback estimate is uniformly bounded locally. -/
  sobolev_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ τ, ‖sobolevGraph τ‖ ≤ K
  /-- Finite canonical weighted energy of the initial perturbation. -/
  initial_domain : WeightedEnergyIntegrable originCutoff rightCutoff f
    (fun x ↦ fields.vorticity x 0 - f x)
  /-- Arbitrarily small energy of that same slice. -/
  initial_energy : weightedEnergySquared originCutoff rightCutoff f
    (fun x ↦ fields.vorticity x 0 - f x) < ε

/-- For every `ε > 0` there is a smooth compact odd datum within squared paper
energy `ε` of the reference, with an endpoint-normalized local solution. -/
private theorem exists_normalized_local_trajectory {ε : ℝ} (hε : 0 < ε) :
    Nonempty (LocalInitialization ε) := by
  obtain ⟨w₀, hw₀, hcompact, hodd, hsupp, hgerm, hslope, hzero, hLp, hint, henergy⟩ :=
    exists_smooth_initialization hε
  have hsupp' : Function.support w₀ ⊆ Icc (-10) 10 :=
    (subset_tsupport w₀).trans (hsupp.trans Ioo_subset_Icc_self)
  obtain ⟨T, hT, B, W₀, F, c, w, h, _, _, _, _⟩ :=
    exists_odd_supported_local_solution_of_contDiff (by norm_num : (0 : ℝ) ≤ 10)
      hw₀ hodd hsupp'
  obtain ⟨n, hn⟩ := h.exists_normalized_local_trajectory hT hodd hsupp'
  obtain ⟨K, V, hK, hVnorm, hVrep⟩ := h.exists_normalized_h2_graph n
  obtain ⟨hsecond, C, hC, hsecondBound⟩ :=
    h.continuous_normalized_second_deriv_and_bound hT hw₀ hcompact n
  refine ⟨{
    datum := w₀
    duration := n.duration
    fields := dynamicallyRescaledFields n.data ⟨w, hkCurveHilbertVelocity hT.le F⟩
    rate := n.data.spatialRate
    smooth := hw₀
    compact := hcompact
    odd := hodd
    support := hsupp
    origin_germ := hgerm
    slope := hslope
    perturbation_slope := hzero
    quotient_memLp := ?_
    trajectory := hn
    origin_slope_on_Icc := fun τ hτ ↦
      (h.normalized_origin_slope_eq_on_Icc hT n
        (Function.Odd.map_zero hodd) hτ).trans hslope
    origin_second_jet := fun τ hτ ↦
      h.normalized_differentiableAt_deriv_origin_on_Icc hT (hw₀.of_le (by norm_num))
        (Function.Odd.map_zero hodd) n hτ
    origin_deriv_bound := by
      simpa only [hslope] using h.exists_normalized_origin_deriv_bound hT
        (hw₀.of_le (by norm_num)) hcompact (Function.Odd.map_zero hodd) n
    continuous_spatial_deriv := h.continuous_normalized_spatial_deriv n
    spatial_vorticity_two := fun _ hτ ↦
      h.contDiff_two_normalized_vorticity hT hw₀ hcompact n hτ
    continuous_spatial_second_deriv := hsecond
    spatial_second_deriv_bound := ⟨C, hC, fun τ hτ x ↦ hsecondBound ⟨τ, hτ⟩ x⟩
    continuous_velocity_deriv := h.continuous_normalized_velocity_deriv n
    spatial_velocity := fun _ hτ ↦ h.contDiff_two_normalized_velocity n hτ
    continuous_velocity_second_deriv := h.continuous_normalized_velocity_second_deriv n
    sobolevGraph := V
    sobolev_representative := hVrep
    sobolev_bound := ⟨K, hK, hVnorm⟩
    initial_domain := ?_
    initial_energy := ?_ }⟩
  · simpa only [hn.initial] using hLp
  · simpa only [hn.initial] using hint
  · simpa only [hn.initial] using henergy

/-- The case `ε = 1/4000000`, the square of the paper's threshold `E_* = 1/2000`. -/
theorem exists_normalized_local_trajectory_below_threshold :
    Nonempty (LocalInitialization (Certificates.energyThreshold ^ 2)) :=
  exists_normalized_local_trajectory (by norm_num [Certificates.energyThreshold])

/-- Fixed support and continuity include vanishing at the normalized endpoint. -/
theorem LocalInitialization.eq_zero_of_ten_le
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ} (hτ : τ ∈ Icc 0 p.duration)
    {x : ℝ} (hx : 10 ≤ x) : p.fields.vorticity x τ = 0 := by
  have hs : Function.support (fun y ↦ p.fields.vorticity y τ) ⊆ Ioo (-10) 10 := by
    rw [← interior_Icc]
    exact ((p.trajectory.spatial_vorticity τ hτ).continuous.isOpen_support.subset_interior_iff).mpr
      ((subset_tsupport _).trans (p.trajectory.support τ hτ))
  by_contra hn
  exact (not_lt_of_ge hx) (hs hn).2

/-- Both singular spatial energy densities are integrable at every time of
the constructed local solution. -/
theorem LocalInitialization.weightedEnergyIntegrable
    {ε : ℝ} (p : LocalInitialization ε) {τ : ℝ} (hτ : τ ∈ Icc 0 p.duration) :
    WeightedEnergyIntegrable originCutoff rightCutoff f
      (fun x ↦ p.fields.vorticity x τ - f x) :=
  weightedEnergyIntegrable_of_origin_jet (p.trajectory.spatial_vorticity τ hτ)
    (p.origin_second_jet τ hτ) (p.trajectory.odd τ hτ).1
    (fun _ hx ↦ p.eq_zero_of_ten_le hτ hx) (p.origin_slope_on_Icc τ hτ)

end DeGregorio.Dynamics
