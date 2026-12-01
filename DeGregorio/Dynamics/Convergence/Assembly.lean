/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Convergence.Trajectory
public import DeGregorio.Dynamics.Convergence.Unweighted

/-!
# The full stationary limit from decay of the time energy

Positive exponential time-energy decay supplies both convergence of the
weighted perturbation and global L² decay of the time derivative. Compact
classical slices construct their H¹ representatives, and the paper energy
bounds their graph norms. These facts are the inputs of the stationary-limit
theorem.

Both norm limits below concern the original trajectory as real time tends
to infinity. The same nonzero compact H¹ profile is the unweighted limit and
the weighted perturbation limit. Its normalization rate is at most `-67/100`.
Global evolution, spatial slices and the exponential time-energy bound remain inputs.

## Main results

* `IsClassicalRescaledSolutionOn.exists_nonzero_stationary_limit_of_energy_bound`: an exponential
  bound on the time energy gives a nonzero, odd, compactly supported stationary `H¹` limit of the
  whole trajectory, in `L²` and in the weighted `L²`, with limiting rate at most `-67/100`.

## How it works

We follow the convergence argument of Section 3.3 of Chen, Hou and Huang, which they apply with
`a = 1` at the end of Section 4.4.1: exponential decay of `⟨ω_t², φ⟩` makes `ω(t)` Cauchy in
`L²(φ)`, and the decay of `ω_t` makes the limit a steady state. `Weighted` differentiates the
weighted perturbation as an `L²` curve and takes its limit from the decay of the time energy.
`Trajectory` builds the Sobolev representatives of the classical slices on the forward half-line.
`Unweighted` turns weighted convergence into global `L²` convergence with the floor `φ ≥ 1/650` and
odd compact support, and `Stationary` identifies the limit, its stationary equation and its negative
first knot. `Derivative` and `Origin` add the weighted `H¹` bound of the limit and its slope at the
origin.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 3.3, the convergence to the self-similar solution, which Section 4.4.1 applies
  with `a = 1`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis SobolevSpace.GraphSpace
open scoped Topology Sobolev

namespace DeGregorio

open LinearStability DeGregorio DeGregorio.Profiles
open DeGregorio.Stability.TimeDerivative
open DeGregorio.Stability.TimeDerivative.Coercivity

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

/-- A positive exponential bound on the time energy gives the stationary limit
of the whole trajectory. -/
theorem IsClassicalRescaledSolutionOn.exists_nonzero_stationary_limit_of_energy_bound
    {fields : Fields} {cl cw : ℝ → ℝ} {times : Set ℝ}
    (hsol : IsClassicalRescaledSolutionOn 1 fields cl cw times)
    {a δ : ℝ} (hδ : 0 < δ) (htimes : Ici a ⊆ times)
    (evolution : ∀ t ∈ Ici a, LocalEvolution fields.vorticity t)
    (slice : ∀ t ∈ Ici a, SpatialSlice fields.vorticity t)
    (hnormalized : ∀ t ∈ Ici a, fields.velocity 0 t = 0)
    (hcl : ∀ t ∈ Ici a, cl t = -fields.velocity 10 t / 10)
    (hcw : ∀ t ∈ Ici a, cw t = cl t)
    (henergy : ∀ t ∈ Ici a, energy fields.vorticity t ≤
      energy fields.vorticity a * Real.exp (-(2 * δ) * (t - a))) :
    ∃ (F : W^{1,2}(ℝ^1)) (c : ℝ) (u : ℝ → ℝ),
      ‖F‖ ≤ ‖interpolatedProfileH1 exactSlopes‖ +
        (√(1300 : ℝ) + √(500000 / 97 : ℝ)) * Certificates.energyThreshold ∧
      Tendsto (fun t ↦ eLpNorm
        (fun x ↦ fields.vorticity x t - realLineRepresentative F x) 2 volume)
        atTop (𝓝 0) ∧
      MemLp (fun x ↦ (realLineRepresentative F x - f₀ x) * √(weight x)) 2 ν ∧
      Tendsto (fun t ↦ eLpNorm
        (fun x ↦ (fields.vorticity x t - realLineRepresentative F x) * √(weight x))
        2 ν) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ eLpNorm (fun x ↦ deriv (fields.vorticity x) t) 2 volume)
        atTop (𝓝 0) ∧
      c ≤ -67 / 100 ∧ c < 0 ∧
      Tendsto cl atTop (𝓝 c) ∧ Tendsto cw atTop (𝓝 c) ∧
      Continuous u ∧ u 0 = 0 ∧
      Evolution.HasWeakTimeDerivativeOn univ u (deriv u) ∧
      IsHilbertPair (realLineRepresentative F) (deriv u) ∧
      (∀ x, Tendsto (fields.velocity x) atTop (𝓝 (u x))) ∧
      c = -u 10 / 10 ∧
      (∀ᵐ x ∂volume, stationaryResidual 1 c c (realLineRepresentative F) u x = 0) ∧
      Continuous (realLineRepresentative F) ∧
      (∀ x, Tendsto (fields.vorticity x) atTop (𝓝 (realLineRepresentative F x))) ∧
      Function.Odd (realLineRepresentative F) ∧
      tsupport (realLineRepresentative F) ⊆ Icc (-10) 10 ∧
      HasCompactSupport (realLineRepresentative F) ∧
      (∀ x ∉ Ioo (-10 : ℝ) 10, realLineRepresentative F x = 0) ∧
      realLineRepresentative F (1 / 800) ≤ -(1 / 1000 : ℝ) ∧
      F ≠ 0 ∧ realLineRepresentative F ≠ 0 ∧
      0 < ∫ x, realLineRepresentative F x ^ 2 := by
  let τ : ℝ → ℝ := max a
  have hτ (t : ℝ) : a ≤ τ t := le_max_left _ _
  have hτlimit : Tendsto τ atTop atTop :=
    tendsto_atTop_mono (fun t ↦ le_max_right a t) tendsto_id
  have hτeq : τ =ᶠ[atTop] id :=
    (eventually_ge_atTop a).mono fun _ ht ↦ max_eq_right ht
  let f (t : ℝ) : W^{1,2}(ℝ^1) := (slice (τ t) (hτ t)).toH1
  have hrep (t : ℝ) :
      realLineRepresentative (f t) = fun x ↦ fields.vorticity x (τ t) :=
    (slice (τ t) (hτ t)).realLineRepresentative_toH1
  have hfinite (t : ℝ) : MemLp (weightedPerturbation fields.vorticity (τ t)) 2 ν :=
    (slice (τ t) (hτ t)).memLp_weightedPerturbation
  obtain ⟨weightedLimit, hweighted⟩ :=
    exists_weightedPerturbation_limit_on_Ici_of_energy_bound
      (fun t ht ↦ (slice t ht).memLp_weightedPerturbation) hδ evolution henergy
  have hdecay := time_vorticity_tendsto_zero_of_energy_bound
    hδ evolution slice henergy hτ hτlimit
  obtain ⟨F, c, u, hF, hbase, hidentity, hcle, hcneg, hcllimit, hcwlimit,
      hu, hu0, hweak, hpair, hulimit, hcnorm, hresidual, hFc, hflimit, hrest⟩ :=
    hsol.exists_nonzero_stationary_limit_of_spatialSlice
      (fun t ↦ htimes (hτ t)) hrep (fun t ↦ slice (τ t) (hτ t))
      (fun t ↦ hnormalized (τ t) (hτ t))
      (fun t ↦ hcl (τ t) (hτ t)) (fun t ↦ hcw (τ t) (hτ t))
      (fun t ↦ memLp_time_vorticity (evolution (τ t) (hτ t)) (slice (τ t) (hτ t)))
      hfinite hweighted hdecay
  have hrawlimit : Tendsto (fun t ↦ eLpNorm
      (fun x ↦ fields.vorticity x t - realLineRepresentative F x) 2 volume)
      atTop (𝓝 0) := by
    apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hbase).congr'
    filter_upwards [hτeq] with t ht
    apply eLpNorm_congr_ae
    filter_upwards [realLineCoordinate_ae_representative (f t),
      realLineCoordinate_ae_representative F] with x hx hFx
    simp only [Pi.sub_apply, hx, hFx, hrep, ht, id_eq]
  have hweightedlimit : Tendsto (fun t ↦ eLpNorm
      (fun x ↦ (fields.vorticity x t - realLineRepresentative F x) * √(weight x))
      2 ν) atTop (𝓝 0) := by
    apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hweighted).congr'
    filter_upwards [hτeq] with t ht
    apply eLpNorm_congr_ae
    filter_upwards [(hfinite t).coeFn_toLp, hidentity] with x hx hFx
    change (_ : ℝ) - (_ : ℝ) = _
    rw [hx, hFx]
    change (fields.vorticity x (τ t) - f₀ x) * √(weight x) -
      (realLineRepresentative F x - f₀ x) * √(weight x) = _
    rw [ht]
    dsimp only [id_eq]
    cas
  refine ⟨F, c, u, hF, hrawlimit,
    (memLp_congr_ae hidentity).mp (Lp.memLp weightedLimit), hweightedlimit,
    time_vorticity_eLpNorm_tendsto_zero_of_energy_bound hδ evolution slice henergy,
    hcle, hcneg, ?_, ?_, hu, hu0, hweak, hpair, ?_, hcnorm, hresidual, hFc, ?_, hrest⟩
  · exact hcllimit.congr' (hτeq.fun_comp cl)
  · exact hcwlimit.congr' (hτeq.fun_comp cw)
  · exact fun x ↦ (hulimit x).congr' (hτeq.fun_comp (fields.velocity x))
  · exact fun x ↦ (hflimit x).congr' (hτeq.fun_comp (fields.vorticity x))

end DeGregorio
