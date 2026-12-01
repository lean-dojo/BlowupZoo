/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Convergence.Weighted
public import DeGregorio.Profiles.Perturbations.Energy

/-!
# Function spaces and convergence on the original time half-line

Compact classical slices supply their own H¹ representatives and finite
weighted perturbations. Positive exponential decay of the time energy gives
global L² decay of the time derivative and convergence of the weighted
perturbation. The weight floor and odd support account for the whole real line.

Curves are extended constantly before the initial time `a` to name total
Lp-valued functions. Evolution and energy estimates are used only on `[a, ∞)`,
and time derivatives only for `t > a`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 3.3, the exponential decay of `⟨ω_t², φ⟩` that follows (3.38) and the convergence of
  `ω(t)` in `L²(φ)` to the limit `ω_∞` of (3.39).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis SobolevSpace.GraphSpace
open scoped Topology Sobolev

namespace DeGregorio

open _root_.DeGregorio.LinearStability Profiles Stability.TimeDerivative
open Stability.TimeDerivative.Coercivity

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

variable {g : ℝ → ℝ → ℝ}

namespace Stability.TimeDerivative

/-- The finite paper energy gives the weighted perturbation class. -/
theorem SpatialSlice.memLp_weightedPerturbation {t : ℝ} (slice : SpatialSlice g t) :
    MemLp (weightedPerturbation g t) 2 ν := by
  apply memLp_mul_sqrt_of_integrable_weighted_sq_ae
    (slice.regular.continuous.sub
      (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous
      ).aestronglyMeasurable
    measurable_weight.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ (weight_pos hx).le)
  exact slice.spatial_energy.vorticity

/-- The canonical graph-space H¹ representative of a compact classical slice. -/
def SpatialSlice.toH1 {t : ℝ} (slice : SpatialSlice g t) : W^{1,2}(ℝ^1) :=
  mkW12OfLipschitzCompactSupport
    (ContDiff.lipschitzWith_of_hasCompactSupport slice.hasCompactSupport
      (slice.regular.of_le (by norm_num) : ContDiff ℝ 1 _) one_ne_zero).choose_spec
    slice.hasCompactSupport

/-- The graph reconstruction agrees everywhere with the original smooth slice. -/
theorem SpatialSlice.realLineRepresentative_toH1 {t : ℝ} (slice : SpatialSlice g t) :
    realLineRepresentative slice.toH1 = fun x ↦ g x t :=
  realLineRepresentative_mkW12OfLipschitzCompactSupport _ _

end Stability.TimeDerivative

/-- A positive exponential bound forces the time energy to zero. -/
private theorem energy_tendsto_zero_of_energy_bound {a δ : ℝ} (hδ : 0 < δ)
    (henergy : ∀ t ∈ Ici a,
      energy g t ≤ energy g a * Real.exp (-(2 * δ) * (t - a))) :
    Tendsto (energy g) atTop (𝓝 0) := by
  exact Evolution.tendsto_zero_of_nonneg_le_exp (by positivity : 0 < 2 * δ)
    (fun t _ ↦ energy_nonneg g t) henergy

/-- Any sampling tending to infinity inherits global L² time-derivative decay.
Membership and the unweighted estimate follow from the local energy,
the canonical weight floor, and the odd compact support. -/
theorem time_vorticity_tendsto_zero_of_energy_bound
    {a δ : ℝ} (hδ : 0 < δ)
    (evolution : ∀ t ∈ Ici a, LocalEvolution g t)
    (slice : ∀ t ∈ Ici a, SpatialSlice g t)
    (henergy : ∀ t ∈ Ici a,
      energy g t ≤ energy g a * Real.exp (-(2 * δ) * (t - a)))
    {ι : Type*} {l : Filter ι} {τ : ι → ℝ}
    (hτ : ∀ i, a ≤ τ i) (hlimit : Tendsto τ l atTop) :
    Tendsto (fun i ↦
      (memLp_time_vorticity (evolution (τ i) (hτ i)) (slice (τ i) (hτ i))).toLp
        (fun x ↦ deriv (g x) (τ i))) l (𝓝 0) :=
  tendsto_toLp_zero_of_odd_supported_weighted_energy
    (by norm_num : (0 : ℝ) < 1 / 650) _
    (fun i ↦ (slice (τ i) (hτ i)).time_odd)
    (fun i ↦ (slice (τ i) (hτ i)).time_support)
    ((ae_restrict_mem measurableSet_Ioo).mono
      fun _ hx ↦ Stability.TimeCoercivity.one_div_650_le_weight hx)
    (fun i ↦ (evolution (τ i) (hτ i)).integrable_energy)
    ((energy_tendsto_zero_of_energy_bound hδ henergy).comp hlimit)

/-- The global L² norm of the original time derivative tends to zero as real
time tends to infinity. The extended norm makes no membership demand before `a`. -/
theorem time_vorticity_eLpNorm_tendsto_zero_of_energy_bound
    {a δ : ℝ} (hδ : 0 < δ)
    (evolution : ∀ t ∈ Ici a, LocalEvolution g t)
    (slice : ∀ t ∈ Ici a, SpatialSlice g t)
    (henergy : ∀ t ∈ Ici a,
      energy g t ≤ energy g a * Real.exp (-(2 * δ) * (t - a))) :
    Tendsto (fun t ↦ eLpNorm (fun x ↦ deriv (g x) t) 2 volume) atTop (𝓝 0) := by
  have hd := time_vorticity_tendsto_zero_of_energy_bound hδ evolution slice henergy
    (fun t ↦ le_max_left a t) (tendsto_atTop_mono (fun t ↦ le_max_right a t) tendsto_id)
  apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hd).congr'
  filter_upwards [eventually_ge_atTop a] with t ht
  apply eLpNorm_congr_ae
  filter_upwards
    [(memLp_time_vorticity (evolution (max a t) (le_max_left _ _))
      (slice (max a t) (le_max_left _ _))).coeFn_toLp,
      (Lp.coeFn_zero ℝ 2 volume)] with x hx hz
  change (_ : ℝ) - (_ : ℝ) = _
  rw [hx, hz]
  simp only [Pi.zero_apply, sub_zero, max_eq_right ht]

/-- Differentiation of the weighted curve after the constant extension ends. -/
private theorem hasDerivAt_weightedPerturbation_max
    {a t : ℝ} (hfinite : ∀ s ∈ Ici a, MemLp (weightedPerturbation g s) 2 ν)
    (ht : a < t) (evolution : LocalEvolution g t) :
    HasDerivAt
      (fun s ↦ (hfinite (max a s) (le_max_left _ _)).toLp
        (weightedPerturbation g (max a s)))
      (evolution.memLp_time_vorticity_weighted.toLp
        (fun x ↦ deriv (g x) t * √(weight x))) t := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (evolution.isOpen.mem_nhds evolution.mem) (Ioi_mem_nhds ht))
  apply hasDerivAt_toLp_of_memLp_bound
    (v := fun s x ↦ deriv (g x) s * √(weight x)) (by simp) _
    evolution.memLp_time_vorticity_weighted evolution.majorant₀_memLp
    (Metric.ball_mem_nhds t hε) (convex_ball t ε)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    intro s hs
    have hd := ((evolution.vorticity_regular x hx s (hball hs).1).comp s
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt two_ne_zero
    apply ((hd.hasDerivAt.sub_const (f₀ x)).mul_const (√(weight x))
      ).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (hball hs).2] with r hr
    simp only [weightedPerturbation, max_eq_right hr.le]
    rfl
  · filter_upwards [evolution.majorant] with x hx
    intro s hs
    exact (hx s (hball hs).1).1

/-- Positive exponential time-energy decay gives a full-time weighted limit.
Only finite perturbations on the time half-line are required. -/
theorem exists_weightedPerturbation_limit_on_Ici_of_energy_bound
    {a δ : ℝ} (hfinite : ∀ t ∈ Ici a, MemLp (weightedPerturbation g t) 2 ν)
    (hδ : 0 < δ) (evolution : ∀ t ∈ Ici a, LocalEvolution g t)
    (henergy : ∀ t ∈ Ici a,
      energy g t ≤ energy g a * Real.exp (-(2 * δ) * (t - a))) :
    ∃ limit : Lp ℝ 2 ν,
      Tendsto (fun t ↦ (hfinite (max a t) (le_max_left _ _)).toLp
        (weightedPerturbation g (max a t))) atTop (𝓝 limit) := by
  let U : ℝ → Lp ℝ 2 ν := fun t ↦
    (hfinite (max a t) (le_max_left _ _)).toLp (weightedPerturbation g (max a t))
  have hderiv : ∀ t ∈ Ici (a + 1), HasDerivAt U (deriv U t) t := by
    intro t ht
    have hat : a < t := (lt_add_one a).trans_le ht
    exact (hasDerivAt_weightedPerturbation_max hfinite hat
      (evolution t hat.le)).differentiableAt.hasDerivAt
  have hbound : ∀ t ∈ Ioi (a + 1),
      ‖deriv U t‖ ^ 2 ≤ energy g a * Real.exp (-(2 * δ) * (t - a)) := by
    intro t ht
    have hat : a < t := (lt_add_one a).trans ht
    have ev := evolution t hat.le
    have hd := hasDerivAt_weightedPerturbation_max hfinite hat ev
    have hsq : ‖deriv U t‖ ^ 2 = energy g t := by
      rw [hd.deriv, norm_toLp_mul_sqrt_eq_sqrt_integral ev.memLp_time_vorticity_weighted
        ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ (weight_pos hx).le)]
      exact Real.sq_sqrt (energy_nonneg g t)
    rw [hsq]
    exact henergy t hat.le
  obtain ⟨limit, hlimit, _⟩ :=
    Evolution.exists_limit_of_hasDerivAt_norm_sq_le_exp hδ (energy_nonneg g a) hderiv
      (aestronglyMeasurable_deriv U (volume.restrict (Ioi (a + 1)))) hbound
  exact ⟨limit, hlimit⟩

end DeGregorio
