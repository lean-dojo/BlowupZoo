/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.TimeDerivative.Dominated
public import PDE.Analysis.MeasureTheory.Lp.WeightedL2
public import DeGregorio.Stability.TimeDerivative.Decay

/-!
# Full-time weighted convergence from decay of the time vorticity

The local majorant for the time vorticity gives differentiation in L² of
`(g - f₀) √φ`. The time-energy inequality then makes this velocity integrable
on the whole time half-line. Completeness supplies a limit, with an exponential
error bound.

The subtraction of the reference matters: the reference itself has a nonzero
slope at the origin and does not lie in L²(φ). These results concern its
finite-energy perturbation. The evolution on the whole time half-line and the
time-energy decay bound remain inputs; convergence is a conclusion.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 3.3, the Cauchy argument after (3.38) and the exponential bound (3.39) for `ω(t) - ω_∞` in
  `L²(φ)`, which the last paragraph of Section 4.4.1 adapts to `a = 1`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology

namespace DeGregorio

open _root_.DeGregorio.LinearStability Profiles Stability.TimeDerivative
open Stability.TimeDerivative.Coercivity

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

variable {g : ℝ → ℝ → ℝ}

/-- The perturbation in unweighted L² coordinates for the singular energy. -/
def weightedPerturbation (g : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (g x t - f₀ x) * √(weight x)

/-- A local common majorant promotes the pointwise time derivative to the
L² derivative of the weighted perturbation. -/
private theorem hasDerivAt_weightedPerturbation
    (hfinite : ∀ t, MemLp (weightedPerturbation g t) 2 ν)
    {t : ℝ} (evolution : LocalEvolution g t) :
    ∃ hq : MemLp (fun x ↦ deriv (g x) t * √(weight x)) 2 ν,
      HasDerivAt (fun s ↦ (hfinite s).toLp (weightedPerturbation g s))
        (hq.toLp _) t := by
  have hq := evolution.memLp_time_vorticity_weighted
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (evolution.isOpen.mem_nhds evolution.mem)
  refine ⟨hq, hasDerivAt_toLp_of_memLp_bound
    (v := fun s x ↦ deriv (g x) s * √(weight x)) (by simp) hfinite hq
    evolution.majorant₀_memLp (Metric.ball_mem_nhds t hε) (convex_ball t ε) ?_ ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    intro s hs
    have hd := ((evolution.vorticity_regular x hx s (hball hs)).comp s
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt two_ne_zero
    exact (hd.hasDerivAt.sub_const (f₀ x)).mul_const (√(weight x))
  · filter_upwards [evolution.majorant] with x hx
    intro s hs
    exact (hx s (hball hs)).1

/-- The L² speed squared is precisely the time-vorticity energy. -/
private theorem norm_deriv_weightedPerturbation_sq
    (hfinite : ∀ t, MemLp (weightedPerturbation g t) 2 ν)
    {t : ℝ} (evolution : LocalEvolution g t) :
    ‖deriv (fun s ↦ (hfinite s).toLp (weightedPerturbation g s)) t‖ ^ 2 =
      energy g t := by
  obtain ⟨hq, hd⟩ := hasDerivAt_weightedPerturbation hfinite evolution
  rw [hd.deriv, norm_toLp_mul_sqrt_eq_sqrt_integral hq
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ (weight_pos hx).le)]
  exact Real.sq_sqrt (energy_nonneg g t)

/-- Integrating a time-energy decay bound gives a full-time weighted L² limit.
The local majorant supplies differentiation in L², so the convergence hypothesis
is not hidden in a function-space regularity assumption. -/
theorem exists_weightedPerturbation_limit_of_energy_bound
    (hfinite : ∀ t, MemLp (weightedPerturbation g t) 2 ν)
    {a δ : ℝ} (hδ : 0 < δ)
    (evolution : ∀ t ∈ Ici a, LocalEvolution g t)
    (henergy : ∀ t ∈ Ici a,
      energy g t ≤ energy g a * Real.exp (-(2 * δ) * (t - a))) :
    ∃ limit : Lp ℝ 2 ν,
      Tendsto (fun t ↦ (hfinite t).toLp (weightedPerturbation g t)) atTop (𝓝 limit) ∧
      ∀ t ∈ Ici a,
        ‖limit - (hfinite t).toLp (weightedPerturbation g t)‖ ≤
          √(energy g a) * Real.exp (-δ * (t - a)) / δ := by
  let U : ℝ → Lp ℝ 2 ν := fun t ↦ (hfinite t).toLp (weightedPerturbation g t)
  have hderiv : ∀ t ∈ Ici a, HasDerivAt U (deriv U t) t := by
    intro t ht
    obtain ⟨hq, hd⟩ := hasDerivAt_weightedPerturbation hfinite (evolution t ht)
    exact hd.differentiableAt.hasDerivAt
  apply Evolution.exists_limit_of_hasDerivAt_norm_sq_le_exp hδ (energy_nonneg g a)
    hderiv (aestronglyMeasurable_deriv U (volume.restrict (Ioi a)))
  intro t ht
  rw [norm_deriv_weightedPerturbation_sq hfinite (evolution t ht.le)]
  exact henergy t ht.le

end DeGregorio
