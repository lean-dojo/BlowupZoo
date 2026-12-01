/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Blowup

/-!
# Uniform bounds along the constructed trajectory

Every slice `g(·, s)`, `s ≥ 0`, of a global continuation is odd, `C¹` and vanishes outside
`(-10, 10)`. For the smooth datum of `DeGregorio.blowup`, the fixed-profile certificates
keep the paper energy of `g(·, s) - f₀` at most `E_*²` at every `s ≥ 0`
(`LocalInitialization.energy_le`, proved with the main theorem in `DeGregorio.Outline`). The `H¹`
graphs of the slices are therefore bounded uniformly in time, which is what the asymptotic
statements of `Similarity` use.

## Main definitions

* `GlobalNormalizedH2Trajectory.sliceH1`: the `H¹` graph of a forward slice.

## Main results

* `LocalInitialization.norm_sliceH1_le`: the uniform `H¹` bound of the slices.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4.1, the last paragraph, where the bootstrap keeps the solution close to `ω̄` and the
  rate close to `c̄_ω < -0.69` for all `t > 0`; supplementary material, Section 11, the bound
  `E(t) < E_* = 5 · 10⁻⁴`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis SobolevSpace.GraphSpace
open _root_.DeGregorio _root_.DeGregorio.LinearStability
open scoped Sobolev

namespace DeGregorio.GlobalNormalizedH2Trajectory

variable {w₀ : ℝ → ℝ} (g : GlobalNormalizedH2Trajectory w₀) {s : ℝ}

/-- Every forward slice is `C¹` in space. -/
theorem contDiff_one_vorticity (hs : 0 ≤ s) : ContDiff ℝ 1 (fun x ↦ g.fields.vorticity x s) :=
  (g.trajectory (s + 1) (by linarith)).spatial_vorticity s ⟨hs, by linarith⟩

/-- Every forward slice is supported in `[-10, 10]`. -/
private theorem tsupport_vorticity_subset (hs : 0 ≤ s) :
    tsupport (fun x ↦ g.fields.vorticity x s) ⊆ Icc (-10) 10 :=
  (g.trajectory (s + 1) (by linarith)).support s ⟨hs, by linarith⟩

/-- Every forward slice has compact support. -/
theorem hasCompactSupport_vorticity (hs : 0 ≤ s) :
    HasCompactSupport (fun x ↦ g.fields.vorticity x s) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (g.tsupport_vorticity_subset hs)

/-- Every forward slice is odd. -/
theorem odd_vorticity (hs : 0 ≤ s) : Function.Odd (fun x ↦ g.fields.vorticity x s) :=
  ((g.trajectory (s + 1) (by linarith)).odd s ⟨hs, by linarith⟩).1

/-- Continuity and the fixed support make every forward slice vanish outside `(-10, 10)`. -/
theorem vorticity_eq_zero (hs : 0 ≤ s) {x : ℝ} (hx : x ∉ Ioo (-10 : ℝ) 10) :
    g.fields.vorticity x s = 0 := by
  have hsupp : Function.support (fun y ↦ g.fields.vorticity y s) ⊆ Ioo (-10) 10 := by
    rw [← interior_Icc]
    exact ((g.contDiff_one_vorticity hs).continuous.isOpen_support.subset_interior_iff).mpr
      ((subset_tsupport _).trans (g.tsupport_vorticity_subset hs))
  by_contra hne
  exact hx (hsupp hne)

/-- Every forward slice is Lipschitz. -/
theorem exists_lipschitzWith_vorticity (hs : 0 ≤ s) :
    ∃ K, LipschitzWith K (fun x ↦ g.fields.vorticity x s) :=
  (g.contDiff_one_vorticity hs).lipschitzWith_of_hasCompactSupport
    (g.hasCompactSupport_vorticity hs) one_ne_zero

/-- The `H¹` graph of the slice at time `max s 0`; for `s ≥ 0` it is the slice at `s`. -/
def sliceH1 (s : ℝ) : W^{1,2}(ℝ^1) :=
  mkW12OfLipschitzCompactSupport (g.exists_lipschitzWith_vorticity (le_max_right s 0)).choose_spec
    (g.hasCompactSupport_vorticity (le_max_right s 0))

/-- The continuous representative of `sliceH1 s` is the slice at time `max s 0`. -/
theorem realLineRepresentative_sliceH1 (s : ℝ) :
    realLineRepresentative (g.sliceH1 s) = fun x ↦ g.fields.vorticity x (max s 0) :=
  realLineRepresentative_mkW12OfLipschitzCompactSupport _ _

/-- At forward times the graph represents the slice itself. -/
theorem realLineRepresentative_sliceH1_of_nonneg (hs : 0 ≤ s) :
    realLineRepresentative (g.sliceH1 s) = fun x ↦ g.fields.vorticity x s := by
  rw [realLineRepresentative_sliceH1, max_eq_left hs]

end DeGregorio.GlobalNormalizedH2Trajectory

namespace DeGregorio.Dynamics

open Profiles Stability Certificates

variable (p : LocalInitialization (energyThreshold ^ 2)) (g : GlobalNormalizedH2Trajectory p.datum)

/-- The `H¹` graphs of the slices are bounded uniformly in time by the reference norm and
the energy threshold. -/
theorem LocalInitialization.norm_sliceH1_le (s : ℝ) :
    ‖g.sliceH1 s‖ ≤ ‖interpolatedProfileH1 exactSlopes‖ +
      (√(1300 : ℝ) + √(500000 / 97 : ℝ)) * energyThreshold := by
  have hs : 0 ≤ max s 0 := le_max_right s 0
  exact norm_le_of_weightedEnergySquared (g.sliceH1 s) (g.realLineRepresentative_sliceH1 s)
    (g.contDiff_one_vorticity hs) (g.odd_vorticity hs)
    (fun x hx ↦ g.vorticity_eq_zero hs fun h ↦ (not_lt.mpr hx) h.2)
    (by norm_num [energyThreshold]) (p.global_weightedEnergyIntegrable g hs)
    (p.energy_le g hs)

end DeGregorio.Dynamics
