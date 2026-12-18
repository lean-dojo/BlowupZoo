/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
public import BoussinesqBlowup.Boundary.FiniteRank.Regularity
public import BoussinesqBlowup.Boundary.FiniteRank.Representation
public import BoussinesqBlowup.Boundary.Interfaces.WellPosedness
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import BoussinesqBlowup.Boundary.Analysis.InitialData
import Mathlib.Analysis.Calculus.TangentCone.Prod
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import PDE.Fluid.Incompressible.HalfPlane.VelocityBoundary

/-!
# The split of a well-posed solution: strain functional and time regularity

## Motivation

Does the solution given by local well-posedness have what the finite-rank split and the
continuity of the energy `E₄` ask of the perturbation `W`? This module proves the part that
depends on the solution alone: the integral that defines the strain functional `c_ω(ω(t))`
converges, `c_ω(ω(t))` is continuous in time, and the time differences of the vorticity are small
near the axis (step 2 of the outline, for the hypothesis `FiniteRankData.AdmitsSplitOn` of the
split; steps 3 and 4, for the continuity in time of the scalars of the energy and of `E₄`;
question `bb-steps`).

## The idea

For a solution of the normalized rescaled equations given by `WellPosedness` (Chen and Hou,
Part I, Lemma 4.7 and the footnote to (4.47)), this module proves what the finite-rank split and
the continuity of the energy need from the solution itself, on every `[0, t₀]` inside the life
span:

* the strain integrand `f_* ω(t)` of the full perturbation is integrable on the quadrant: near
  the origin `|ω(t)| ≤ C x₁` by oddness and `C¹` regularity, and beyond the support radius
  `ω(t) = -ω̄ = O(⟨x⟩^{ᾱ₁})` (`integrableOn_strainKernel_mul_perturbation_omega`);
* the time differences of the vorticity satisfy `|ω(s) - ω(t)| ≤ ε x₁` for `s` near `t`, by
  uniform continuity of the spatial gradient on a compact set (the solution is `C¹` jointly in
  space and time), so `t ↦ c_ω(ω(t))` is continuous
  (`continuousOn_strainAtOrigin_perturbation_omega`);
* the parts of `IsEnergyRegularOn` that come from the solution and the support of the modes
  (`isEnergyRegularOn_of_solution`), and `FiniteRankData.AdmitsSplitOn` for the full
  perturbation (`admitsSplitOn_perturbation`).

The first two items rest on one mechanism. The kernel `f_*(y) = y₁ y₂ / |y|⁴` of `c_ω` is at
most `|y|⁻²` on the quadrant, which is integrable neither at the origin nor at infinity in the
plane. A function that vanishes on the axis `x₁ = 0` is at most `x₁` times a bound of its
gradient, by the mean value inequality along the horizontal segment from the axis. This factor
turns `|y|⁻²` into `|y|⁻¹`, which is integrable on balls. At infinity the decay `⟨x⟩^{ᾱ₁}` of the
profile with `ᾱ₁ < 0` is enough.

## Main results

* `continuousOn_fderiv_vorticity`: the spatial gradient of the vorticity is continuous in
  space and time (all solutions that are `C¹` jointly in space and time on a set of times with
  unique derivatives).
* `eventually_abs_vorticity_sub_le`: `|ω_tot(s, x) - ω_tot(t, x)| ≤ ε x₁` on the quadrant for
  `s` near `t` in `[0, t₀]` (all such solutions with a vorticity that is odd in `x₁` and has a
  common support radius on `[0, t₀]`).
* `integrableOn_strainKernel_mul_perturbation_omega`: `f_* ω(t)` is integrable on the quadrant
  (all profiles with `P.Spec`; all vorticities at one time that are `C¹`, odd in `x₁` and vanish
  outside a ball on the closed upper half-plane).
* `continuousOn_strainAtOrigin_perturbation_omega`: `t ↦ c_ω(ω(t))` is continuous on `[0, t₀]`
  (all profiles with `P.Spec`; solutions as in the second item).
* `admitsSplitOn_perturbation`: `FiniteRankData.AdmitsSplitOn` for the perturbation on `[0, t₀]`,
  from a separated representation of the vorticities of the modes and the continuity in time of
  the velocity functionals and of three jets at the origin (all such solutions and data).
* `isEnergyRegularOn_of_solution`: `IsEnergyRegularOn` on `[0, t₀]` for `W₁ = W - Ŵ₂`, from the
  differentiability of `W₁`, the near-field bounds of its time differences and the continuity of
  two jets at the origin; `continuousOn_energy₄_of_solution`: the continuity of `E₄` that follows
  (all such solutions, all modes that vanish outside a box).

## Relations

The module uses the regularity `Boussinesq.HasClassicalVorticityStreamRegularityOn` of PDEAtlas
that `WellPosedness` (`Interfaces/WellPosedness.lean`) gives, the regularity, the symmetry and
the decay of the profile (`FrozenProfile.Spec.vorticity_regular`, `FrozenProfile.Spec.symmetric`,
`FrozenProfile.Spec.vorticity_decay`), and from `Analysis/EnergyContinuity.lean` the structure
`IsEnergyRegularOn` with `IsEnergyRegularOn.continuousOn_energy₄`, the comparison of strain
functionals `abs_strainAtOrigin_sub_le_of_bound` and the mean value inequality
`abs_le_mul_abs_of_foot`. `admitsSplitOn_perturbation` is
`FiniteRankData.SeparatedVorticity.admitsSplitOn` (`FiniteRank/Representation.lean`) with its
hypotheses on the strain functional proved. The far field of `isEnergyRegularOn_of_solution` is
`finiteRankRemainder_sub_eq_zero` (`FiniteRank/Regularity.lean`).

`FiniteRank/NearField.lean` uses `admitsSplitOn_perturbation` (in
`admitsSplitOn_perturbation_of_jets`, from which the split of an admissible history is built) and
`continuousOn_energy₄_of_solution` (in `continuousOn_energy₄_of_separatedSolution`).
`Stability/StrainComponents.lean` uses `isEnergyRegularOn_of_solution` for the continuity in time
of the scalars of `E₄` (`SplitHistory.IsSplit.continuousOn_scalarFunctional`).
`FiniteRank/JetEvolution.lean` uses `integrableOn_strainKernel_mul_perturbation_omega`. The
other three results of the list are used only inside this module.

## What stays open

These are hypotheses here and are proved in later modules: the continuity in time of the
velocity functionals `aᵢ(ω(t))` of the approximation, which are abstract linear maps
(`IsAdmissibleHistory.continuousOn_functional`, `Stability/VelocityFunctionals.lean`); the
continuity in time of the jets `ω_xy(t, 0)`, `η_xy(t, 0)`, `ξ_xx(t, 0)`, which are second and
third spatial derivatives of the total fields and are continuous in time by
`HasContinuousSpatialJetsOn` (`continuousOn_jets_perturbation`, `FiniteRank/NearField.lean`); and
the differentiability of `W₁` with the near-field bounds of its time differences, which need the
vanishing of the jets of `W₁`, Lemma 4.7, and third derivatives continuous in time
(`differentiableOn_finiteRankRemainder` and `eventually_finiteRankRemainder_sub_le`,
`FiniteRank/NearField.lean`; `tendsto_iteratedFDeriv_finiteRankRemainder`,
`FiniteRank/JetEvolution.lean`).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory PDE.Common IncompressibleFlow
open scoped ENNReal Topology

open EuclideanSpace (abs_apply_le_norm)
open IncompressibleFlow (uniqueDiffOn_closedUpper)
namespace Boussinesq.BoundaryBlowup

open HalfPlane (lifeSpan uniqueDiffOn_lifeSpan Icc_subset_lifeSpan)

/-! ### The spatial gradient of the vorticity -/

/-- **The spatial gradient of the vorticity is continuous in space and time** on `ℝ² × S` for a
solution `C¹` jointly in space and time on `S` (`HasClassicalVorticityStreamRegularityOn`), when
`S` admits unique derivatives. From it the gradients at nearby times are uniformly close on
balls, which gives the bound `|ω(s) - ω(t)| ≤ ε x₁`. Proof: the spatial gradient is the
derivative of the vorticity on `ℝ² × S` restricted to the directions of space, and that
derivative is continuous. -/
theorem continuousOn_fderiv_vorticity {sol : VorticityStreamFields} {S : Set ℝ}
    (hreg : HasClassicalVorticityStreamRegularityOn sol S) (hS : UniqueDiffOn ℝ S) :
    ContinuousOn (fun p : ℝ^2 × ℝ ↦ fderiv ℝ (fun y ↦ sol.vorticity y p.2) p.1) (univ ×ˢ S) := by
  set F : ℝ^2 × ℝ → ℝ := fun p ↦ sol.vorticity p.1 p.2
  set U : Set (ℝ^2 × ℝ) := univ ×ˢ S
  have hF : ContDiffOn ℝ 1 F U := hreg.vorticity_contDiffOn
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod hS
  have hcont : ContinuousOn (fun p ↦ (fderivWithin ℝ F U p).comp
      (ContinuousLinearMap.inl ℝ (ℝ^2) ℝ)) U :=
    (hF.continuousOn_fderivWithin hU le_rfl).clm_comp continuousOn_const
  refine hcont.congr fun p hp ↦ ?_
  have hFp : HasFDerivWithinAt F (fderivWithin ℝ F U p) U (p.1, p.2) :=
    (hF.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have hg : HasFDerivWithinAt (fun y : ℝ^2 ↦ (y, p.2)) (ContinuousLinearMap.inl ℝ (ℝ^2) ℝ)
      univ p.1 := (hasFDerivAt_prodMk_left p.1 p.2).hasFDerivWithinAt
  have hcomp := hFp.comp p.1 hg fun y _ ↦ Set.mk_mem_prod (mem_univ y) hp.2
  rw [hasFDerivWithinAt_univ] at hcomp
  exact hcomp.fderiv

/-- **Uniform smallness of the gradient differences.** On `[0, t₀]` inside the life span, the
spatial gradients of the vorticity at times `s` near `t` are uniformly close on every ball. -/
theorem eventually_norm_fderiv_vorticity_sub_le {sol : VorticityStreamFields} {T : ℝ≥0∞}
    {t₀ : ℝ} (hreg : HasClassicalVorticityStreamRegularityOn sol (lifeSpan T))
    (ht₀ : t₀ ∈ lifeSpan T) (R : ℝ) {t : ℝ} (ht : t ∈ Icc 0 t₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[Icc 0 t₀] t, ∀ z ∈ Metric.closedBall (0 : ℝ^2) R,
      ‖fderiv ℝ (fun y ↦ sol.vorticity y s) z - fderiv ℝ (fun y ↦ sol.vorticity y t) z‖ ≤ ε := by
  set G : ℝ^2 × ℝ → (ℝ^2 →L[ℝ] ℝ) := fun p ↦ fderiv ℝ (fun y ↦ sol.vorticity y p.2) p.1
  set K := Metric.closedBall (0 : ℝ^2) R ×ˢ Icc 0 t₀
  have hK : IsCompact K := (isCompact_closedBall 0 R).prod isCompact_Icc
  have hGK : ContinuousOn G K :=
    (continuousOn_fderiv_vorticity hreg (uniqueDiffOn_lifeSpan T)).mono
      fun p hp ↦ ⟨mem_univ _, Icc_subset_lifeSpan ht₀ hp.2⟩
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hGK) ε hε
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ)]
    with s hs hsδ z hz
  have hd : dist (z, s) (z, t) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hsδ
  have := hu (z, s) ⟨hz, hs⟩ (z, t) ⟨hz, ht⟩ hd
  rw [dist_eq_norm] at this
  exact this.le

/-- **The time differences of the vorticity vanish on the axis**: for `s` near `t` in `[0, t₀]`,
`|ω_tot(s, x) - ω_tot(t, x)| ≤ ε x₁` on the quadrant, when the vorticity is odd in `x₁` and
vanishes beyond a common radius. It is the field `sub_omega_le` of `IsEnergyRegularOn` and the
bound behind the continuity of `c_ω(ω(t))`. Proof: the difference vanishes on the axis by
oddness. Inside the ball its gradient is at most `ε` by uniform continuity on a compact set
(`eventually_norm_fderiv_vorticity_sub_le`), so the mean value inequality along the horizontal
segment from the axis gives `ε x₁`. Outside the ball the difference vanishes. -/
theorem eventually_abs_vorticity_sub_le {sol : VorticityStreamFields} {T : ℝ≥0∞} {t₀ R : ℝ}
    (hreg : HasClassicalVorticityStreamRegularityOn sol (lifeSpan T))
    (ht₀ : t₀ ∈ lifeSpan T) (hodd : ∀ t ∈ Icc 0 t₀, IsTangentiallyOdd fun x ↦ sol.vorticity x t)
    (hsupp : ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → sol.vorticity x t = 0) {t : ℝ}
    (ht : t ∈ Icc 0 t₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[Icc 0 t₀] t, ∀ x ∈ quadrant, |sol.vorticity x s - sol.vorticity x t| ≤ ε * x 0 := by
  filter_upwards [eventually_norm_fderiv_vorticity_sub_le hreg ht₀ R ht hε,
    self_mem_nhdsWithin] with s hs hsI x hx
  by_cases hxR : ‖x‖ ≤ R
  · have hdiff : ∀ τ ∈ Icc 0 t₀, Differentiable ℝ fun y ↦ sol.vorticity y τ := fun τ hτ ↦
      (hreg.vorticity_spatial_contDiff (Icc_subset_lifeSpan ht₀ hτ)).differentiable (by norm_num)
    set g : ℝ^2 → ℝ := fun y ↦ sol.vorticity y s - sol.vorticity y t
    have hfoot : g (EuclideanSpace.single 1 (x 1)) = 0 := by
      simp only [g, (hodd s hsI).apply_eq_zero (x := EuclideanSpace.single 1 (x 1)) (by simp)
        (by simpa using hx.2.le), (hodd t ht).apply_eq_zero (x := EuclideanSpace.single 1 (x 1))
        (by simp) (by simpa using hx.2.le), sub_self]
    have hball := (convex_closedBall (0 : ℝ^2) ‖x‖).segment_subset
      (mem_closedBall_zero_iff.2 (norm_single_one_le x)) (mem_closedBall_zero_iff.2 le_rfl)
    have key := abs_le_mul_abs_of_foot (g := g) (fun w _ ↦ ((hdiff s hsI).sub (hdiff t ht)) w)
      hfoot (K := ε) fun w hw ↦ by
        rw [fderiv_fun_sub ((hdiff s hsI) w) ((hdiff t ht) w)]
        exact hs w (mem_closedBall_zero_iff.2
          ((mem_closedBall_zero_iff.1 (hball hw)).trans hxR))
    rwa [abs_of_pos hx.1] at key
  · push Not at hxR
    rw [hsupp s hsI x hx.2.le hxR, hsupp t ht x hx.2.le hxR, sub_self, abs_zero]
    exact mul_nonneg hε.le hx.1.le

/-- A real function whose differences from its value at `t` are eventually at most `C ε` is
continuous at `t`. -/
private theorem continuousWithinAt_of_abs_sub_le {f : ℝ → ℝ} {I : Set ℝ} {t C : ℝ}
    (h : ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, |f s - f t| ≤ C * ε) : ContinuousWithinAt f I t := by
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hK : 0 < |C| + 1 := by positivity
  filter_upwards [h (ε / (2 * (|C| + 1))) (by positivity)] with s hs
  rw [Real.dist_eq]
  calc |f s - f t| ≤ C * (ε / (2 * (|C| + 1))) := hs
    _ ≤ (|C| + 1) * (ε / (2 * (|C| + 1))) :=
        mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- The vorticity of the perturbation is `ω_tot - ω̄`. -/
theorem perturbation_omega_apply (P : FrozenProfile) (sol : VorticityStreamFields) (t : ℝ)
    (x : ℝ^2) : (perturbation P sol t).omega x = sol.vorticity x t - P.vorticity x :=
  rfl

/-- **Continuity of `c_ω(ω(t))`** for the full perturbation of a well-posed solution on
`[0, t₀]` inside the life span: the differences of the vorticity are supported in a common ball
and vanish on the axis, so the strain integrals converge (`abs_strainAtOrigin_sub_le_of_bound`).
In `AdmitsSplitOn` this is the continuity of the linear functional of the strain mode and of the
factor `c_ω` of the nonlinear functionals. Proof: the profile cancels in `ω(s) - ω(t)`. On the
common ball `|f_* (ω(s) - ω(t))| ≤ ε |y|⁻¹`, by `|f_*| ≤ |y|⁻²` and `|ω(s) - ω(t)| ≤ ε y₁`, and
`|y|⁻¹` is integrable on a ball of the plane. -/
theorem continuousOn_strainAtOrigin_perturbation_omega {P : FrozenProfile} (hP : P.Spec)
    {sol : VorticityStreamFields} {T : ℝ≥0∞} {t₀ R : ℝ}
    (hreg : HasClassicalVorticityStreamRegularityOn sol (lifeSpan T))
    (ht₀ : t₀ ∈ lifeSpan T) (hodd : ∀ t ∈ Icc 0 t₀, IsTangentiallyOdd fun x ↦ sol.vorticity x t)
    (hsupp : ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → sol.vorticity x t = 0) :
    ContinuousOn (fun t ↦ strainAtOrigin (perturbation P sol t).omega) (Icc 0 t₀) := by
  intro t ht
  set b₁ := (Metric.ball (0 : ℝ^2) (R + 1)).indicator fun y ↦ ‖y‖⁻¹
  have hb₁ : IntegrableOn b₁ quadrant := integrableOn_indicator_ball_inv_norm (R + 1)
  -- it is enough that `|c_ω(ω(s)) - c_ω(ω(t))| ≤ C ε` for `s` near `t`, with `C = (4/π) ∫ b₁`
  refine continuousWithinAt_of_abs_sub_le (C := 4 / Real.pi * ∫ y in quadrant, b₁ y)
    fun ε hε ↦ ?_
  filter_upwards [eventually_abs_vorticity_sub_le hreg ht₀ hodd hsupp ht hε,
    self_mem_nhdsWithin] with s hs hsI
  have hcont : ∀ τ ∈ Icc 0 t₀, Continuous fun y ↦ sol.vorticity y τ := fun τ hτ ↦
    (hreg.vorticity_spatial_contDiff (Icc_subset_lifeSpan ht₀ hτ)).continuous
  have hm : ContinuousOn (fun y ↦ strainKernel y * ((perturbation P sol s).omega y -
      (perturbation P sol t).omega y)) quadrant := by
    have hωbar : ContinuousOn P.vorticity quadrant :=
      hP.vorticity_regular.contDiffOn.continuousOn.mono fun y hy ↦ hy.2.le
    exact continuousOn_strainKernel.mul ((((hcont s hsI).continuousOn).sub hωbar).sub
      (((hcont t ht).continuousOn).sub hωbar))
  -- the strain functionals are compared through the integrable bound `ε b₁` of the integrand
  have key := abs_strainAtOrigin_sub_le_of_bound (b := fun y ↦ ε * b₁ y)
    (hm.aestronglyMeasurable isOpen_quadrant.measurableSet) (hb₁.const_mul ε) ?_
  · rw [integral_const_mul] at key
    linarith
  -- the pointwise bound: the profile cancels in the difference, which vanishes beyond the radius
  intro y hy
  rw [perturbation_omega_apply, perturbation_omega_apply, sub_sub_sub_cancel_right]
  by_cases hyR : R < ‖y‖
  · rw [hsupp s hsI y hy.2.le hyR, hsupp t ht y hy.2.le hyR, sub_self, mul_zero, abs_zero]
    have : 0 ≤ b₁ y := Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.2 (norm_nonneg _)) y
    positivity
  -- inside the ball: `|f_*| ≤ |y|⁻²` and `|ω(s) - ω(t)| ≤ ε y₁ ≤ ε |y|`
  push Not at hyR
  have hmem : y ∈ Metric.ball (0 : ℝ^2) (R + 1) := by simpa using hyR.trans_lt (lt_add_one R)
  rw [show b₁ y = ‖y‖⁻¹ from Set.indicator_of_mem hmem _, abs_mul]
  have hk := abs_strainKernel_le hy
  have ht0 : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
  have hut : y 0 ≤ ‖y‖ := (le_abs_self _).trans (abs_apply_le_norm y 0)
  calc |strainKernel y| * |sol.vorticity y s - sol.vorticity y t| ≤ (‖y‖ ^ 2)⁻¹ * (ε * ‖y‖) :=
        mul_le_mul hk ((hs y hy).trans (by gcongr)) (abs_nonneg _) (by positivity)
    _ = ε * ‖y‖⁻¹ := by field_simp

/-- Every point of the horizontal segment from the foot `(0, x₂)` to `x` has the height `x₂`. -/
private theorem apply_one_of_mem_segment_foot {x w : ℝ^2}
    (hw : w ∈ segment ℝ (EuclideanSpace.single 1 (x 1)) x) : w 1 = x 1 := by
  obtain ⟨a, b, _, _, hab, rfl⟩ := hw
  have h1 : (EuclideanSpace.single (1 : Fin 2) (x 1)) 1 = x 1 := by simp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1]
  rw [← add_mul, hab, one_mul]

/-- **Integrability of the strain integrand of the full perturbation** (`AdmitsSplitOn`, Part I
(5.67)): if the vorticity of a solution at time `t` is `C¹`, odd in `x₁` and vanishes outside the
ball of radius `R` on the closed upper half-plane, then `f_* ω(t)` with `ω(t) = ω_tot(t) - ω̄` is
integrable on the quadrant. Near the origin `|ω(t)| ≤ C x₁`; beyond the radius `ω(t) = -ω̄`, which
decays like `⟨x⟩^{ᾱ₁}` with `ᾱ₁ < 0`. With it `c_ω` is additive on `ω(t)` minus Duhamel integrals
of the modes, the third condition of `AdmitsSplitOn`. Proof: by `|f_*| ≤ |y|⁻²` the integrand is
at most `C |y|⁻¹` on a ball and `C' (1 + |y|)^{ᾱ₁ - 2}` beyond it, and both bounds are integrable
on the plane. -/
theorem integrableOn_strainKernel_mul_perturbation_omega {P : FrozenProfile} (hP : P.Spec)
    {sol : VorticityStreamFields} {t R : ℝ} (hω : ContDiff ℝ 1 fun x ↦ sol.vorticity x t)
    (hodd : IsTangentiallyOdd fun x ↦ sol.vorticity x t)
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → sol.vorticity x t = 0) :
    IntegrableOn (fun y ↦ strainKernel y * (perturbation P sol t).omega y) quadrant := by
  set S := {x : ℝ^2 | 0 ≤ x 1}
  set R₁ := max R 1
  have hR₁ : 1 ≤ R₁ := le_max_right R 1
  have hsupp₁ : ∀ x : ℝ^2, 0 ≤ x 1 → R₁ < ‖x‖ → sol.vorticity x t = 0 :=
    fun x hx hxR ↦ hsupp x hx ((le_max_left R 1).trans_lt hxR)
  have hreg : ContDiffOn ℝ 4 P.vorticity S := hP.vorticity_regular.contDiffOn
  set g := (perturbation P sol t).omega
  -- the gradient bounds on the ball
  obtain ⟨K₁, hK₁⟩ := (isCompact_closedBall (0 : ℝ^2) R₁).exists_bound_of_continuousOn
    (hω.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨K₂, hK₂⟩ := ((isCompact_closedBall (0 : ℝ^2) R₁).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous))
    |>.exists_bound_of_continuousOn
      ((hreg.continuousOn_fderivWithin uniqueDiffOn_closedUpper (by norm_num)).mono
        inter_subset_right)
  -- inside the ball `|ω(t, y)| ≤ (K₁ + K₂) y₁`, because `ω(t)` vanishes on the axis `y₁ = 0`
  have hnear : ∀ y ∈ quadrant, ‖y‖ ≤ R₁ → |g y| ≤ (K₁ + K₂) * y 0 := by
    intro y hy hyR
    have hball := (convex_closedBall (0 : ℝ^2) ‖y‖).segment_subset
      (mem_closedBall_zero_iff.2 (norm_single_one_le y)) (mem_closedBall_zero_iff.2 le_rfl)
    have hH : ∀ w ∈ segment ℝ (EuclideanSpace.single 1 (y 1)) y, S ∈ 𝓝 w := fun w hw ↦ by
      refine Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds ?_)
        fun z (hz : (0 : ℝ) < z 1) ↦ show (0 : ℝ) ≤ z 1 from hz.le
      change (0 : ℝ) < w 1
      rw [apply_one_of_mem_segment_foot hw]; exact hy.2
    have hdiff : ∀ w ∈ segment ℝ (EuclideanSpace.single 1 (y 1)) y,
        DifferentiableAt ℝ P.vorticity w := fun w hw ↦
      ((hreg.contDiffAt (hH w hw)).differentiableAt (by norm_num))
    -- the solution and the profile are odd in `y₁`, so both vanish at the foot `(0, y₂)` of `y`
    have hfoot : g (EuclideanSpace.single 1 (y 1)) = 0 := by
      change sol.vorticity _ t - P.vorticity _ = 0
      rw [hodd.apply_eq_zero (x := EuclideanSpace.single 1 (y 1)) (by simp)
          (by simpa using hy.2.le),
        hP.symmetric.vorticity_odd.apply_eq_zero (x := EuclideanSpace.single 1 (y 1)) (by simp)
          (by simpa using hy.2.le), sub_self]
    -- the mean value inequality along the horizontal segment from the foot to `y`
    have key := abs_le_mul_abs_of_foot (g := g)
      (fun w hw ↦ ((hω.differentiable (by norm_num)) w).sub (hdiff w hw)) hfoot (K := K₁ + K₂)
      fun w hw ↦ by
        have hwR : w ∈ Metric.closedBall (0 : ℝ^2) R₁ :=
          mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 (hball hw)).trans hyR)
        change ‖fderiv ℝ (fun z ↦ sol.vorticity z t - P.vorticity z) w‖ ≤ _
        rw [fderiv_fun_sub ((hω.differentiable (by norm_num)) w) (hdiff w hw)]
        have hw1 : (0 : ℝ) ≤ w 1 := by rw [apply_one_of_mem_segment_foot hw]; exact hy.2.le
        have hK₂' : ‖fderiv ℝ P.vorticity w‖ ≤ K₂ := by
          rw [← fderivWithin_of_mem_nhds (hH w hw)]; exact hK₂ w ⟨hwR, hw1⟩
        exact (norm_sub_le _ _).trans (add_le_add (hK₁ w hwR) hK₂')
    rwa [abs_of_pos hy.1] at key
  -- the decay beyond the radius
  obtain ⟨C, hC⟩ := hP.vorticity_decay
  set Cp := max C 0
  have hfar : ∀ y ∈ quadrant, R₁ < ‖y‖ →
      |g y| ≤ Cp * (1 + ‖y‖) ^ P.farFieldExponent := by
    intro y hy hyR
    change |sol.vorticity y t - P.vorticity y| ≤ _
    rw [hsupp₁ y hy.2.le hyR, zero_sub, abs_neg]
    have := hC 0 (Nat.zero_le 3) y hy.2
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at this
    exact this.trans (by gcongr; exact le_max_left C 0)
  have hα : P.farFieldExponent < 0 := by
    have := hP.farFieldExponent_mem.2; linarith
  -- the dominating function
  set F : ℝ^2 → ℝ := fun y ↦ (K₁ + K₂) *
      (Metric.ball (0 : ℝ^2) (R₁ + 1)).indicator (fun z ↦ ‖z‖⁻¹) y +
    4 * Cp * (1 + ‖y‖) ^ (-(2 - P.farFieldExponent))
  have hK : 0 ≤ K₁ + K₂ := by
    have h1 := (norm_nonneg _).trans (hK₁ 0 (by simp; linarith))
    have h2 := (norm_nonneg _).trans (hK₂ 0 ⟨by simp; linarith, le_refl (0 : ℝ)⟩)
    linarith
  -- `F` is integrable: `|y|⁻¹` on a ball of the plane, and `(1 + |y|)^{ᾱ₁ - 2}` because `ᾱ₁ < 0`
  have hFint : IntegrableOn F quadrant := by
    refine ((integrableOn_indicator_ball_inv_norm (R₁ + 1)).const_mul (K₁ + K₂)).add ?_
    refine ((integrable_one_add_norm ?_).const_mul (4 * Cp)).integrableOn
    rw [finrank_euclideanSpace_fin]; push_cast; linarith
  have hcont : ContinuousOn (fun y ↦ strainKernel y * g y) quadrant :=
    continuousOn_strainKernel.mul ((hω.continuous.continuousOn).sub
      (hreg.continuousOn.mono fun y hy ↦ hy.2.le))
  -- the integrand is dominated by `F` at every point of the quadrant, by `|f_*(y)| ≤ |y|⁻²`
  refine hFint.mono' (hcont.aestronglyMeasurable isOpen_quadrant.measurableSet)
    ((ae_restrict_iff' isOpen_quadrant.measurableSet).2 (Eventually.of_forall fun y hy ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul]
  have hk := abs_strainKernel_le hy
  have ht0 : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
  have hut : y 0 ≤ ‖y‖ := (le_abs_self _).trans (abs_apply_le_norm y 0)
  have hCp : 0 ≤ Cp := le_max_right C 0
  have hind : 0 ≤ (Metric.ball (0 : ℝ^2) (R₁ + 1)).indicator (fun z ↦ ‖z‖⁻¹) y :=
    Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.2 (norm_nonneg _)) y
  have hpow : 0 ≤ (1 + ‖y‖) ^ (-(2 - P.farFieldExponent)) := Real.rpow_nonneg (by positivity) _
  by_cases hyR : ‖y‖ ≤ R₁
  -- inside the ball: `|y|⁻² (K₁ + K₂) y₁ ≤ (K₁ + K₂) |y|⁻¹`
  · have hmem : y ∈ Metric.ball (0 : ℝ^2) (R₁ + 1) := by
      simpa using hyR.trans_lt (lt_add_one R₁)
    calc |strainKernel y| * |g y| ≤ (‖y‖ ^ 2)⁻¹ * ((K₁ + K₂) * ‖y‖) :=
          mul_le_mul hk ((hnear y hy hyR).trans (by gcongr)) (abs_nonneg _) (by positivity)
      _ = (K₁ + K₂) * ‖y‖⁻¹ := by field_simp
      _ ≤ F y := by
          simp only [F, Set.indicator_of_mem hmem]
          exact le_add_of_nonneg_right (by positivity)
  -- beyond the ball: `|y|⁻² ≤ 4 (1 + |y|)⁻²` since `|y| ≥ 1`, and `ω(t) = -ω̄` decays
  · push Not at hyR
    have h1y : 1 + ‖y‖ ≤ 2 * ‖y‖ := by linarith
    have hinv : (‖y‖ ^ 2)⁻¹ ≤ 4 * (1 + ‖y‖) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two]
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      calc (4 * ((1 + ‖y‖) ^ 2)⁻¹)⁻¹ = (1 + ‖y‖) ^ 2 / 4 := by field_simp
        _ ≤ ‖y‖ ^ 2 := by nlinarith
    have hmul : (1 + ‖y‖) ^ (-2 : ℝ) * (1 + ‖y‖) ^ P.farFieldExponent =
        (1 + ‖y‖) ^ (-(2 - P.farFieldExponent)) := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    calc |strainKernel y| * |g y| ≤ (4 * (1 + ‖y‖) ^ (-2 : ℝ)) *
          (Cp * (1 + ‖y‖) ^ P.farFieldExponent) :=
          mul_le_mul (hk.trans hinv) (hfar y hy hyR) (abs_nonneg _) (by positivity)
      _ = 4 * Cp * (1 + ‖y‖) ^ (-(2 - P.farFieldExponent)) := by rw [← hmul]; ring
      _ ≤ F y := le_add_of_nonneg_left (mul_nonneg hK hind)

/-! ### The split of a well-posed solution -/

/-- **The admissibility of the split for a well-posed solution** (`AdmitsSplitOn` for the
full perturbation `W(t)` on `[0, t₀]` inside the life span). With a separated representation of
the vorticities of the modes, it remains to know that the velocity functionals `aᵢ(ω(t))` and the
jets `ω_xy(t, 0)`, `η_xy(t, 0)`, `ξ_xx(t, 0)` of the nonlinear functionals are continuous in time;
the integrability of `f_* ω(t)` and the continuity of `c_ω(ω(t))` come from the solution. The
split of an admissible history uses it through `admitsSplitOn_perturbation_of_jets`. Proof:
`FiniteRankData.SeparatedVorticity.admitsSplitOn`; each nonlinear functional is `c_ω(ω(t))` times
one of the jets plus a constant of the profile. -/
theorem admitsSplitOn_perturbation {P : FrozenProfile} (hP : P.Spec) {D : FiniteRankData}
    (R : D.SeparatedVorticity) {sol : VorticityStreamFields} {T : ℝ≥0∞} {t₀ ρ : ℝ}
    (hreg : HasClassicalVorticityStreamRegularityOn sol (lifeSpan T))
    (ht₀ : t₀ ∈ lifeSpan T) (hodd : ∀ t ∈ Icc 0 t₀, IsTangentiallyOdd fun x ↦ sol.vorticity x t)
    (hsupp : ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → sol.vorticity x t = 0)
    (hvel : ∀ i, ContinuousOn (fun t ↦ D.approx.functional i (perturbation P sol t).omega)
      (Icc 0 t₀))
    (hjet : ContinuousOn (fun t ↦ mixedDerivAtOrigin (perturbation P sol t).omega) (Icc 0 t₀) ∧
      ContinuousOn (fun t ↦ mixedDerivAtOrigin (perturbation P sol t).eta) (Icc 0 t₀) ∧
      ContinuousOn (fun t ↦ xxDerivAtOrigin (perturbation P sol t).xi) (Icc 0 t₀)) :
    D.AdmitsSplitOn P (perturbation P sol) (Icc 0 t₀) := by
  have hstrain := continuousOn_strainAtOrigin_perturbation_omega hP hreg ht₀ hodd hsupp
  refine R.admitsSplitOn (fun t ht ↦ ht.1) (fun l ↦ ?_) (fun k ↦ ?_) fun t ht ↦ ?_
  · rcases l with _ | i
    · exact hstrain
    · exact hvel i
  · fin_cases k
    · exact (hstrain.mul hjet.1).add continuousOn_const
    · exact (hstrain.mul hjet.2.1).add continuousOn_const
    · exact (hstrain.mul hjet.2.2).add continuousOn_const
  · exact integrableOn_strainKernel_mul_perturbation_omega hP
      (hreg.vorticity_spatial_contDiff (Icc_subset_lifeSpan ht₀ ht)) (hodd t ht) (hsupp t ht)

/-- **The regularity behind the continuity of `E₄` for a well-posed solution.** For a solution on
its life span, `t₀` in the life span, a common support radius `R` of the solution on `[0, t₀]`,
modes vanishing outside the box `[-L, L] × [0, L]`, and `W₁ = W - Ŵ₂` on `[0, t₀]`, the far field,
the continuity of `ω(t)` on the quadrant and the bounds `|ω(s) - ω(t)| ≤ ε x₁` hold; with the
differentiability of `W₁(t)` on the quadrant, the bounds `|D| ≤ ε x₁ |x|²`, `|∇D| ≤ ε |x|²` of its
time differences `D` on the whole quadrant, and the continuity of the jets `θ_xxy(t, 0)`,
`ω_xy(t, 0)`, this gives `IsEnergyRegularOn` on `[0, t₀]`, hence the continuity of `E₄`
(`IsEnergyRegularOn.continuousOn_energy₄`). `FiniteRank/NearField.lean` derives the three
remaining hypotheses from a separated representation of the modes, the time regularity of the
solution and the vanishing jets of `W₁`. Proof: beyond the radius `max R (2 L) + 1` the states do
not change in time (`finiteRankRemainder_sub_eq_zero`), the bound of the vorticity differences is
`eventually_abs_vorticity_sub_le`, and the other fields are the hypotheses. -/
theorem isEnergyRegularOn_of_solution {P : FrozenProfile} (hP : P.Spec) {D : FiniteRankData}
    {sol : VorticityStreamFields} {W₁ : ℝ → PerturbationState} {T : ℝ≥0∞} {t₀ R L : ℝ}
    (hreg : HasClassicalVorticityStreamRegularityOn sol (lifeSpan T))
    (ht₀ : t₀ ∈ lifeSpan T) (hodd : ∀ t ∈ Icc 0 t₀, IsTangentiallyOdd fun x ↦ sol.vorticity x t)
    (hsupp : ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ →
      sol.vorticity x t = 0 ∧ sol.temperature x t = 0)
    (hmode : ∀ m τ j (x : ℝ^2), 0 ≤ τ → 0 ≤ x 1 → (L < |x 0| ∨ L < x 1) →
      (D.solution m τ).component j x = 0)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    (hdiff : ∀ t ∈ Icc 0 t₀, ∀ i, DifferentiableOn ℝ ((W₁ t).component i) quadrant)
    (hsub : ∀ t ∈ Icc 0 t₀, ∀ ε > 0, ∀ᶠ s in 𝓝[Icc 0 t₀] t, ∀ i, ∀ x ∈ quadrant,
      |(W₁ s).component i x - (W₁ t).component i x| ≤ ε * (x 0 * ‖x‖ ^ 2) ∧
        ‖fderiv ℝ (fun y ↦ (W₁ s).component i y - (W₁ t).component i y) x‖ ≤ ε * ‖x‖ ^ 2)
    (heta : ContinuousOn (fun t ↦ mixedDerivAtOrigin (perturbation P sol t).eta) (Icc 0 t₀))
    (homega : ContinuousOn (fun t ↦ mixedDerivAtOrigin (perturbation P sol t).omega)
      (Icc 0 t₀)) :
    IsEnergyRegularOn W₁ (perturbation P sol) (Icc 0 t₀) (max R (2 * L) + 1) where
  differentiableOn := hdiff
  continuousOn_omega t ht :=
    ((hreg.vorticity_spatial_contDiff (Icc_subset_lifeSpan ht₀ ht)).continuous.continuousOn).sub
      (hP.vorticity_regular.contDiffOn.continuousOn.mono fun y hy ↦ hy.2.le)
  eq_of_le_norm s hs t ht x hx hxR :=
    finiteRankRemainder_sub_eq_zero hsupp hmode hsplit hs ht hx.2 (by linarith)
  sub_le := hsub
  sub_omega_le t ht ε hε := by
    filter_upwards [eventually_abs_vorticity_sub_le hreg ht₀ hodd
      (fun τ hτ x hx hxR ↦ (hsupp τ hτ x hx hxR).1) ht hε] with s hs x hx
    rw [perturbation_omega_apply, perturbation_omega_apply, sub_sub_sub_cancel_right]
    exact hs x hx
  continuousOn_mixedDerivAtOrigin_eta := heta
  continuousOn_mixedDerivAtOrigin_omega := homega

/-- **Continuity of `E₄` for a well-posed solution**: under the hypotheses of
`isEnergyRegularOn_of_solution`, `t ↦ E₄(W₁(t), W(t))` is continuous on `[0, t₀]`, the continuity
hypothesis of `energy₄_lt_of_bootstrap_of_pos`. Proof: `IsEnergyRegularOn.continuousOn_energy₄`. -/
theorem continuousOn_energy₄_of_solution {P : FrozenProfile} (hP : P.Spec) {D : FiniteRankData}
    {sol : VorticityStreamFields} {W₁ : ℝ → PerturbationState} {T : ℝ≥0∞} {t₀ R L : ℝ}
    (hreg : HasClassicalVorticityStreamRegularityOn sol (lifeSpan T))
    (ht₀ : t₀ ∈ lifeSpan T) (hodd : ∀ t ∈ Icc 0 t₀, IsTangentiallyOdd fun x ↦ sol.vorticity x t)
    (hsupp : ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ →
      sol.vorticity x t = 0 ∧ sol.temperature x t = 0)
    (hmode : ∀ m τ j (x : ℝ^2), 0 ≤ τ → 0 ≤ x 1 → (L < |x 0| ∨ L < x 1) →
      (D.solution m τ).component j x = 0)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    (hdiff : ∀ t ∈ Icc 0 t₀, ∀ i, DifferentiableOn ℝ ((W₁ t).component i) quadrant)
    (hsub : ∀ t ∈ Icc 0 t₀, ∀ ε > 0, ∀ᶠ s in 𝓝[Icc 0 t₀] t, ∀ i, ∀ x ∈ quadrant,
      |(W₁ s).component i x - (W₁ t).component i x| ≤ ε * (x 0 * ‖x‖ ^ 2) ∧
        ‖fderiv ℝ (fun y ↦ (W₁ s).component i y - (W₁ t).component i y) x‖ ≤ ε * ‖x‖ ^ 2)
    (heta : ContinuousOn (fun t ↦ mixedDerivAtOrigin (perturbation P sol t).eta) (Icc 0 t₀))
    (homega : ContinuousOn (fun t ↦ mixedDerivAtOrigin (perturbation P sol t).omega)
      (Icc 0 t₀)) :
    ContinuousOn (fun t ↦ energy₄ (W₁ t) (perturbation P sol t)) (Icc 0 t₀) :=
  (isEnergyRegularOn_of_solution hP hreg ht₀ hodd hsupp hmode hsplit hdiff hsub heta
    homega).continuousOn_energy₄

end Boussinesq.BoundaryBlowup
