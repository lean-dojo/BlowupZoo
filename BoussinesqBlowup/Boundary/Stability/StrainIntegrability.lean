/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.StrainForcing
import PDE.Analysis.MeasureTheory.Lp.RadialPower.NearFarIntegrable

/-!
# Integrability of the strain pairings from pointwise bounds

## Motivation

The strain pairings are integrals over the quadrant against a kernel that is `|y|⁻²` in size.
When do the integrals in their bound and in the integration by parts converge? This module
reduces the convergence to pointwise bounds near the origin and at infinity (step 4 of the
outline, the bootstrap: a hypothesis of the bound of the strain forcing; question `bb-steps`).

## The idea

The integration by parts (5.69) of the strain pairings and the bound of the strain forcing
(Appendix D.1) use the seven conditions `FrozenProfile.IsStrainRegular`: regularity of the energy
component `W₁ⱼ` and of the stream, and integrability on the quadrant of `q f_* Gⱼ`, `q f_* W₁ⱼ`,
`q f_* b·∇W₁ⱼ`, `div(b q f_*) W₁ⱼ` and of the majorant `|W₁ⱼ| |q| |b| / |y|³` of the boundary
terms, with `b = c̄_l x + ū^N + U`. This module derives all seven from pointwise bounds.

The mechanism is a count of powers in the plane. The kernel `f_*` is homogeneous of degree `-2`
and its gradient of degree `-3`. If `W₁ⱼ` and `Gⱼ` are `O(|y|)` near the origin and
`O(|y|^(-β))` at infinity, with matching bounds of `∇W₁ⱼ`, and the velocity grows at most
linearly, then every integrand is `O(|y|⁻¹)` at the origin and `O(|y|^(-2-β))` at infinity, and
such a function is integrable in the plane.

## Main results

* `exists_norm_fderiv_strainKernel_le`: `|∇f_*| ≤ C / |y|³` (the kernel is `(-2)`-homogeneous).
* `IsStrainWeight q`: `q` is `C¹`, `|q| ≤ 1` and `∇q` is bounded on the quadrant and vanishes
  there outside a ball (definition); `1` and `χ_ode` are weights (`isStrainWeight_one`,
  `isStrainWeight_odeCutoff`).
* `exists_abs_transportedKernel_le`: `|c f_* (y·∇q) + V·∇(q f_*)| ≤ C / |y|²` on the quadrant when
  `|V(y)| ≤ C_b |y|` (all weights and all such fields).
* `FrozenProfile.Spec.isStrainRegular_of_bounds`: if `|W₁ⱼ|, |Gⱼ| ≤ C |y|` and `|∇W₁ⱼ| ≤ C` near
  the origin, `|W₁ⱼ|, |Gⱼ| ≤ C |y|^(-β)` and `|∇W₁ⱼ| ≤ C |y|^(-1-β)` away from it (`β > 0`), and
  `|ū^N + U| ≤ C_b |y|`, then `IsStrainRegular` holds (all profiles with `P.Spec`, all states
  with these bounds).
* `FrozenProfile.Spec.isStrainRegular_of_eq_zero`: the same when `W₁ⱼ` vanishes beyond a radius
  `r`, with the bounds of `W₁ⱼ`, `∇W₁ⱼ` and `ū^N + U` only inside `r` and the convergence of the
  pairing of the forcing as a hypothesis (all profiles with `P.Spec`).

## Relations

`FrozenProfile.IsStrainRegular` and the velocity `FrozenProfile.totalVelocityField` are from
`Stability/StrainForcing.lean`; the kernel `transportedKernel` and the cutoff `χ_ode` from
`Interfaces/StrainBudget.lean`. The integrability of a function with a power bound near the
origin and another at infinity is of PDEAtlas.

`Stability/StrainRegularity.lean` uses `FrozenProfile.Spec.isStrainRegular_of_bounds` along a
split, and `Stability/StrainPairingTransport.lean` uses `IsStrainWeight` and the bound of
`∇f_*`. For 3D Euler, `EulerBlowup/Boundary/Stability/StrainForcingEstimate.lean` uses
`FrozenProfile.Spec.isStrainRegular_of_eq_zero`.

## What stays open

The pointwise bounds of `W₁ⱼ`, `∇W₁ⱼ`, `Gⱼ` and of the velocity are hypotheses here; along a
split they are proved in `Stability/StrainRegularity.lean`. The constants are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 5.6 and Appendix D.1.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter Metric PDE
open scoped Topology

set_option linter.missingDocs true

/-- The strain kernel `f_*` is `(-2)`-homogeneous, so its derivative is `(-3)`-homogeneous:
`‖D f_*(y)‖ ≤ C / ‖y‖³` off the origin. -/
theorem exists_norm_fderiv_strainKernel_le :
    ∃ C, 0 ≤ C ∧ ∀ y : ℝ^2, y ≠ 0 → ‖fderiv ℝ strainKernel y‖ ≤ C / ‖y‖ ^ 3 := by
  have hopen : IsOpen {y : ℝ^2 | y ≠ 0} := isOpen_ne
  have hc1 : ContDiffOn ℝ 1 strainKernel {y | y ≠ 0} := contDiffOn_strainKernel
  have hcont : ContinuousOn (fderiv ℝ strainKernel) {y : ℝ^2 | y ≠ 0} :=
    hc1.continuousOn_fderiv_of_isOpen hopen le_rfl
  have hS : IsCompact (sphere (0 : ℝ^2) 1) := isCompact_sphere 0 1
  obtain ⟨C₀, hC₀⟩ := hS.exists_bound_of_continuousOn (hcont.mono fun y hy ↦ by
    rintro rfl; simp at hy)
  refine ⟨max C₀ 0, le_max_right _ _, fun y hy ↦ ?_⟩
  set r := ‖y‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hy
  set u : ℝ^2 := r⁻¹ • y with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0,
    inv_mul_cancel₀ hr0.ne']
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu1; exact zero_ne_one hu1
  have hyu : r • u = y := by rw [hu, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  have hdy : DifferentiableAt ℝ strainKernel y :=
    (hc1.differentiableOn one_ne_zero y hy).differentiableAt (hopen.mem_nhds hy)
  have hdu : DifferentiableAt ℝ strainKernel u :=
    (hc1.differentiableOn one_ne_zero u hu0).differentiableAt (hopen.mem_nhds hu0)
  have h1 : HasFDerivAt (fun z ↦ strainKernel (r • z))
      ((fderiv ℝ strainKernel y).comp (r • ContinuousLinearMap.id ℝ (ℝ^2))) u := by
    have hl : HasFDerivAt (fun z : ℝ^2 ↦ r • z) (r • ContinuousLinearMap.id ℝ (ℝ^2)) u :=
      (hasFDerivAt_id u).const_smul r
    rw [← hyu] at hdy
    have := hdy.hasFDerivAt.comp u hl
    rwa [hyu] at this
  have h2 : HasFDerivAt (fun z ↦ strainKernel (r • z))
      (((r ^ 2)⁻¹ : ℝ) • fderiv ℝ strainKernel u) u := by
    have he : (fun z ↦ strainKernel (r • z)) = fun z ↦ (r ^ 2)⁻¹ * strainKernel z := by
      funext z; exact strainKernel_smul hr0.ne' z
    rw [he]
    exact hdu.hasFDerivAt.const_mul _
  have heq := h1.unique h2
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at heq
  have hn := congrArg norm heq
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr0,
    abs_of_pos (by positivity)] at hn
  have hbu : ‖fderiv ℝ strainKernel u‖ ≤ max C₀ 0 :=
    (hC₀ u (by simpa using hu1)).trans (le_max_left _ _)
  rw [le_div_iff₀ (by positivity)]
  have : ‖fderiv ℝ strainKernel y‖ * r ^ 3 = ‖fderiv ℝ strainKernel u‖ := by
    have h3 : r ^ 3 = r * r ^ 2 := by ring
    rw [h3, ← mul_assoc, mul_comm _ r, hn]
    field_simp
  rw [this]
  exact hbu



/-- The regularity of a weight `q` of the strain pairings that the integrability uses: `q` is
`C¹`, `|q| ≤ 1`, and on the quadrant its derivative is bounded and vanishes outside a ball. -/
structure IsStrainWeight (q : ℝ^2 → ℝ) : Prop where
  /-- `q` is `C¹`. -/
  contDiff : ContDiff ℝ 1 q
  /-- `|q| ≤ 1`. -/
  abs_le : ∀ y, |q y| ≤ 1
  /-- The derivative is bounded on the quadrant and vanishes there outside a ball. -/
  fderiv_le : ∃ M R, 0 ≤ M ∧ 0 ≤ R ∧ ∀ y ∈ quadrant,
    ‖fderiv ℝ q y‖ ≤ M ∧ (R < ‖y‖ → fderiv ℝ q y = 0)

/-- The constant weight `1`. -/
theorem isStrainWeight_one : IsStrainWeight (1 : ℝ^2 → ℝ) where
  contDiff := contDiff_const
  abs_le _ := by simp
  fderiv_le := ⟨0, 0, le_rfl, le_rfl, fun y _ ↦ by
    have : fderiv ℝ (1 : ℝ^2 → ℝ) y = 0 := fderiv_const_apply (1 : ℝ)
    exact ⟨by rw [this, norm_zero], fun _ ↦ this⟩⟩

private theorem smoothTransition_mem (x : ℝ) :
    0 ≤ Real.smoothTransition x ∧ Real.smoothTransition x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩

/-- The cutoff `χ_ode` is a weight of the strain pairings: it is `1` on the quadrant outside the
ball of radius `2410`. -/
theorem isStrainWeight_odeCutoff : IsStrainWeight odeCutoff := by
  have hc : ContDiff ℝ 1 odeCutoff := contDiff_strainCutoff 0
  refine ⟨hc, fun y ↦ ?_, ?_⟩
  · obtain ⟨a0, a1⟩ := smoothTransition_mem ((y 0 - odeCutoffScale 0) / odeCutoffScale 0)
    obtain ⟨b0, b1⟩ := smoothTransition_mem ((y 1 - odeCutoffScale 1) / odeCutoffScale 1)
    unfold odeCutoff
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)]
  · have hcont : Continuous (fderiv ℝ odeCutoff) := hc.continuous_fderiv one_ne_zero
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ^2) 2410).exists_bound_of_continuousOn
      hcont.continuousOn
    have hloc : ∀ y ∈ quadrant, 2410 < ‖y‖ → odeCutoff =ᶠ[𝓝 y] fun _ ↦ 1 := by
      intro y hy hyR
      have hsq : (2410 : ℝ) ^ 2 < y 0 ^ 2 + y 1 ^ 2 := by
        have h := EuclideanSpace.norm_eq y
        rw [Fin.sum_univ_two] at h
        simp only [Real.norm_eq_abs, sq_abs] at h
        have h2 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
          rw [h, Real.sq_sqrt (by positivity)]
        nlinarith [norm_nonneg y]
      have hor : 160 < y 0 ∨ 2400 < y 1 := by
        by_contra hn
        push Not at hn
        nlinarith [hy.1, hy.2]
      rcases hor with h0 | h1
      · have hopen : IsOpen {z : ℝ^2 | 160 < z 0} :=
          isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
        filter_upwards [hopen.mem_nhds h0] with z hz
        have hz' : (1 : ℝ) ≤ (z 0 - odeCutoffScale 0) / odeCutoffScale 0 := by
          rw [le_div_iff₀ (by norm_num [odeCutoffScale])]
          norm_num [odeCutoffScale]
          linarith
        unfold odeCutoff
        rw [Real.smoothTransition.one_of_one_le hz']
        ring
      · have hopen : IsOpen {z : ℝ^2 | 2400 < z 1} :=
          isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
        filter_upwards [hopen.mem_nhds h1] with z hz
        have hz' : (1 : ℝ) ≤ (z 1 - odeCutoffScale 1) / odeCutoffScale 1 := by
          rw [le_div_iff₀ (by norm_num [odeCutoffScale])]
          norm_num [odeCutoffScale]
          linarith
        unfold odeCutoff
        rw [Real.smoothTransition.one_of_one_le hz']
        ring
    refine ⟨max M 0, 2410, le_max_right _ _, by norm_num, fun y hy ↦ ?_⟩
    by_cases hyR : 2410 < ‖y‖
    · have h0 : fderiv ℝ odeCutoff y = 0 := by
        rw [(hloc y hy hyR).fderiv_eq]
        exact fderiv_const_apply _
      exact ⟨by rw [h0, norm_zero]; exact le_max_right _ _, fun _ ↦ h0⟩
    · push Not at hyR
      exact ⟨(hM y (mem_closedBall_zero_iff.2 hyR)).trans (le_max_left _ _),
        fun h ↦ absurd h (not_lt.2 hyR)⟩



/-- `r ^ (-(2 + β)) = (r²)⁻¹ r ^ (-β)` for `r > 0`. -/
private theorem rpow_neg_two_add {r β : ℝ} (hr : 0 < r) :
    r ^ (-(2 + β)) = (r ^ 2)⁻¹ * r ^ (-β) := by
  rw [neg_add, Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_two]

/-- **The kernel of the transported pairing** is `O(|y|⁻²)` on the quadrant: for a weight `q` of
the strain pairings and a field `V` with `‖V(y)‖ ≤ C_b |y|`,
`|c f_* (y·∇q) + V·∇(q f_*)| ≤ C / |y|²`. -/
theorem exists_abs_transportedKernel_le {q : ℝ^2 → ℝ} (hq : IsStrainWeight q) (c : ℝ)
    {V : ℝ^2 → ℝ^2} {Cb : ℝ} (hCb : 0 ≤ Cb) (hV : ∀ y ∈ quadrant, ‖V y‖ ≤ Cb * ‖y‖) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ quadrant, |transportedKernel c V q y| ≤ C * (‖y‖ ^ 2)⁻¹ := by
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_fderiv_strainKernel_le
  obtain ⟨M, R, hM0, hR0, hMR⟩ := hq.fderiv_le
  refine ⟨(|c| + Cb) * M * R + Cb * Cf, by positivity, fun y hy ↦ ?_⟩
  have hy0 : y ≠ 0 := ne_zero_of_mem_quadrant hy
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hk := abs_strainKernel_le hy
  have hdk : DifferentiableAt ℝ strainKernel y :=
    (contDiffOn_strainKernel (n := 1).differentiableOn one_ne_zero y hy0).differentiableAt
      (isOpen_ne.mem_nhds hy0)
  have hdq : DifferentiableAt ℝ q y := (hq.contDiff.differentiable one_ne_zero) y
  have hprod : fderiv ℝ (fun z ↦ q z * strainKernel z) y =
      q y • fderiv ℝ strainKernel y + strainKernel y • fderiv ℝ q y :=
    fderiv_fun_mul hdq hdk
  obtain ⟨hqM, hqR⟩ := hMR y hy
  have hq1 := hq.abs_le y
  -- `‖∇q(y)‖ / |y| ≤ M R / |y|²`
  have hqr : ‖fderiv ℝ q y‖ * ‖y‖ ≤ M * R * (‖y‖ ^ 2)⁻¹ * ‖y‖ ^ 2 := by
    by_cases hyR : R < ‖y‖
    · rw [hqR hyR, norm_zero, zero_mul]; positivity
    · push Not at hyR
      rw [inv_mul_cancel_right₀ (by positivity)]
      exact mul_le_mul hqM hyR hr.le hM0
  have hqr' : ‖fderiv ℝ q y‖ ≤ M * R * (‖y‖ ^ 2)⁻¹ * ‖y‖ := by
    have : ‖fderiv ℝ q y‖ * ‖y‖ ≤ (M * R * (‖y‖ ^ 2)⁻¹ * ‖y‖) * ‖y‖ := by
      calc _ ≤ M * R * (‖y‖ ^ 2)⁻¹ * ‖y‖ ^ 2 := hqr
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hr
  have hDk : ‖fderiv ℝ strainKernel y‖ ≤ Cf * (‖y‖ ^ 2)⁻¹ * ‖y‖⁻¹ := by
    have := hCf y hy0
    calc _ ≤ Cf / ‖y‖ ^ 3 := this
      _ = Cf * (‖y‖ ^ 2)⁻¹ * ‖y‖⁻¹ := by field_simp
  unfold transportedKernel advectiveDerivative
  rw [hprod]
  have h1 : |c * strainKernel y * (fderiv ℝ q y) (id y)| ≤ |c| * (‖y‖ ^ 2)⁻¹ *
      (‖fderiv ℝ q y‖ * ‖y‖) := by
    rw [abs_mul, abs_mul]
    gcongr
    exact (le_of_eq (Real.norm_eq_abs _).symm).trans ((fderiv ℝ q y).le_opNorm _)
  have h2 : |(q y • fderiv ℝ strainKernel y + strainKernel y • fderiv ℝ q y) (V y)| ≤
      (‖fderiv ℝ strainKernel y‖ + (‖y‖ ^ 2)⁻¹ * ‖fderiv ℝ q y‖) * (Cb * ‖y‖) := by
    rw [← Real.norm_eq_abs]
    refine ((ContinuousLinearMap.le_opNorm _ _)).trans (mul_le_mul ?_ (hV y hy) (norm_nonneg _)
      (by positivity))
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      calc |q y| * ‖fderiv ℝ strainKernel y‖ ≤ 1 * ‖fderiv ℝ strainKernel y‖ := by gcongr
        _ = _ := one_mul _
    · rw [norm_smul, Real.norm_eq_abs]
      gcongr
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have e1 : |c| * (‖y‖ ^ 2)⁻¹ * (‖fderiv ℝ q y‖ * ‖y‖) ≤ |c| * (‖y‖ ^ 2)⁻¹ *
      (M * R * (‖y‖ ^ 2)⁻¹ * ‖y‖ ^ 2) := by gcongr
  have e2 : (‖fderiv ℝ strainKernel y‖ + (‖y‖ ^ 2)⁻¹ * ‖fderiv ℝ q y‖) * (Cb * ‖y‖) ≤
      (Cf * (‖y‖ ^ 2)⁻¹ * ‖y‖⁻¹ + (‖y‖ ^ 2)⁻¹ * (M * R * (‖y‖ ^ 2)⁻¹ * ‖y‖)) * (Cb * ‖y‖) := by
    gcongr
  refine (add_le_add e1 e2).trans (le_of_eq ?_)
  field_simp
  ring


/-- A function continuous on the quadrant with `|f| ≤ A / |y|` near the origin and
`|f| ≤ C |y|⁻² |y|^(-β)` away from it (`β > 0`) is integrable on the quadrant. -/
theorem integrableOn_quadrant_of_le {f : ℝ^2 → ℝ} (hf : ContinuousOn f quadrant) {A C β : ℝ}
    (hβ : 0 < β) (hnear : ∀ y ∈ quadrant, ‖y‖ < 1 → |f y| ≤ A * ‖y‖⁻¹)
    (hfar : ∀ y ∈ quadrant, 1 ≤ ‖y‖ → |f y| ≤ C * ((‖y‖ ^ 2)⁻¹ * ‖y‖ ^ (-β))) :
    IntegrableOn f quadrant := by
  have hm := isOpen_quadrant.measurableSet
  refine integrableOn_of_norm_le_rpow_near_far (μ := volume) (a := 1) (b := 2 + β) (A := A)
    (C := C) hm (hf.aestronglyMeasurable hm) (by simp) (by simp) (by simp; linarith)
    (fun y hy _ hy1 ↦ ?_) (fun y hy hy1 ↦ ?_)
  · rw [Real.norm_eq_abs, Real.rpow_neg_one]; exact hnear y hy hy1
  · rw [Real.norm_eq_abs, rpow_neg_two_add (by linarith)]; exact hfar y hy hy1

/-- **The seven conditions of `IsStrainRegular` from pointwise bounds** on the quadrant: `W₁ⱼ` is
`C¹` with `|W₁ⱼ| ≤ C |y|` and `|∇W₁ⱼ| ≤ C` near the origin and `|W₁ⱼ| ≤ C |y|^(-β)`,
`|∇W₁ⱼ| ≤ C |y|^(-1-β)` away from it, the forcing `Gⱼ` is continuous with the bounds of `W₁ⱼ`, the
stream `ψ` is `C²` up to the boundary and the velocity `ū^N + U` grows at most linearly. Every
integrand is then `O(|y|⁻¹)` at the origin and `O(|y|^(-2-β))` at infinity. It turns the
hypothesis `IsStrainRegular` of the strain budgets into bounds that a solution satisfies. Proof:
`|f_*| ≤ C |y|⁻²` and `|∇f_*| ≤ C |y|⁻³`, the bound of the transported kernel, and
`integrableOn_quadrant_of_le` for each of the five integrands. -/
theorem FrozenProfile.Spec.isStrainRegular_of_bounds {P : FrozenProfile} (hP : P.Spec)
    {A : VelocityApproximation} {W₁ W W₂ R : PerturbationState} {ψ₁ ψ q : ℝ^2 → ℝ} {j : Fin 2}
    (hq : IsStrainWeight q) (hg : ContDiffOn ℝ 1 (W₁.component j.castSucc) quadrant)
    (hψ : ContDiffOn ℝ 2 ψ {z | 0 ≤ z 1}) {Cb C β : ℝ} (hβ : 0 < β) (hCb : 0 ≤ Cb)
    (hb : ∀ y ∈ quadrant, ‖P.totalVelocityField ψ y‖ ≤ Cb * ‖y‖)
    (hgn : ∀ y ∈ quadrant, ‖y‖ < 1 → |W₁.component j.castSucc y| ≤ C * ‖y‖)
    (hgf : ∀ y ∈ quadrant, 1 ≤ ‖y‖ → |W₁.component j.castSucc y| ≤ C * ‖y‖ ^ (-β))
    (hdn : ∀ y ∈ quadrant, ‖y‖ < 1 → ‖fderiv ℝ (W₁.component j.castSucc) y‖ ≤ C)
    (hdf : ∀ y ∈ quadrant, 1 ≤ ‖y‖ →
      ‖fderiv ℝ (W₁.component j.castSucc) y‖ ≤ C * (‖y‖⁻¹ * ‖y‖ ^ (-β)))
    (hGc : ContinuousOn (P.strainForcing A W₁ W W₂ R ψ₁ ψ j) quadrant)
    (hGn : ∀ y ∈ quadrant, ‖y‖ < 1 → |P.strainForcing A W₁ W W₂ R ψ₁ ψ j y| ≤ C * ‖y‖)
    (hGf : ∀ y ∈ quadrant, 1 ≤ ‖y‖ →
      |P.strainForcing A W₁ W W₂ R ψ₁ ψ j y| ≤ C * ‖y‖ ^ (-β)) :
    P.IsStrainRegular A W₁ W W₂ R ψ₁ ψ q j := by
  set g := W₁.component j.castSucc
  set b : ℝ^2 → ℝ^2 := fun z ↦ P.spatialRate • z + P.totalVelocityField ψ z
  have hm := isOpen_quadrant.measurableSet
  have hgc : ContinuousOn g quadrant := hg.continuousOn
  have hqc : Continuous q := hq.contDiff.continuous
  have hkc := continuousOn_strainKernel
  have hVc : ContinuousOn (P.totalVelocityField ψ) quadrant :=
    (P.contDiffOn_totalVelocityField hP hψ).continuousOn
  have hbc : ContinuousOn b quadrant := (continuous_const_smul _).continuousOn.add hVc
  have hbb : ∀ y ∈ quadrant, ‖b y‖ ≤ (|P.spatialRate| + Cb) * ‖y‖ := fun y hy ↦
    calc ‖b y‖ ≤ ‖P.spatialRate • y‖ + ‖P.totalVelocityField ψ y‖ := norm_add_le _ _
      _ ≤ |P.spatialRate| * ‖y‖ + Cb * ‖y‖ := by
          rw [norm_smul, Real.norm_eq_abs]; exact add_le_add le_rfl (hb y hy)
      _ = _ := by ring
  have hcb : 0 ≤ |P.spatialRate| + Cb := by positivity
  have hpos : ∀ y ∈ quadrant, 0 < ‖y‖ := fun y hy ↦ norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
  -- the pointwise bounds `|q f_* h| ≤ |h| / |y|²`
  have hqk : ∀ y ∈ quadrant, |q y * strainKernel y| ≤ (‖y‖ ^ 2)⁻¹ := fun y hy ↦ by
    rw [abs_mul]
    calc |q y| * |strainKernel y| ≤ 1 * (‖y‖ ^ 2)⁻¹ :=
          mul_le_mul (hq.abs_le y) (abs_strainKernel_le hy) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hinv : ∀ y ∈ quadrant, (‖y‖ ^ 2)⁻¹ * ‖y‖ = ‖y‖⁻¹ := fun y hy ↦ by
    have := hpos y hy; field_simp
  -- `|K h| ≤ c |h| / |y|²` gives the bounds of `h`
  have hweighted : ∀ {h : ℝ^2 → ℝ} {K : ℝ^2 → ℝ} {c : ℝ}, 0 ≤ c → ContinuousOn h quadrant →
      ContinuousOn K quadrant →
      (∀ y ∈ quadrant, |K y| ≤ c * (‖y‖ ^ 2)⁻¹) →
      (∀ y ∈ quadrant, ‖y‖ < 1 → |h y| ≤ C * ‖y‖) →
      (∀ y ∈ quadrant, 1 ≤ ‖y‖ → |h y| ≤ C * ‖y‖ ^ (-β)) →
      IntegrableOn (fun y ↦ K y * h y) quadrant := by
    intro h K c hc hhc hKc hK hn hf
    refine integrableOn_quadrant_of_le (hKc.mul hhc) (A := c * C) (C := c * C) hβ
      (fun y hy hy1 ↦ ?_) (fun y hy hy1 ↦ ?_)
    · rw [abs_mul]
      calc |K y| * |h y| ≤ c * (‖y‖ ^ 2)⁻¹ * (C * ‖y‖) :=
            mul_le_mul (hK y hy) (hn y hy hy1) (abs_nonneg _) (by positivity)
        _ = c * C * ((‖y‖ ^ 2)⁻¹ * ‖y‖) := by ring
        _ = _ := by rw [hinv y hy]
    · rw [abs_mul]
      calc |K y| * |h y| ≤ c * (‖y‖ ^ 2)⁻¹ * (C * ‖y‖ ^ (-β)) :=
            mul_le_mul (hK y hy) (hf y hy hy1) (abs_nonneg _) (by positivity)
        _ = _ := by ring
  have hqkc : ContinuousOn (fun y ↦ q y * strainKernel y) quadrant := hqc.continuousOn.mul hkc
  have hqk' : ∀ y ∈ quadrant, |q y * strainKernel y| ≤ 1 * (‖y‖ ^ 2)⁻¹ := fun y hy ↦ by
    rw [one_mul]; exact hqk y hy
  -- the kernel `K = c̄ f_* (y·∇q) + V·∇(q f_*)`
  obtain ⟨CK, hCK0, hCK⟩ := exists_abs_transportedKernel_le hq P.spatialRate hCb hb
  have hqk1 : ContDiffOn ℝ 1 (fun z ↦ q z * strainKernel z) quadrant :=
    hq.contDiff.contDiffOn.mul ((contDiffOn_strainKernel (n := 1)).mono fun y hy ↦
      ne_zero_of_mem_quadrant hy)
  have hKc : ContinuousOn (fun y ↦ transportedKernel P.spatialRate (P.totalVelocityField ψ) q y)
      quadrant := by
    unfold transportedKernel advectiveDerivative
    refine ((continuous_const.continuousOn.mul hkc).mul
      (((hq.contDiff.continuous_fderiv one_ne_zero).continuousOn).clm_apply
        continuousOn_id)).add ?_
    exact (hqk1.continuousOn_fderiv_of_isOpen isOpen_quadrant le_rfl).clm_apply hVc
  have hdgc : ContinuousOn (fun y ↦ fderiv ℝ g y) quadrant :=
    hg.continuousOn_fderiv_of_isOpen isOpen_quadrant le_rfl
  refine ⟨hg, hψ, ?_, ?_, ?_, ?_, ?_⟩
  · -- the forcing
    exact hweighted zero_le_one hGc hqkc hqk' hGn hGf
  · -- the pairing
    exact hweighted zero_le_one hgc hqkc hqk' hgn hgf
  · -- the transport
    have hc : ContinuousOn (fun y ↦ q y * strainKernel y * advectiveDerivative b g y) quadrant := by
      unfold advectiveDerivative
      exact hqkc.mul (hdgc.clm_apply hbc)
    have hadv : ∀ y ∈ quadrant, |advectiveDerivative b g y| ≤
        ‖fderiv ℝ g y‖ * ((|P.spatialRate| + Cb) * ‖y‖) := fun y hy ↦ by
      unfold advectiveDerivative
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ g y).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbb y hy)
        (norm_nonneg _))
    refine integrableOn_quadrant_of_le hc (A := (|P.spatialRate| + Cb) * C)
      (C := (|P.spatialRate| + Cb) * C) hβ (fun y hy hy1 ↦ ?_) (fun y hy hy1 ↦ ?_)
    · rw [abs_mul]
      calc |q y * strainKernel y| * |advectiveDerivative b g y| ≤
            (‖y‖ ^ 2)⁻¹ * (C * ((|P.spatialRate| + Cb) * ‖y‖)) :=
            mul_le_mul (hqk y hy) ((hadv y hy).trans (mul_le_mul_of_nonneg_right (hdn y hy hy1)
              (by positivity))) (abs_nonneg _) (by positivity)
        _ = (|P.spatialRate| + Cb) * C * ((‖y‖ ^ 2)⁻¹ * ‖y‖) := by ring
        _ = _ := by rw [hinv y hy]
    · rw [abs_mul]
      calc |q y * strainKernel y| * |advectiveDerivative b g y| ≤
            (‖y‖ ^ 2)⁻¹ * (C * (‖y‖⁻¹ * ‖y‖ ^ (-β)) * ((|P.spatialRate| + Cb) * ‖y‖)) :=
            mul_le_mul (hqk y hy) ((hadv y hy).trans (mul_le_mul_of_nonneg_right (hdf y hy hy1)
              (by positivity))) (abs_nonneg _) (by positivity)
        _ = (|P.spatialRate| + Cb) * C * ((‖y‖ ^ 2)⁻¹ * ‖y‖ ^ (-β)) * (‖y‖⁻¹ * ‖y‖) := by
            ring
        _ = _ := by rw [inv_mul_cancel₀ (hpos y hy).ne', mul_one]
  · -- the kernel
    exact hweighted hCK0 hgc hKc hCK hgn hgf
  · -- the majorant of the boundary terms
    have hc : ContinuousOn (fun y ↦ |g y| * |q y| * ‖b y‖ / ‖y‖ ^ 3) quadrant :=
      ((hgc.abs.mul hqc.continuousOn.abs).mul hbc.norm).div (continuous_norm.pow 3).continuousOn
        fun y hy ↦ pow_ne_zero 3 (hpos y hy).ne'
    have hmaj : ∀ y ∈ quadrant, |(|g y| * |q y| * ‖b y‖ / ‖y‖ ^ 3)| ≤
        (|P.spatialRate| + Cb) * (‖y‖ ^ 2)⁻¹ * |g y| := fun y hy ↦ by
      have hr := hpos y hy
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      calc |g y| * |q y| * ‖b y‖ ≤ |g y| * 1 * ((|P.spatialRate| + Cb) * ‖y‖) := by
            gcongr
            · exact hq.abs_le y
            · exact hbb y hy
        _ = (|P.spatialRate| + Cb) * (‖y‖ ^ 2)⁻¹ * |g y| * ‖y‖ ^ 3 := by field_simp
    refine integrableOn_quadrant_of_le hc (A := (|P.spatialRate| + Cb) * C)
      (C := (|P.spatialRate| + Cb) * C) hβ (fun y hy hy1 ↦ ?_) (fun y hy hy1 ↦ ?_)
    · calc _ ≤ (|P.spatialRate| + Cb) * (‖y‖ ^ 2)⁻¹ * |g y| := hmaj y hy
        _ ≤ (|P.spatialRate| + Cb) * (‖y‖ ^ 2)⁻¹ * (C * ‖y‖) := by gcongr; exact hgn y hy hy1
        _ = (|P.spatialRate| + Cb) * C * ((‖y‖ ^ 2)⁻¹ * ‖y‖) := by ring
        _ = _ := by rw [hinv y hy]
    · calc _ ≤ (|P.spatialRate| + Cb) * (‖y‖ ^ 2)⁻¹ * |g y| := hmaj y hy
        _ ≤ (|P.spatialRate| + Cb) * (‖y‖ ^ 2)⁻¹ * (C * ‖y‖ ^ (-β)) := by
            gcongr; exact hgf y hy hy1
        _ = _ := by ring

/-- **The strain pairings of an energy component vanishing beyond a radius are regular** once the
pairing of the forcing converges: if `W₁ⱼ` is `C¹` on the quadrant and vanishes there beyond `r`,
inside `r` it obeys `|W₁ⱼ| ≤ C |y|` and `|∇W₁ⱼ| ≤ C` and the velocity obeys `|ū^N + U| ≤ C_b |y|`,
and the stream `ψ` is `C²` up to the wall, then the integrands of the pairing, of the transport,
of the kernel `div(b q f_*) W₁ⱼ` and of the majorant are `O(|y|⁻¹)` inside `r` and vanish beyond,
so they are integrable on the quadrant. The velocity enters only inside `r`, where `W₁ⱼ` lives. -/
theorem FrozenProfile.Spec.isStrainRegular_of_eq_zero {P : FrozenProfile} (hP : P.Spec)
    {A : VelocityApproximation} {W₁ W W₂ R : PerturbationState}
    {ψ₁ ψ q : ℝ^2 → ℝ} {j : Fin 2} (hq : IsStrainWeight q)
    (hg : ContDiffOn ℝ 1 (W₁.component j.castSucc) quadrant)
    (hψ : ContDiffOn ℝ 2 ψ {z | 0 ≤ z 1}) {r Cb C : ℝ} (hCb : 0 ≤ Cb) (hC : 0 ≤ C)
    (hb : ∀ y ∈ quadrant, ‖y‖ ≤ r → ‖P.totalVelocityField ψ y‖ ≤ Cb * ‖y‖)
    (hgn : ∀ y ∈ quadrant, ‖y‖ ≤ r → |W₁.component j.castSucc y| ≤ C * ‖y‖)
    (hdn : ∀ y ∈ quadrant, ‖y‖ ≤ r → ‖fderiv ℝ (W₁.component j.castSucc) y‖ ≤ C)
    (hg0 : ∀ y ∈ quadrant, r < ‖y‖ → W₁.component j.castSucc y = 0)
    (hF : IntegrableOn (fun y ↦ q y * strainKernel y * P.strainForcing A W₁ W W₂ R ψ₁ ψ j y)
      quadrant) :
    P.IsStrainRegular A W₁ W W₂ R ψ₁ ψ q j := by
  set g := W₁.component j.castSucc with hgdef
  set V := P.totalVelocityField ψ with hVdef
  set b : ℝ^2 → ℝ^2 := fun z ↦ P.spatialRate • z + V z with hbdef
  set c := |P.spatialRate| + Cb with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hm := isOpen_quadrant.measurableSet
  have hpos : ∀ y ∈ quadrant, 0 < ‖y‖ := fun y hy ↦ norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
  have hqc : Continuous q := hq.contDiff.continuous
  have hkc := continuousOn_strainKernel
  have hgc : ContinuousOn g quadrant := hg.continuousOn
  have hVc : ContinuousOn V quadrant := (P.contDiffOn_totalVelocityField hP hψ).continuousOn
  have hbc : ContinuousOn b quadrant := (continuous_const_smul _).continuousOn.add hVc
  have hdgc : ContinuousOn (fun y ↦ fderiv ℝ g y) quadrant :=
    hg.continuousOn_fderiv_of_isOpen isOpen_quadrant le_rfl
  have hqkc : ContinuousOn (fun y ↦ q y * strainKernel y) quadrant := hqc.continuousOn.mul hkc
  have hqk : ∀ y ∈ quadrant, |q y * strainKernel y| ≤ (‖y‖ ^ 2)⁻¹ := fun y hy ↦ by
    rw [abs_mul]
    calc |q y| * |strainKernel y| ≤ 1 * (‖y‖ ^ 2)⁻¹ :=
          mul_le_mul (hq.abs_le y) (abs_strainKernel_le hy) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hinv : ∀ y ∈ quadrant, (‖y‖ ^ 2)⁻¹ * ‖y‖ = ‖y‖⁻¹ := fun y hy ↦ by
    have := hpos y hy; field_simp
  -- the derivative of `W₁ⱼ` vanishes beyond `r`
  have hd0 : ∀ y ∈ quadrant, r < ‖y‖ → fderiv ℝ g y = 0 := by
    intro y hy hyr
    have hopen : IsOpen (quadrant ∩ {z : ℝ^2 | r < ‖z‖}) :=
      isOpen_quadrant.inter (isOpen_lt continuous_const continuous_norm)
    have hev : g =ᶠ[𝓝 y] fun _ ↦ 0 :=
      Filter.mem_of_superset (hopen.mem_nhds ⟨hy, hyr⟩) fun z hz ↦ hg0 z hz.1 hz.2
    rw [hev.fderiv_eq]
    exact fderiv_const_apply _
  have hbb : ∀ y ∈ quadrant, ‖y‖ ≤ r → ‖b y‖ ≤ c * ‖y‖ := fun y hy hyr ↦
    calc ‖b y‖ ≤ ‖P.spatialRate • y‖ + ‖V y‖ := norm_add_le _ _
      _ ≤ |P.spatialRate| * ‖y‖ + Cb * ‖y‖ := by
          rw [norm_smul, Real.norm_eq_abs]; exact add_le_add le_rfl (hb y hy hyr)
      _ = _ := by rw [hcdef]; ring
  -- a function `O(|y|⁻¹)` inside `r` and zero beyond is integrable on the quadrant
  have hdom : ∀ {f : ℝ^2 → ℝ} {K : ℝ}, 0 ≤ K → ContinuousOn f quadrant →
      (∀ y ∈ quadrant, ‖y‖ ≤ r → |f y| ≤ K * ‖y‖⁻¹) → (∀ y ∈ quadrant, r < ‖y‖ → f y = 0) →
      IntegrableOn f quadrant := by
    intro f K hK hf hle h0
    refine Integrable.mono' ((integrableOn_indicator_ball_inv_norm (r + 1)).const_mul K)
      (hf.aestronglyMeasurable hm) ((ae_restrict_iff' hm).2 (Eventually.of_forall fun y hy ↦ ?_))
    rw [Real.norm_eq_abs]
    rcases le_or_gt ‖y‖ r with hyr | hyr
    · rw [indicator_of_mem (mem_ball_zero_iff.2 (by linarith))]
      exact hle y hy hyr
    · rw [h0 y hy hyr, abs_zero]
      exact mul_nonneg hK (indicator_nonneg (fun _ _ ↦ inv_nonneg.2 (norm_nonneg _)) _)
  refine ⟨hg, hψ, hF, ?_, ?_, ?_, ?_⟩
  · -- the pairing
    refine hdom hC (hqkc.mul hgc) (fun y hy hyr ↦ ?_) fun y hy hyr ↦ by
      change q y * strainKernel y * g y = 0
      rw [hg0 y hy hyr, mul_zero]
    rw [abs_mul]
    calc |q y * strainKernel y| * |g y| ≤ (‖y‖ ^ 2)⁻¹ * (C * ‖y‖) :=
          mul_le_mul (hqk y hy) (hgn y hy hyr) (abs_nonneg _) (by positivity)
      _ = C * ((‖y‖ ^ 2)⁻¹ * ‖y‖) := by ring
      _ = _ := by rw [hinv y hy]
  · -- the transport
    have hcont : ContinuousOn (fun y ↦ q y * strainKernel y * advectiveDerivative b g y)
        quadrant := by
      unfold advectiveDerivative
      exact hqkc.mul (hdgc.clm_apply hbc)
    refine hdom (mul_nonneg hC hc0) hcont (fun y hy hyr ↦ ?_) fun y hy hyr ↦ by
      change q y * strainKernel y * advectiveDerivative b g y = 0
      unfold advectiveDerivative
      rw [hd0 y hy hyr]
      simp
    have hadv : |advectiveDerivative b g y| ≤ C * (c * ‖y‖) := by
      unfold advectiveDerivative
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ g y).le_opNorm _).trans (mul_le_mul (hdn y hy hyr) (hbb y hy hyr)
        (norm_nonneg _) hC)
    rw [abs_mul]
    calc |q y * strainKernel y| * |advectiveDerivative b g y| ≤
          (‖y‖ ^ 2)⁻¹ * (C * (c * ‖y‖)) :=
          mul_le_mul (hqk y hy) hadv (abs_nonneg _) (by positivity)
      _ = C * c * ((‖y‖ ^ 2)⁻¹ * ‖y‖) := by ring
      _ = _ := by rw [hinv y hy]
  · -- the kernel, through the field equal to `V` inside `r` and to `0` beyond
    set V' : ℝ^2 → ℝ^2 := fun z ↦ if ‖z‖ ≤ r then V z else 0 with hV'def
    have hV' : ∀ y ∈ quadrant, ‖V' y‖ ≤ Cb * ‖y‖ := fun y hy ↦ by
      by_cases hyr : ‖y‖ ≤ r
      · simp only [hV'def, hyr, ↓reduceIte]; exact hb y hy hyr
      · simp only [hV'def, hyr, ↓reduceIte, norm_zero]; positivity
    obtain ⟨CK, hCK0, hCK⟩ := exists_abs_transportedKernel_le hq P.spatialRate hCb hV'
    have hqk1 : ContDiffOn ℝ 1 (fun z ↦ q z * strainKernel z) quadrant :=
      hq.contDiff.contDiffOn.mul ((contDiffOn_strainKernel (n := 1)).mono fun y hy ↦
        ne_zero_of_mem_quadrant hy)
    have hKc : ContinuousOn (fun y ↦ transportedKernel P.spatialRate V q y) quadrant := by
      unfold transportedKernel advectiveDerivative
      refine ((continuous_const.continuousOn.mul hkc).mul
        (((hq.contDiff.continuous_fderiv one_ne_zero).continuousOn).clm_apply
          continuousOn_id)).add ?_
      exact (hqk1.continuousOn_fderiv_of_isOpen isOpen_quadrant le_rfl).clm_apply hVc
    refine hdom (mul_nonneg hCK0 hC) (hKc.mul hgc) (fun y hy hyr ↦ ?_) fun y hy hyr ↦ by
      change transportedKernel P.spatialRate V q y * g y = 0
      rw [hg0 y hy hyr, mul_zero]
    have e : transportedKernel P.spatialRate V q y = transportedKernel P.spatialRate V' q y := by
      simp only [transportedKernel, advectiveDerivative, hV'def, hyr, ↓reduceIte]
    rw [abs_mul, e]
    calc |transportedKernel P.spatialRate V' q y| * |g y| ≤ CK * (‖y‖ ^ 2)⁻¹ * (C * ‖y‖) :=
          mul_le_mul (hCK y hy) (hgn y hy hyr) (abs_nonneg _) (by positivity)
      _ = CK * C * ((‖y‖ ^ 2)⁻¹ * ‖y‖) := by ring
      _ = _ := by rw [hinv y hy]
  · -- the majorant of the boundary terms
    have hcont : ContinuousOn (fun y ↦ |g y| * |q y| * ‖b y‖ / ‖y‖ ^ 3) quadrant :=
      ((hgc.abs.mul hqc.continuousOn.abs).mul hbc.norm).div (continuous_norm.pow 3).continuousOn
        fun y hy ↦ pow_ne_zero 3 (hpos y hy).ne'
    refine hdom (mul_nonneg hC hc0) hcont (fun y hy hyr ↦ ?_) fun y hy hyr ↦ by
      change |g y| * |q y| * ‖b y‖ / ‖y‖ ^ 3 = 0
      rw [hg0 y hy hyr]
      simp
    have hr := hpos y hy
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    calc |g y| * |q y| * ‖b y‖ ≤ (C * ‖y‖) * 1 * (c * ‖y‖) := by
          gcongr
          · exact hgn y hy hyr
          · exact hq.abs_le y
          · exact hbb y hy hyr
      _ = C * c * ‖y‖⁻¹ * ‖y‖ ^ 3 := by field_simp

end Boussinesq.BoundaryBlowup
