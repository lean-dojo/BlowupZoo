/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.SplitState
public import BoussinesqBlowup.Boundary.Blowup.InitialData
public import BoussinesqBlowup.Boundary.Blowup.EnergyBound
public import BoussinesqBlowup.Boundary.FiniteRank.RangeJets
public import BoussinesqBlowup.Boundary.Stability.PoissonError
public import BoussinesqBlowup.Boundary.FiniteRank.NearField
import PDE.FDeriv.PartialDeriv.WithinVanishing
import PDE.Fluid.Incompressible.HalfPlane.VelocityBoundary

/-!
# Continuity in time of the velocity functionals

## Motivation

The split `W = W₁ + Ŵ₂` exists when the coefficients of the modes are continuous in time. The
coefficients of the velocity modes are linear functionals that are bounded only by an energy,
and the vorticity of the perturbation has infinite energy in general. Are they continuous in
time along a solution all the same? This module proves it (step 2 of the outline, the
finite-rank split: a hypothesis of the existence of the split; question `bb-steps`).

## The idea

The coefficients `aᵢ(ω₁)` of the velocity modes in the split (4.19) are values of the linear
functionals of the velocity approximation, which the hypotheses control only through
`|aᵢ(ω)| ≤ cᵢ E₃(ω, 0, 0)` (Part I (4.65)) for odd `ω` with finite energy. The vorticity `ω(t)` of
the perturbation has infinite energy in general (its mixed derivative at the origin need not
vanish), so the continuity of `t ↦ aᵢ(ω(t))` along a solution is not immediate. This module
proves it for an admissible history: the difference `ω(s) - ω(t)` of two slices vanishes with
its first derivatives and its second derivatives at the origin except the mixed one
`c(s) = ∂ₓ∂ᵧ(ω(s) - ω(t))(0)` (oddness, the axis and the constant trace `ω_x(0)`), so
`ω(s) - ω(t) - c(s) x y χ_NF` is a small jet in the sense of `IsSmallJet` with a bound that tends
to zero as `s → t` (the spatial derivatives up to order three are continuous in time and the
supports are bounded on the horizon), its energy tends to zero (`energy₄_le_of_isSmallState`),
and `aᵢ(ω(s)) - aᵢ(ω(t)) = c(s) aᵢ(x y χ_NF) + aᵢ(small jet)`.

## Main results

* `IsTangentiallyOdd.partialDeriv_one_eq_zero`, `IsTangentiallyOdd.partialDeriv_one_one_eq_zero`,
  `IsTangentiallyOdd.partialDeriv_zero_zero_eq_zero`: the jets of odd functions at the origin
  (all odd functions with the stated regularity).
* `IsTangentiallyOdd.abs_partialDeriv_partialDeriv_le`: a bound on the quadrant of the second
  derivatives of an odd `C²` function holds on the open upper half-plane (all such functions).
* `VelocityCertificates.exists_abs_functional_le`: the velocity functionals are Lipschitz for the
  `C³` norm on a ball, on odd functions with `∂ₓf(0) = 0` of bounded support (all velocity
  approximations with the hypothesis `VelocityCertificates`; the constant is not computed).
* `IsAdmissibleHistory.continuousOn_functional`: the continuity of the velocity functionals of
  the perturbation on every horizon, the hypothesis `hvel` of
  `admitsSplitOn_perturbation_of_jets` (all admissible histories, with the bundle).

## Relations

The bound of the functionals by the energy is the field `functional_le` of
`VelocityCertificates` (`Interfaces/Certificates.lean`). The small jets and the bound of their
energy are from `Blowup/EnergyBound.lean`, the jet of `x y χ_NF` from `FiniteRank/RangeJets.lean`,
and the regularity, the symmetry and the supports of the slices from `Stability/SplitState.lean`.

`Stability/FiniteRankStability.lean` uses `IsAdmissibleHistory.continuousOn_functional` for the
split on every horizon and for the global split (with `admitsSplitOn_perturbation_of_jets` of
`FiniteRank/NearField.lean`). The lemmas on odd functions are used by
`Stability/SolutionTransport.lean` and by modules of `EulerBlowup/Boundary/Stability/`, and
`EulerBlowup/Boundary/Stability/ScaleContinuity.lean` uses
`VelocityCertificates.exists_abs_functional_le`.

## What stays open

The bound of the functionals by the energy is a hypothesis (`VelocityEstimates.velocity`). The
continuity is qualitative: no modulus is computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (4.19), (4.65).
-/

@[expose] public noncomputable section

open PDE (contDiff_partialDeriv_of_succ norm_iteratedPartialDeriv_le_norm_iteratedFDeriv
  partialDeriv_const partialDeriv_partialDeriv_comm partialDeriv_sub)

open PDE (partialDeriv_const_smul)

open IncompressibleFlow (uniqueDiffOn_closedUpper)
namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter PDE.Common
open HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

/-! ### Jets of odd functions at the origin -/

namespace IsTangentiallyOdd

variable {f : ℝ^2 → ℝ}

/-- An odd function differentiable at the origin has `∂ᵧf(0) = 0`: it vanishes on the vertical
half-axis. -/
theorem partialDeriv_one_eq_zero (hf : IsTangentiallyOdd f) {p : ℝ^2} (hp0 : p 0 = 0)
    (hp1 : 0 ≤ p 1) (hd : DifferentiableAt ℝ f p) : (∂[1] f) p = 0 := by
  have hray : ∀ τ : ℝ, 0 ≤ τ →
      p + τ • EuclideanSpace.single 1 (1 : ℝ) ∈ (univ : Set (ℝ^2)) ∧
        f (p + τ • EuclideanSpace.single 1 (1 : ℝ)) = 0 := fun τ hτ ↦
    ⟨mem_univ _, hf.apply_eq_zero (by simp [hp0]) (by simp; linarith)⟩
  have h := PDE.fderivWithin_apply_eq_zero_of_ray hray hd.differentiableWithinAt
  rw [fderivWithin_univ] at h
  exact h

/-- A `C²` odd function has `∂ᵧ²f(0) = 0`: `∂ᵧf` vanishes on the vertical half-axis. -/
theorem partialDeriv_one_one_eq_zero (hf : IsTangentiallyOdd f) (hf2 : ContDiff ℝ 2 f) :
    (∂[1] (fun y ↦ (∂[1] f) y)) 0 = 0 := by
  have hd1 : ∀ y, DifferentiableAt ℝ f y := fun y ↦ (hf2.differentiable (by norm_num)) y
  have hray : ∀ τ : ℝ, 0 ≤ τ →
      (0 : ℝ^2) + τ • EuclideanSpace.single 1 (1 : ℝ) ∈ (univ : Set (ℝ^2)) ∧
        (∂[1] f) ((0 : ℝ^2) + τ • EuclideanSpace.single 1 (1 : ℝ)) = 0 := fun τ hτ ↦
    ⟨mem_univ _, hf.partialDeriv_one_eq_zero (by simp) (by simp; linarith) (hd1 _)⟩
  have hg : ContDiff ℝ 1 (∂[1] f) := hf2.partialDeriv 1
  have hd : DifferentiableAt ℝ (∂[1] f) 0 := (hg.differentiable (by norm_num)) 0
  have h := PDE.fderivWithin_apply_eq_zero_of_ray hray hd.differentiableWithinAt
  rw [fderivWithin_univ] at h
  exact h

/-- A `C²` odd function has `∂ₓ²f(0) = 0`: `∂ₓf` is even. -/
theorem partialDeriv_zero_zero_eq_zero (hf : IsTangentiallyOdd f) (hf2 : ContDiff ℝ 2 f) :
    (∂[0] (fun y ↦ (∂[0] f) y)) 0 = 0 := by
  set H : Set (ℝ^2) := {x | 0 ≤ x 1} with hH
  have hs : ∀ y ∈ H, coordinateReflection 0 y ∈ H := fun y hy ↦ by
    change 0 ≤ coordinateReflection 0 y 1
    rw [coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide)]
    exact hy
  have hu : UniqueDiffOn ℝ H := uniqueDiffOn_closedUpper
  have hd1 : ∀ y, DifferentiableAt ℝ f y := fun y ↦ (hf2.differentiable (by norm_num)) y
  have hg : ContDiff ℝ 1 (∂[0] f) := hf2.partialDeriv 0
  have hd2 : ∀ y, DifferentiableAt ℝ (∂[0] f) y := fun y ↦ (hg.differentiable (by norm_num)) y
  -- `∂ₓf` is even on the closed upper half-plane
  have heven : ∀ y ∈ H, (∂[0] f) (coordinateReflection 0 y) = (∂[0] f) y := by
    intro y hy
    have h := PDE.partialDerivWithin_coordinateReflection_of_odd hs (f := f) (hf · ·) hy (hu y hy)
      (hd1 _).differentiableWithinAt 0
    rw [(hd1 y).partialDerivWithin_eq 0 (hu y hy),
      (hd1 _).partialDerivWithin_eq 0 (hu _ (hs y hy))] at h
    simp only [ite_true] at h
    linarith
  have h0 : (0 : ℝ^2) ∈ H := by simp [hH]
  have h := PDE.partialDerivWithin_coordinateReflection_of_even hs heven h0 (hu 0 h0)
    (hd2 _).differentiableWithinAt 0
  have hR0 : coordinateReflection 0 (0 : ℝ^2) = 0 :=
    (coordinateReflection_eq_self_iff 0 0).2 (by simp [coordinateHyperplane])
  rw [hR0, (hd2 0).partialDerivWithin_eq 0 (hu 0 h0)] at h
  simp only [ite_true] at h
  linarith

/-- **A bound on the quadrant of the second derivatives of an odd `C²` function** holds on the
open upper half-plane: by the parity of the second derivatives off the vertical axis and by
continuity on it. -/
theorem abs_partialDeriv_partialDeriv_le (hodd : IsTangentiallyOdd f) (hf : ContDiff ℝ 2 f)
    {K : ℝ} (hK : ∀ x ∈ quadrant, ∀ i k : Fin 2, |(∂[i] (fun y ↦ (∂[k] f) y)) x| ≤ K) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) (i k : Fin 2) : |(∂[i] (fun y ↦ (∂[k] f) y)) x| ≤ K := by
  have hσ : ∀ y ∈ upperHalfPlane, coordinateReflection 0 y ∈ upperHalfPlane :=
    fun y hy ↦ Boussinesq.coordinateReflection_mem_upperHalfPlane hy
  have hpar : IsReflectionEigenfunctionOn upperHalfPlane 0 (-1) f := fun y hy ↦ by
    rw [hodd y (le_of_lt (show 0 < y 1 from hy))]; ring
  have hstep : ∀ (g : ℝ^2 → ℝ) (ε : ℝ), |ε| = 1 → IsReflectionEigenfunctionOn upperHalfPlane 0 ε g →
      Differentiable ℝ g → ∀ j : Fin 2, ∃ ε' : ℝ, |ε'| = 1 ∧
        IsReflectionEigenfunctionOn upperHalfPlane 0 ε' (∂[j] g) := by
    intro g ε hε hg hd j
    by_cases hj : j = 0
    · subst hj
      exact ⟨-ε, by rw [abs_neg, hε], hg.partialDeriv_same isOpen_upperHalfPlane hσ
        hd.differentiableOn⟩
    · exact ⟨ε, hε, hg.partialDeriv_of_ne isOpen_upperHalfPlane hσ hd.differentiableOn hj⟩
  obtain ⟨ε₁, hε₁, h₁⟩ := hstep f (-1) (by norm_num) hpar (hf.differentiable (by norm_num)) k
  have hk : ContDiff ℝ 1 (fun y ↦ (∂[k] f) y) := contDiff_partialDeriv_of_succ hf
  obtain ⟨ε₂, hε₂, h₂⟩ := hstep _ ε₁ hε₁ h₁ (hk.differentiable (by norm_num)) i
  have hc : Continuous fun y ↦ |(∂[i] (fun y ↦ (∂[k] f) y)) y| :=
    (contDiff_partialDeriv_of_succ (m := 0) hk).continuous.abs
  rcases lt_or_ge (x 0) 0 with hx0 | hx0
  · have hq : coordinateReflection 0 x ∈ quadrant := by
      refine ⟨?_, ?_⟩
      · rw [coordinateReflection_apply_same]; linarith
      · rw [coordinateReflection_apply_of_ne 0 1 (by decide)]; exact hx
    have h1 := hK _ hq i k
    rwa [show (∂[i] (fun y ↦ (∂[k] f) y)) (coordinateReflection 0 x) =
      ε₂ * (∂[i] (fun y ↦ (∂[k] f) y)) x from h₂ x hx, abs_mul, hε₂, one_mul] at h1
  · have ht : Tendsto (fun s : ℝ ↦ |(∂[i] (fun y ↦ (∂[k] f) y))
        (x + s • EuclideanSpace.single 0 1)|) (𝓝[>] 0)
        (𝓝 |(∂[i] (fun y ↦ (∂[k] f) y)) x|) := by
      have hl : Continuous fun s : ℝ ↦ x + s • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
        fun_prop
      have h0 := ((hc.comp hl).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Function.comp_def] using h0
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    refine hK _ ⟨?_, ?_⟩ i k
    · simpa using add_pos_of_nonneg_of_pos hx0 hs
    · simpa using (show 0 < x 1 from hx)

end IsTangentiallyOdd

/-! ### The mixed corrector `x y χ_NF` -/

/-- The corrector `x y χ_NF` of the mixed jet: the range of the second nonlinear mode. -/
private abbrev mixedCorrector : ℝ^2 → ℝ := (nonlinearRange 1).eta

private theorem mixedCorrector_apply (x : ℝ^2) :
    mixedCorrector x = x 0 * x 1 * nonlinearCutoff x := rfl

private theorem contDiff_mixedCorrector : ContDiff ℝ (⊤ : ℕ∞) mixedCorrector := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ^2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ^2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  exact (h0.mul h1).mul contDiff_nonlinearCutoff

private theorem isTangentiallyOdd_mixedCorrector : IsTangentiallyOdd mixedCorrector := by
  intro x _
  simp only [mixedCorrector_apply, nonlinearCutoff, coordinateReflection_apply_same,
    coordinateReflection_apply_of_ne (0 : Fin 2) 1 (by decide), nearCutoff_neg]
  ring

private theorem mixedCorrector_eq_zero {x : ℝ^2} (hx : 20 ≤ ‖x‖) : mixedCorrector x = 0 := by
  have hcut : nonlinearCutoff x = 0 := by
    have hn : ‖x‖ ≤ |x 0| + |x 1| := by
      have h := EuclideanSpace.norm_eq x
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
      rw [h, Real.sqrt_le_left (by positivity)]
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1)]
    have h10 : (nonlinearCutoffScale 1 : ℝ) = 10 := by norm_num [nonlinearCutoffScale]
    rcases le_or_gt 10 |x 0| with h0 | h0
    · simp only [nonlinearCutoff]
      rw [nearCutoff_eq_zero (by rw [h10]; norm_num) (by rw [h10]; exact h0), zero_mul]
    · simp only [nonlinearCutoff]
      rw [nearCutoff_eq_zero (t := x 1) (by rw [h10]; norm_num) (by rw [h10]; linarith),
        mul_zero]
  rw [mixedCorrector_apply, hcut, mul_zero]

private theorem mixedCorrector_jets :
    mixedCorrector 0 = 0 ∧ (∂[0] mixedCorrector) 0 = 0 ∧
      (∂[0] (fun y ↦ (∂[1] mixedCorrector) y)) 0 = 1 := by
  refine ⟨by simp [mixedCorrector_apply], ?_, ?_⟩
  · have hray : ∀ τ : ℝ, 0 ≤ τ →
        (0 : ℝ^2) + τ • EuclideanSpace.single 0 (1 : ℝ) ∈ (univ : Set (ℝ^2)) ∧
          mixedCorrector ((0 : ℝ^2) + τ • EuclideanSpace.single 0 (1 : ℝ)) = 0 := fun τ _ ↦
      ⟨mem_univ _, by simp [mixedCorrector_apply]⟩
    have h := PDE.fderivWithin_apply_eq_zero_of_ray hray
      ((contDiff_mixedCorrector.differentiable (by simp)) 0).differentiableWithinAt
    rw [fderivWithin_univ] at h
    exact h
  · exact (nonlinearRange_jets 1).2.1

/-! ### The functionals are Lipschitz on odd jets -/

/-- The weighted far-field bound on the corrected function `g = f - c q` of
`VelocityCertificates.exists_abs_functional_le`, from the bounds on the ball and the support. -/
private theorem exists_abs_functional_le_aux_far {f g : ℝ^2 → ℝ} {c η ρ Q0 Q1 : ℝ}
    (hη : 0 ≤ η) (hf : ContDiff ℝ 3 f) (hc : |c| ≤ η)
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → f x = 0)
    (hbd0 : ∀ y ∈ Metric.closedBall (0 : ℝ^2) (max ρ 20), ‖f y‖ ≤ η)
    (hbd1 : ∀ y ∈ Metric.closedBall (0 : ℝ^2) (max ρ 20), ‖iteratedFDeriv ℝ 1 f y‖ ≤ η)
    (hQ0' : ∀ y ∈ Metric.closedBall (0 : ℝ^2) (max ρ 20), |mixedCorrector y| ≤ max Q0 0)
    (hQ1' : ∀ y ∈ Metric.closedBall (0 : ℝ^2) (max ρ 20),
      ‖fderiv ℝ mixedCorrector y‖ ≤ max Q1 0)
    (hg_def : g = fun y ↦ f y - c * mixedCorrector y) :
    ∀ x ∈ upperHalfPlane, 1 ≤ ‖x‖ → jetWeight (1 / 4) x * (|g x| + ‖x‖ * ‖fderiv ℝ g x‖) ≤
      η * (2 * max ρ 20 ^ (1 / 4 : ℝ) * ((1 + max Q0 0) + max ρ 20 * (1 + max Q1 0))) := by
  set R₀ := max ρ 20 with hR₀
  have hR₀20 : (20 : ℝ) ≤ R₀ := le_max_right _ _
  set q := mixedCorrector
  have hq3 : ContDiff ℝ 3 q := contDiff_mixedCorrector.of_le (by simp)
  set Q0' := max Q0 0
  set Q1' := max Q1 0
  have hd1 : ∀ y, DifferentiableAt ℝ f y := fun y ↦ (hf.differentiable (by norm_num)) y
  have hqd : ∀ y, DifferentiableAt ℝ q y := fun y ↦ (hq3.differentiable (by norm_num)) y
  set e' : ℝ := η * (2 * R₀ ^ (1 / 4 : ℝ) * ((1 + Q0') + R₀ * (1 + Q1'))) with he'_def
  have he' : 0 ≤ e' := by positivity
  intro x hx hx1
  rcases le_or_gt ‖x‖ R₀ with hxR | hxR
  · have hxB : x ∈ Metric.closedBall (0 : ℝ^2) R₀ := by simpa using hxR
    have hw : jetWeight (1 / 4) x ≤ 2 * R₀ ^ (1 / 4 : ℝ) :=
      (jetWeight_le_of_one_le (by norm_num) hx1).trans (by
        gcongr)
    have hgx : |g x| ≤ η * (1 + Q0') := by
      calc |g x| ≤ |f x| + |c| * |q x| := by
            simp only [hg_def]
            refine (abs_sub _ _).trans ?_
            rw [abs_mul]
        _ ≤ η + η * Q0' := by
            gcongr
            · exact (Real.norm_eq_abs _).symm.le.trans (hbd0 x hxB)
            · exact hQ0' x hxB
        _ = η * (1 + Q0') := by ring
    have hfd : fderiv ℝ g x = fderiv ℝ f x - c • fderiv ℝ q x := by
      rw [hg_def, fderiv_fun_sub (hd1 x) ((hqd x).const_mul c), fderiv_const_mul (hqd x) c]
    have hgdx : ‖fderiv ℝ g x‖ ≤ η * (1 + Q1') := by
      rw [hfd]
      calc ‖fderiv ℝ f x - c • fderiv ℝ q x‖ ≤ ‖fderiv ℝ f x‖ + |c| * ‖fderiv ℝ q x‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ η + η * Q1' := by
            gcongr
            · rw [← norm_iteratedFDeriv_one]; exact hbd1 x hxB
            · exact hQ1' x hxB
        _ = η * (1 + Q1') := by ring
    have hw0 : 0 ≤ jetWeight (1 / 4) x := (jetWeight_pos _ (by linarith)).le
    calc jetWeight (1 / 4) x * (|g x| + ‖x‖ * ‖fderiv ℝ g x‖)
        ≤ (2 * R₀ ^ (1 / 4 : ℝ)) * (η * (1 + Q0') + R₀ * (η * (1 + Q1'))) := by
          gcongr
    _ = e' := by rw [he'_def]; ring
  · have hU : ∀ᶠ y in 𝓝 x, g y = 0 := by
      filter_upwards [isOpen_upperHalfPlane.mem_nhds hx,
        (isOpen_lt continuous_const continuous_norm).mem_nhds hxR] with y hy hyR
      have hy0 : f y = 0 := hsupp y (le_of_lt (show 0 < y 1 from hy))
        (lt_of_le_of_lt (le_max_left _ _) hyR)
      have hyq : q y = 0 := mixedCorrector_eq_zero (by linarith [hR₀20])
      simp only [hg_def, hy0, hyq, mul_zero, sub_zero]
    have hgx : g x = 0 := hU.self_of_nhds
    have hfx : fderiv ℝ g x = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq (hU : g =ᶠ[𝓝 x] fun _ ↦ 0)]
      exact fderiv_const_apply 0
    rw [hgx, hfx, abs_zero, norm_zero, mul_zero, add_zero, mul_zero]
    exact he'

/-- **The velocity functionals are Lipschitz for the `C³` norm on a ball** on odd functions with
`∂ₓf(0) = 0` vanishing outside the ball of radius `ρ`: there is `K` with `|aᵢ(f)| ≤ K η` when `f`
and its derivatives up to order three are at most `η` on the ball of radius `max ρ 20`. -/
theorem VelocityCertificates.exists_abs_functional_le {A : VelocityApproximation}
    {v : VelocityBudget A} (hV : VelocityCertificates A v) (i : Fin A.rank)
    (hb : 0 ≤ v.functional i) (ρ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ^2 → ℝ) (η : ℝ), 0 ≤ η → ContDiff ℝ 3 f → IsTangentiallyOdd f →
      (∂[0] f) 0 = 0 → (∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → f x = 0) →
      (∀ y ∈ Metric.closedBall (0 : ℝ^2) (max ρ 20), ‖f y‖ ≤ η ∧
        ‖iteratedFDeriv ℝ 1 f y‖ ≤ η ∧ ‖iteratedFDeriv ℝ 2 f y‖ ≤ η ∧
        ‖iteratedFDeriv ℝ 3 f y‖ ≤ η) →
      |A.functional i f| ≤ K * η := by
  set R₀ := max ρ 20 with hR₀
  have hR₀20 : (20 : ℝ) ≤ R₀ := le_max_right _ _
  have hR₀1 : (1 : ℝ) ≤ R₀ := by linarith
  set q := mixedCorrector
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := contDiff_mixedCorrector
  have hq3 : ContDiff ℝ 3 q := hq.of_le (by simp)
  -- bounds of the corrector on the ball
  have hK := isCompact_closedBall (0 : ℝ^2) R₀
  obtain ⟨Q0, hQ0⟩ := hK.exists_bound_of_continuousOn hq3.continuous.continuousOn
  obtain ⟨Q1, hQ1⟩ := hK.exists_bound_of_continuousOn
    ((hq.continuous_fderiv (by simp)).continuousOn)
  obtain ⟨Q3, hQ3⟩ := hK.exists_bound_of_continuousOn
    ((hq.continuous_iteratedFDeriv (m := 3) (by simp)).continuousOn)
  set Q0' := max Q0 0
  set Q1' := max Q1 0
  set Q3' := max Q3 0
  set EC := max energyConstant 0
  set κ : ℝ := 32 * (1 + Q3') + 2 * R₀ ^ (1 / 4 : ℝ) * ((1 + Q0') + R₀ * (1 + Q1'))
  refine ⟨|A.functional i q| + v.functional i * (EC * κ), by positivity, ?_⟩
  intro f η hη hf hodd hf0 hsupp hbd
  have hd1 : ∀ y, DifferentiableAt ℝ f y := fun y ↦ (hf.differentiable (by norm_num)) y
  have hqd : ∀ y, DifferentiableAt ℝ q y := fun y ↦ (hq3.differentiable (by norm_num)) y
  have hq0 : q 0 = 0 := mixedCorrector_jets.1
  have hq0' : (∂[0] q) 0 = 0 := mixedCorrector_jets.2.1
  have hq01 : (∂[0] (fun y ↦ (∂[1] q) y)) 0 = 1 := mixedCorrector_jets.2.2
  have h0R : (0 : ℝ^2) ∈ Metric.closedBall (0 : ℝ^2) R₀ := by simp; linarith
  -- the mixed jet of `f`
  set c := (∂[0] (fun y ↦ (∂[1] f) y)) 0 with hc_def
  have hc : |c| ≤ η := by
    have h := norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [0, 1] (f := f) (x := 0)
      (hf.of_le (by norm_num)).contDiffAt
    change ‖c‖ ≤ ‖iteratedFDeriv ℝ 2 f 0‖ at h
    rw [Real.norm_eq_abs] at h
    exact h.trans (hbd 0 h0R).2.2.1
  -- the corrected function
  set g : ℝ^2 → ℝ := fun y ↦ f y - c * q y with hg_def
  have hcq3 : ContDiff ℝ 3 (fun y ↦ c * q y) := contDiff_const.mul hq3
  have hg : ContDiff ℝ 3 g := hf.sub hcq3
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hgd : ∀ y, DifferentiableAt ℝ g y := fun y ↦ (hg.differentiable (by norm_num)) y
  have hqodd : IsTangentiallyOdd q := isTangentiallyOdd_mixedCorrector
  have hgodd : IsTangentiallyOdd g := fun x hx ↦ by
    simp only [hg_def, hodd x hx, hqodd x hx]
    ring
  have hpd : ∀ (a : Fin 2) (y : ℝ^2), (∂[a] g) y = (∂[a] f) y - c * (∂[a] q) y := by
    intro a y
    rw [partialDeriv_sub (hd1 y) ((hqd y).const_mul c)]
    have := partialDeriv_const_smul (i := a) (f := q) (x := y) c
    simp only [smul_eq_mul] at this
    rw [this]
  have hpd1 : ∀ a, (∂[a] g) = fun y ↦ (∂[a] f) y - c * (∂[a] q) y := fun a ↦
    funext (hpd a)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hq2 : ContDiff ℝ 2 q := hq3.of_le (by norm_num)
  have hd1f : ∀ a : Fin 2, DifferentiableAt ℝ (∂[a] f) 0 := fun a ↦
    (((hf2.partialDeriv a : ContDiff ℝ 1 _).differentiable (by norm_num)) 0)
  have hd1q : ∀ a : Fin 2, DifferentiableAt ℝ (∂[a] q) 0 := fun a ↦
    (((hq2.partialDeriv a : ContDiff ℝ 1 _).differentiable (by norm_num)) 0)
  have hf00 : f 0 = 0 := hodd.apply_eq_zero (x := 0) (by simp) (by simp)
  have hg0 : g 0 = 0 := by
    simp only [hg_def, hf00, hq0, mul_zero, sub_zero]
  have hg1 : ∀ a : Fin 2, (∂[a] g) 0 = 0 := by
    intro a
    fin_cases a
    · change (∂[0] g) 0 = 0
      rw [hpd, hf0, hq0', mul_zero, sub_zero]
    · exact hgodd.partialDeriv_one_eq_zero (by simp) le_rfl (hgd 0)
  have hg01 : (∂[0] (fun y ↦ (∂[1] g) y)) 0 = 0 := by
    rw [hpd1 1, partialDeriv_sub (hd1f 1) ((hd1q 1).const_mul c)]
    have := partialDeriv_const_smul (i := (0 : Fin 2)) (f := ∂[1] q) (x := 0) c
    simp only [smul_eq_mul] at this
    rw [this, hq01, mul_one, sub_self]
  have h2 : ∀ a b : Fin 2, (∂[a] (fun y ↦ (∂[b] g) y)) 0 = 0 := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact hgodd.partialDeriv_zero_zero_eq_zero hg2
    · exact hg01
    · change (∂[1] (fun y ↦ (∂[0] g) y)) 0 = 0
      rw [partialDeriv_partialDeriv_comm 1 0 hg2 0]
      exact hg01
    · exact hgodd.partialDeriv_one_one_eq_zero hg2
  -- the bounds
  have hQ0' : ∀ y ∈ Metric.closedBall (0 : ℝ^2) R₀, |q y| ≤ Q0' := fun y hy ↦
    ((Real.norm_eq_abs _).symm.le.trans (hQ0 y hy)).trans (le_max_left _ _)
  have hQ1' : ∀ y ∈ Metric.closedBall (0 : ℝ^2) R₀, ‖fderiv ℝ q y‖ ≤ Q1' := fun y hy ↦
    (hQ1 y hy).trans (le_max_left _ _)
  have hQ3' : ∀ y ∈ Metric.closedBall (0 : ℝ^2) R₀, ‖iteratedFDeriv ℝ 3 q y‖ ≤ Q3' :=
    fun y hy ↦ (hQ3 y hy).trans (le_max_left _ _)
  have hQ0n : 0 ≤ Q0' := le_max_right _ _
  have hQ1n : 0 ≤ Q1' := le_max_right _ _
  have hQ3n : 0 ≤ Q3' := le_max_right _ _
  set e : ℝ := η * (1 + Q3') with he_def
  set e' : ℝ := η * (2 * R₀ ^ (1 / 4 : ℝ) * ((1 + Q0') + R₀ * (1 + Q1'))) with he'_def
  have he : 0 ≤ e := by positivity
  have he' : 0 ≤ e' := by positivity
  have h3 : ∀ a b d : Fin 2, ∀ y : ℝ^2, 0 ≤ y 1 → ‖y‖ ≤ 1 →
      |(∂[a] (fun y ↦ (∂[b] (fun z ↦ (∂[d] g) z)) y)) y| ≤ e := by
    intro a b d y _ hy
    have hyR : y ∈ Metric.closedBall (0 : ℝ^2) R₀ := by simp; linarith
    have h := norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [a, b, d] (f := g) (x := y)
      hg.contDiffAt
    change ‖(∂[a] (fun y ↦ (∂[b] (fun z ↦ (∂[d] g) z)) y)) y‖ ≤ ‖iteratedFDeriv ℝ 3 g y‖ at h
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [hg_def, fun_iteratedFDeriv_sub_apply hf.contDiffAt hcq3.contDiffAt]
    have hsm : iteratedFDeriv ℝ 3 (fun y ↦ c * q y) y = c • iteratedFDeriv ℝ 3 q y := by
      have := iteratedFDeriv_const_smul_apply' (a := c) (f := q) (x := y) hq3.contDiffAt
      simpa [smul_eq_mul] using this
    rw [hsm]
    calc ‖iteratedFDeriv ℝ 3 f y - c • iteratedFDeriv ℝ 3 q y‖
        ≤ ‖iteratedFDeriv ℝ 3 f y‖ + |c| * ‖iteratedFDeriv ℝ 3 q y‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ η + η * Q3' := by
          gcongr
          · exact (hbd y hyR).2.2.2
          · exact hQ3' y hyR
      _ = e := by rw [he_def]; ring
  have hfar : ∀ x ∈ upperHalfPlane, 1 ≤ ‖x‖ →
      jetWeight (1 / 4) x * (|g x| + ‖x‖ * ‖fderiv ℝ g x‖) ≤ e' :=
    exists_abs_functional_le_aux_far hη hf hc hsupp (fun y hy ↦ (hbd y hy).1)
      (fun y hy ↦ (hbd y hy).2.1) hQ0' hQ1' hg_def
  have haxis : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → g x = 0 := fun x hx0 hx1 ↦
    hgodd.apply_eq_zero hx0 hx1.le
  have hsj : IsSmallJet (1 / 4) (32 * e + e') g :=
    isSmallJet_of_jets (by norm_num) he he' hg haxis hg0 hg1 h2 h3 hfar
  have hδ : 0 ≤ 32 * e + e' := by positivity
  have hzero : ∀ b : ℝ, IsSmallJet b (32 * e + e') (0 : ℝ^2 → ℝ) := fun b ↦
    ⟨differentiableOn_const 0, fun _ _ _ ↦ rfl, fun x _ ↦ by simpa using hδ⟩
  have := Boussinesq.neBot_upperHalfPlane
  have hss : IsSmallState (32 * e + e') ⟨g, 0, 0⟩ := by
    refine ⟨fun j ↦ ?_, ?_, ?_⟩
    · fin_cases j
      · exact hsj
      · exact hzero _
      · exact hzero _
    · change originLimit (∂[0] (∂[1] (0 : ℝ^2 → ℝ))) = 0
      have h0 : (∂[0] (∂[1] (0 : ℝ^2 → ℝ))) = fun _ ↦ 0 := by
        funext y
        change (∂[0] (fun z ↦ (∂[1] (fun _ : ℝ^2 ↦ (0 : ℝ))) z)) y = 0
        simp only [partialDeriv_const]
      rw [h0]
      exact originLimit_eq_of_tendsto tendsto_const_nhds
    · change originLimit (∂[0] (∂[1] g)) = 0
      have hc2 : Continuous (∂[0] (∂[1] g)) :=
        ((hg.partialDeriv 1).partialDeriv 0 : ContDiff ℝ 1 _).continuous
      have ht := (hc2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := upperHalfPlane))
      rw [show (∂[0] (∂[1] g)) 0 = 0 from hg01] at ht
      exact originLimit_eq_of_tendsto ht
  have hE := energy₄_le_of_isSmallState hss
  have hE3 : energy₃ ⟨g, 0, 0⟩ ≤ ENNReal.ofReal (EC * (32 * e + e')) :=
    (le_max_left _ _).trans (hE.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)))
  have hfun := hV.functional_le i g hgodd (hE3.trans_lt ENNReal.ofReal_lt_top)
  have hag : |A.functional i g| ≤ v.functional i * (EC * (32 * e + e')) := by
    have h := hfun.trans (mul_le_mul' le_rfl hE3)
    rw [← ENNReal.ofReal_mul hb] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  have hlin : A.functional i f = c * A.functional i q + A.functional i g := by
    have hfe : f = c • q + g := by
      funext y
      simp only [hg_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfe, map_add, map_smul, smul_eq_mul]
  have hκ : 32 * e + e' = κ * η := by rw [he_def, he'_def]; ring
  calc |A.functional i f| ≤ |c| * |A.functional i q| + |A.functional i g| := by
        rw [hlin]; exact (abs_add_le _ _).trans (by rw [abs_mul])
    _ ≤ η * |A.functional i q| + v.functional i * (EC * (κ * η)) := by
        rw [← hκ]; gcongr
    _ = (|A.functional i q| + v.functional i * (EC * κ)) * η := by ring

/-! ### Continuity along an admissible history -/

/-- **The velocity functionals are continuous along an admissible history**: on every horizon
`[0, T₀]` of the life span, `t ↦ aᵢ(ω(t) - ω̄)` is continuous. The split theorem needs it for
the coefficients of the velocity modes. Proof: `f = ω(s) - ω(t)` is odd, has `∂ₓf(0) = 0` by
the constant trace and a bounded support, and is small in `C³` on a ball as `s → t` by the
continuity of the spatial jets; `VelocityCertificates.exists_abs_functional_le` bounds `aᵢ(f)`. -/
theorem IsAdmissibleHistory.continuousOn_functional {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞}
    {sol : VorticityStreamFields} {cl cω cθ : ℝ → ℝ} (C : Certificates P D B)
    (h : IsAdmissibleHistory P k α ω₀ θ₀ T sol cl cω cθ) {T₀ : ℝ} (hT₀ : T₀ ∈ lifeSpan T)
    (i : Fin D.approx.rank) :
    ContinuousOn (fun t ↦ D.approx.functional i (perturbation P sol t).omega) (Icc 0 T₀) := by
  obtain ⟨ρ, hρ⟩ := h.exists_support hT₀
  -- the functional is Lipschitz for the `C³` norm on a ball, on odd functions of bounded support
  obtain ⟨K, hK0, hK⟩ := C.velocity.exists_abs_functional_le i (C.coefficient_ge.1 i).1 ρ
  intro t ht
  have htL := Icc_subset_lifeSpan hT₀ ht
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set η := ε / (2 * (K + 1)) with hη_def
  have hη : 0 < η := by positivity
  have hjets := h.jets_Icc hT₀
  -- the spatial jets of the vorticity up to order three are continuous in time on the ball
  have e0 := eventually_norm_sub_le_of_continuousOn (hjets.vorticity 0 (by norm_num))
    (max ρ 20) ht hη
  have e1 := eventually_norm_sub_le_of_continuousOn (hjets.vorticity 1 (by norm_num))
    (max ρ 20) ht hη
  have e2 := eventually_norm_sub_le_of_continuousOn (hjets.vorticity 2 (by norm_num))
    (max ρ 20) ht hη
  have e3 := eventually_norm_sub_le_of_continuousOn (hjets.vorticity 3 (by norm_num))
    (max ρ 20) ht hη
  filter_upwards [e0, e1, e2, e3, self_mem_nhdsWithin] with s h0 h1 h2 h3 hs
  have hsL := Icc_subset_lifeSpan hT₀ hs
  have hωs := h.contDiff_vorticity hsL
  have hωt := h.contDiff_vorticity htL
  set f : ℝ^2 → ℝ := fun y ↦ sol.vorticity y s - sol.vorticity y t with hf_def
  have hf : ContDiff ℝ 3 f := hωs.sub hωt
  have hsub : ∀ j ≤ 3, ∀ y, iteratedFDeriv ℝ j f y =
      iteratedFDeriv ℝ j (fun y ↦ sol.vorticity y s) y -
        iteratedFDeriv ℝ j (fun y ↦ sol.vorticity y t) y := fun j hj y ↦
    fun_iteratedFDeriv_sub_apply ((hωs.of_le (by exact_mod_cast hj)).contDiffAt)
      ((hωt.of_le (by exact_mod_cast hj)).contDiffAt)
  -- the difference of two slices is odd, has `∂ₓf(0) = 0` and a bounded support
  have hodd : IsTangentiallyOdd f := fun x hx ↦ by
    simp only [hf_def, (h.symmetric hsL).vorticity_odd x hx, (h.symmetric htL).vorticity_odd x hx]
    ring
  have hf0 : (∂[0] f) 0 = 0 := by
    rw [hf_def, partialDeriv_sub ((hωs.differentiable (by norm_num)) 0)
      ((hωt.differentiable (by norm_num)) 0)]
    have h1 := (h.traces s hsL).1
    have h2 := (h.traces t htL).1
    unfold vorticityXAtOrigin at h1 h2
    rw [h1, h2, sub_self]
  have hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → f x = 0 := fun x hx hxρ ↦ by
    simp only [hf_def, (hρ s hs x hx hxρ).1, (hρ t ht x hx hxρ).1, sub_self]
  have hbd : ∀ y ∈ Metric.closedBall (0 : ℝ^2) (max ρ 20), ‖f y‖ ≤ η ∧
      ‖iteratedFDeriv ℝ 1 f y‖ ≤ η ∧ ‖iteratedFDeriv ℝ 2 f y‖ ≤ η ∧
      ‖iteratedFDeriv ℝ 3 f y‖ ≤ η := fun y hy ↦
    ⟨by rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), hsub 0 (by norm_num)]; exact h0 y hy,
      by rw [hsub 1 (by norm_num)]; exact h1 y hy,
      by rw [hsub 2 (by norm_num)]; exact h2 y hy,
      by rw [hsub 3 le_rfl]; exact h3 y hy⟩
  -- so its functional is at most `K η`
  have hKf := hK f η hη.le hf hodd hf0 hsupp hbd
  have hdiff : D.approx.functional i (perturbation P sol s).omega -
      D.approx.functional i (perturbation P sol t).omega = D.approx.functional i f := by
    rw [← map_sub]
    congr 1
    funext y
    change (sol.vorticity y s - P.vorticity y) - (sol.vorticity y t - P.vorticity y) = _
    simp only [hf_def]
    ring
  rw [Real.dist_eq, hdiff]
  calc |D.approx.functional i f| ≤ K * η := hKf
    _ < ε := by
        rw [hη_def, mul_div_assoc']
        rw [div_lt_iff₀ (by positivity)]
        nlinarith

end Boussinesq.BoundaryBlowup
