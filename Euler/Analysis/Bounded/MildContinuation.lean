/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Quadratic.MildPasting
import Euler.Analysis.Volterra.Bound

/-!
# Continuation of viscous mild solutions

A mild solution of the viscous projected equation exists on a time step whose length depends only on
a Sobolev bound for the datum. If that bound holds a priori along the solution, then restarting from
the endpoint of each step and gluing the pieces covers any finite interval. This is the standard
restart argument used for the local theory of §5.1 and the continuation argument of §6.3, in its
mild-solution form. When the quadratic part of the source is tame, a bound in the weaker size
suffices (`exists_global_mild_of_tame_bound`): the source then grows linearly in the norm, and the
singular Grönwall inequality bounds the norm on the whole interval.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.1 and 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.1 and 20.
-/

public section

noncomputable section

namespace Euler.BoundedMildContinuation

open MeasureTheory Set Euler.CylinderSobolevSpace Euler.SobolevHeat Euler.UniformHeatLocal
  Euler.QuadraticSource Euler.TimePathGluing Euler.QuadraticMildPasting Euler.VolterraConvolution
open scoped Topology

/-- Repeated local windows reach each successive point of a fixed finite time grid. -/
private theorem advance_grid (S δ a : ℝ) (hδ : 0 ≤ δ) (n : ℕ)
    (hgrid : min ((n : ℝ) * δ) S ≤ a) :
    min (((n + 1 : ℕ) : ℝ) * δ) S ≤ a + min δ (S - a) := by grind

variable (period : ℝ) [Fact (0 < period)]

/-- An uniform Sobolev bound on partial solutions yields a solution on the whole prescribed
interval. The continuation is constructed by finitely many local heat solves and exact nonlinear
pasting. -/
theorem exists_global_mild_of_bound (q : ℕ) (ν : ℝ) (hν : 0 < ν) (S : ℝ) (hS : 0 < S)
    (R : ℝ) (hR : 0 ≤ R) (u₀ : SobolevSpace period (q + 1)) (hu₀ : ‖u₀‖ ≤ R)
    (C : Coefficients (Icc (0 : ℝ) S) (SobolevSpace period (q + 1)) (SobolevSpace period q))
    (hbound : ∀ (T : ℝ) (hT : 0 ≤ T) (hTS : T ≤ S)
      (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))),
      (∀ t, u t = quadraticDuhamel period ν hν hT hTS C u₀ u t) → ‖u‖ ≤ R) :
    ∃ u : C(Icc (0 : ℝ) S, SobolevSpace period (q + 1)),
      ‖u‖ ≤ R ∧ u ⟨0, le_rfl, hS.le⟩ = u₀ ∧
        ∀ t, u t = quadraticDuhamel period ν hν hS.le le_rfl C u₀ u t := by
  obtain ⟨δ, hδ, _, hlocal⟩ := exists_uniform_restart_time period q ν hν S hS R hR C
  have hind : ∀ n : ℕ, ∃ (a : ℝ) (ha : 0 ≤ a) (haS : a ≤ S),
      min ((n : ℝ) * δ) S ≤ a ∧
      ∃ u : C(Icc (0 : ℝ) a, SobolevSpace period (q + 1)),
        ∀ t, u t = quadraticDuhamel period ν hν ha haS C u₀ u t := by
    intro n
    induction n with
    | zero =>
      obtain ⟨u, _, _, hsol⟩ := hlocal 0 0 le_rfl le_rfl (by linarith) hδ.le u₀ hu₀
      refine ⟨0, le_rfl, hS.le, ?_, u, ?_⟩
      · simpa only [Nat.cast_zero, zero_mul] using min_le_left (0 : ℝ) S
      · apply (quadratic_mild_window_iff period ν hν le_rfl hS.le C u₀ u).mpr
        exact hsol
    | succ n ih =>
      obtain ⟨a, ha, haS, hgrid, u, hsolu⟩ := ih
      let b := min δ (S - a)
      have hb : 0 ≤ b := le_min hδ.le (sub_nonneg.mpr haS)
      have hbδ : b ≤ δ := min_le_left _ _
      have habS : a + b ≤ S := by have h := min_le_right δ (S - a); dsimp [b]; linarith
      have hu : ‖u ⟨a, ha, le_rfl⟩‖ ≤ R :=
        (u.norm_coe_le_norm _).trans (hbound a ha haS u hsolu)
      obtain ⟨v, _, hv0, hsolv⟩ := hlocal a b ha hb habS hbδ (u ⟨a, ha, le_rfl⟩) hu
      let w := gluePath a b ha hb u v hv0.symm
      have hw := glue_quadratic_mild period ν hν C a b ha hb haS habS u v hv0.symm u₀ hsolu hsolv
      exact ⟨a + b, add_nonneg ha hb, habS, advance_grid S δ a hδ.le n hgrid, w, hw⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (S / δ)
  have hN : S ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp hn
  obtain ⟨a, ha, haS, hgrid, u, hsol⟩ := hind n
  have hSa : S ≤ a := by simpa only [min_eq_right hN] using hgrid
  have he : a = S := le_antisymm haS hSa
  subst a
  refine ⟨u, hbound S ha haS u hsol, ?_, hsol⟩
  have hz := hsol ⟨0, le_rfl, hS.le⟩
  simpa only [quadraticDuhamel, mul_zero, Real.toNNReal_zero, heatOperator_zero,
      intervalIntegral.integral_same, add_zero] using hz

/-- Continuation from a bound in a weaker size. Suppose that the quadratic part of the source is
tame, `‖B(t)(u, u)‖ ≤ β N(u) ‖u‖`, and that every partial mild solution satisfies `N(u(t)) ≤ M`.
Then the mild solution exists on the whole interval. Its norm is bounded by the singular Grönwall
inequality `mild_norm_le`, with a constant that depends on `ν`. -/
theorem exists_global_mild_of_tame_bound (q : ℕ) (ν : ℝ) (hν : 0 < ν) (S : ℝ) (hS : 0 < S)
    (u₀ : SobolevSpace period (q + 1))
    (C : Coefficients (Icc (0 : ℝ) S) (SobolevSpace period (q + 1)) (SobolevSpace period q))
    (N : SobolevSpace period (q + 1) → ℝ) (β M : ℝ) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hB : ∀ t u, ‖C.quadratic t u u‖ ≤ β * N u * ‖u‖)
    (hbound : ∀ (T : ℝ) (hT : 0 ≤ T) (hTS : T ≤ S)
      (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))),
      (∀ t, u t = quadraticDuhamel period ν hν hT hTS C u₀ u t) → ∀ t, N (u t) ≤ M) :
    ∃ u : C(Icc (0 : ℝ) S, SobolevSpace period (q + 1)),
      u ⟨0, le_rfl, hS.le⟩ = u₀ ∧
        ∀ t, u t = quadraticDuhamel period ν hν hS.le le_rfl C u₀ u t := by
  let t₀ : Icc (0 : ℝ) S := ⟨0, le_rfl, hS.le⟩
  have hP : 0 ≤ ‖C.projection‖ := (norm_nonneg _).trans (C.projection.norm_coe_le_norm t₀)
  have hr : 0 ≤ ‖C.forcing‖ := (norm_nonneg _).trans (C.forcing.norm_coe_le_norm t₀)
  have hA : 0 ≤ ‖C.linear‖ := (norm_nonneg _).trans (C.linear.norm_coe_le_norm t₀)
  let α := ‖C.projection‖ * ‖C.forcing‖
  let γ := ‖C.projection‖ * (‖C.linear‖ + β * M)
  have hα : 0 ≤ α := mul_nonneg hP hr
  have hγ : 0 ≤ γ := mul_nonneg hP (add_nonneg hA (mul_nonneg hβ hM))
  have hγ1 : 0 < γ + 1 := by linarith
  have hk0 : ∀ T : ℝ, ∀ r ∈ Ioc 0 T, 0 ≤ parabolicKernelBound ν r :=
    fun T r hr ↦ parabolicKernelBound_nonneg ν r hr.1
  have hkS := parabolicKernelBound_integrable ν S hS.le
  obtain ⟨lam, hlam, hdecay⟩ := exists_decay hkS (ε := 1 / (2 * (γ + 1))) (by positivity)
  have hdamp :
      IntegrableOn (fun r ↦ parabolicKernelBound ν r * Real.exp (-(lam * r))) (Ioc 0 S) :=
    hkS.mul_continuousOn_of_subset
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
      measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  have hsmallS :
      γ * ∫ r in Ioc 0 S, parabolicKernelBound ν r * Real.exp (-(lam * r)) ≤ 1 / 2 := by
    calc γ * ∫ r in Ioc 0 S, parabolicKernelBound ν r * Real.exp (-(lam * r))
        ≤ γ * (1 / (2 * (γ + 1))) := mul_le_mul_of_nonneg_left hdecay hγ
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith
  have hmassS : 0 ≤ kernelMass S (parabolicKernelBound ν) :=
    kernelMass_nonneg S (parabolicKernelBound ν) (hk0 S)
  have hbase : 0 ≤ ‖u₀‖ + α * kernelMass S (parabolicKernelBound ν) :=
    add_nonneg (norm_nonneg u₀) (mul_nonneg hα hmassS)
  let R := 2 * (‖u₀‖ + α * kernelMass S (parabolicKernelBound ν)) * Real.exp (lam * S)
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg zero_le_two hbase) (Real.exp_pos _).le
  have hu₀ : ‖u₀‖ ≤ R := by
    have h1 := le_mul_of_one_le_right hbase (Real.one_le_exp (mul_nonneg hlam hS.le))
    have h2 := mul_nonneg hα hmassS
    change ‖u₀‖ ≤ 2 * (‖u₀‖ + α * kernelMass S (parabolicKernelBound ν)) * Real.exp (lam * S)
    nlinarith [norm_nonneg u₀]
  have hall : ∀ (T : ℝ) (hT : 0 ≤ T) (hTS : T ≤ S)
      (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))),
      (∀ t, u t = quadraticDuhamel period ν hν hT hTS C u₀ u t) → ‖u‖ ≤ R := by
    intro T hT hTS u hsol
    have hTsub : Ioc 0 T ⊆ Ioc 0 S := Ioc_subset_Ioc_right hTS
    have hsmallT :
        γ * ∫ r in Ioc 0 T, parabolicKernelBound ν r * Real.exp (-(lam * r)) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (setIntegral_mono_set hdamp
        (ae_restrict_of_forall_mem measurableSet_Ioc
          fun r hr ↦ mul_nonneg (hk0 S r hr) (Real.exp_pos _).le) hTsub.eventuallySubset)
        hγ).trans hsmallS
    have h := mild_norm_le T hT (heatKernel period q ν hν) (parabolicKernelBound ν)
      (heatKernel_joint_continuous period q ν hν) (parabolicKernelBound_integrable ν T hT) (hk0 T)
      (fun r hr y ↦ heatKernel_bound period q ν hν r hr.1 y)
      (freeHeatPath period (q + 1) ν T u₀) (C.comp (timeInclusion hTS)).apply
      (C.comp (timeInclusion hTS)).continuous u hsol α γ lam hα hγ hlam
      (fun t ↦ C.apply_tame N β M hβ hB (timeInclusion hTS t) (u t) (hbound T hT hTS u hsol t))
      hsmallT
    have hfree : ‖freeHeatPath period (q + 1) ν T u₀‖ ≤ ‖u₀‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg u₀)).mpr fun t ↦ heatOperator_bound period _ u₀
    have hmassT :
        kernelMass T (parabolicKernelBound ν) ≤ kernelMass S (parabolicKernelBound ν) :=
      setIntegral_mono_set hkS (ae_restrict_of_forall_mem measurableSet_Ioc (hk0 S))
        hTsub.eventuallySubset
    calc ‖u‖ ≤ 2 * (‖freeHeatPath period (q + 1) ν T u₀‖ +
          α * kernelMass T (parabolicKernelBound ν)) * Real.exp (lam * T) := h
      _ ≤ 2 * (‖u₀‖ + α * kernelMass S (parabolicKernelBound ν)) * Real.exp (lam * T) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have h3 := mul_le_mul_of_nonneg_left hmassT hα
          linarith
      _ ≤ R := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hTS hlam))
          (mul_nonneg zero_le_two hbase)
  obtain ⟨u, _, hi, hsol⟩ := exists_global_mild_of_bound period q ν hν S hS R hR u₀ hu₀ C hall
  exact ⟨u, hi, hsol⟩

end Euler.BoundedMildContinuation
