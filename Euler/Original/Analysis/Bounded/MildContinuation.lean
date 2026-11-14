/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Correction.Quadratic.MildPasting

/-!
# Continuation of viscous mild solutions

A mild solution of the viscous projected equation exists on a time step whose length depends only on
a Sobolev bound for the datum. If that bound holds a priori along the solution, then restarting from
the endpoint of each step and gluing the pieces covers any finite interval. This is the standard
restart argument used for the local theory of §5.1 and the continuation argument of §6.3, in its
mild-solution form.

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
  Euler.QuadraticSource Euler.TimePathGluing Euler.QuadraticMildPasting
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

end Euler.BoundedMildContinuation
