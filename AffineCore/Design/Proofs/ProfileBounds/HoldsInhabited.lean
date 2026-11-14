/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Profiles
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Profile bounds exist for every admissible design

`ProfileBounds.HoldsInhabited` asks for bounds on the derivatives of every order of the profiles of
an admissible design. Each derivative is continuous and either compactly supported, periodic (for
`F`) or constant outside `[0, 1]` (for the smooth steps), so it is bounded (`bound_planar`,
`bound_line`, `bound_periodic`, `bound_eta`), and partial maxima make the bounds nondecreasing in
the order (`monotone_bounds`). No bound is computed.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore.ProfileBounds

open BoussinesqBlowup

namespace HoldsInhabited

/-- A sequence of functions each bounded above has nondecreasing nonnegative bounds `B n`. -/
private theorem monotone_bounds {X : Type*} (g : ℕ → X → ℝ) (h : ∀ n, ∃ C : ℝ, ∀ x, g n x ≤ C) :
    ∃ B : ℕ → ℝ, Monotone B ∧ (∀ n, 0 ≤ B n) ∧ ∀ n x, g n x ≤ B n := by
  choose c hc using h
  refine ⟨fun n ↦ ∑ k ∈ Finset.range (n + 1), |c k|, ?_, ?_, ?_⟩
  · intro m n hmn
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (by omega)
    · intro k _ _; exact abs_nonneg _
  · intro n; exact Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  · intro n x
    calc g n x ≤ c n := hc n x
      _ ≤ |c n| := le_abs_self _
      _ ≤ ∑ k ∈ Finset.range (n + 1), |c k| :=
        Finset.single_le_sum (f := fun k ↦ |c k|) (fun k _ ↦ abs_nonneg _)
          (Finset.mem_range.2 (Nat.lt_succ_self n))

/-- A function whose support lies in a ball of a proper space has compact support. -/
private theorem hasCompactSupport_of_tsupport_subset_ball {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {g : E → ℝ} {r : ℝ}
    (h : tsupport g ⊆ Metric.ball (0 : E) r) : HasCompactSupport g :=
  (isCompact_closedBall (0 : E) r).of_isClosed_subset (isClosed_tsupport g)
    (h.trans Metric.ball_subset_closedBall)

/-- Every derivative of a smooth compactly supported function on the plane is bounded. -/
private theorem bound_planar {g : R2 → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (n : ℕ) :
    ∃ C : ℝ, ∀ x : R2, ‖iteratedFDeriv ℝ n g x‖ ≤ C :=
  (hg.continuous_iteratedFDeriv (m := n) (mod_cast le_top)).bounded_above_of_compact_support
    (hs.iteratedFDeriv n)

/-- Every derivative of a smooth compactly supported function on the line is bounded. -/
private theorem bound_line {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, ‖iteratedDeriv n g t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hg.continuous_iteratedFDeriv (m := n)
    (mod_cast le_top)).bounded_above_of_compact_support (hs.iteratedFDeriv n)
  exact ⟨C, fun t ↦ by rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC t⟩

/-- A continuous function is bounded on a closed interval. -/
private theorem bound_on_Icc {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ‖g t‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc a b))
  exact ⟨max C 0, le_max_right _ _, fun t ht ↦ (hC t ht).trans (le_max_left _ _)⟩

/-- Every derivative of a smooth step, `0` for `t ≤ 0` and `1` for `t ≥ 1`, is bounded. -/
private theorem bound_eta {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h0 : ∀ t : ℝ, t ≤ 0 → g t = 0)
    (h1 : ∀ t : ℝ, 1 ≤ t → g t = 1) (n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, ‖iteratedDeriv n g t‖ ≤ C := by
  obtain ⟨C, _, hC⟩ := bound_on_Icc (hg.continuous_iteratedDeriv n (mod_cast le_top)) 0 1
  refine ⟨max C 1, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hC t ht).trans (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · have hev : g =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds ht] with s hs
        exact h0 s (le_of_lt hs)
      rw [Filter.EventuallyEq.iteratedDeriv_eq n hev, iteratedDeriv_const]
      split_ifs <;> simp
    · have hev : g =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds ht] with s hs
        exact h1 s (le_of_lt hs)
      rw [Filter.EventuallyEq.iteratedDeriv_eq n hev, iteratedDeriv_const]
      split_ifs <;> simp

/-- The derivative of a periodic function is periodic with the same period. -/
private theorem periodic_deriv {g : ℝ → ℝ} {c : ℝ} (hg : Function.Periodic g c) :
    Function.Periodic (deriv g) c := by
  intro x
  have hfun : (fun y ↦ g (y + c)) = g := funext hg
  rw [← deriv_comp_add_const, hfun]

/-- Every derivative of a periodic function is periodic with the same period. -/
private theorem periodic_iteratedDeriv {g : ℝ → ℝ} {c : ℝ} (hg : Function.Periodic g c) (n : ℕ) :
    Function.Periodic (iteratedDeriv n g) c := by
  induction n with
  | zero => simpa using hg
  | succ n ih => rw [iteratedDeriv_succ]; exact periodic_deriv ih

/-- Every derivative of a smooth `2π` periodic function is bounded. -/
private theorem bound_periodic {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hp : Function.Periodic g (2 * π))
    (n : ℕ) : ∃ C : ℝ, ∀ t : ℝ, ‖iteratedDeriv n g t‖ ≤ C := by
  obtain ⟨C, _, hC⟩ := bound_on_Icc (hg.continuous_iteratedDeriv n (mod_cast le_top)) 0 (2 * π)
  refine ⟨C, fun t ↦ ?_⟩
  obtain ⟨y, hy, hty⟩ := (periodic_iteratedDeriv hp n).exists_mem_Ico₀ (by positivity) t
  rw [hty]
  exact hC y (Ico_subset_Icc_self hy)

end HoldsInhabited

/-- Every admissible design has profile bounds: bounds of every order for the profiles, nonnegative
and nondecreasing in the order. -/
theorem HoldsInhabited.proof : HoldsInhabited := by
  intro P hP
  obtain ⟨Beta, mEta, nEta, bEta⟩ :=
    ProfileBounds.HoldsInhabited.monotone_bounds (fun n t ↦ ‖iteratedDeriv n P.eta t‖)
    (ProfileBounds.HoldsInhabited.bound_eta hP.eta_smooth hP.eta_zero hP.eta_one)
  obtain ⟨Beta2, mEta2, nEta2, bEta2⟩ :=
    ProfileBounds.HoldsInhabited.monotone_bounds (fun n t ↦ ‖iteratedDeriv n P.eta2 t‖)
    (ProfileBounds.HoldsInhabited.bound_line hP.eta2_smooth
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_tsupport _) (hP.eta2_support.trans Ioo_subset_Icc_self)))
  obtain ⟨BF, mF, nF, bF⟩ :=
    ProfileBounds.HoldsInhabited.monotone_bounds (fun n s ↦ ‖iteratedDeriv n P.F s‖)
    (ProfileBounds.HoldsInhabited.bound_periodic hP.F_smooth hP.F_periodic)
  obtain ⟨Bf, mf, nf, bf⟩ :=
    ProfileBounds.HoldsInhabited.monotone_bounds (fun n x ↦ ‖iteratedFDeriv ℝ n P.fBump x‖)
    (ProfileBounds.HoldsInhabited.bound_planar hP.fBump_smooth
      (ProfileBounds.HoldsInhabited.hasCompactSupport_of_tsupport_subset_ball hP.fBump_support))
  obtain ⟨Bphi, mphi, nphi, bphi⟩ :=
    ProfileBounds.HoldsInhabited.monotone_bounds (fun n x ↦ ‖iteratedFDeriv ℝ n P.phi0 x‖)
    (ProfileBounds.HoldsInhabited.bound_planar hP.phi0_smooth
      (ProfileBounds.HoldsInhabited.hasCompactSupport_of_tsupport_subset_ball hP.phi0_support))
  obtain ⟨BH, mH, nH, bH⟩ :=
    ProfileBounds.HoldsInhabited.monotone_bounds (fun n x ↦ ‖iteratedFDeriv ℝ n P.H x‖)
    (ProfileBounds.HoldsInhabited.bound_planar hP.H_smooth
      (ProfileBounds.HoldsInhabited.hasCompactSupport_of_tsupport_subset_ball hP.H_support))
  exact ⟨⟨Beta, Beta2, BF, Bf, Bphi, BH⟩, bEta, bEta2, bF, bf, bphi, bH, mEta, mEta2, mF, mf, mphi,
    mH, fun n ↦ ⟨nEta n, nEta2 n, nF n, nf n, nphi n, nH n⟩⟩

end AffineCore.ProfileBounds
