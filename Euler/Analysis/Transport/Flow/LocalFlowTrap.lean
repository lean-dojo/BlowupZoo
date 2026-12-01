/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Short-time confinement of trajectories

A trajectory that starts in the ball of radius `A` stays in the open ball of radius `B` for
a time `δ` with `δ M < B - A`, when the velocity is bounded by `M` inside the closed ball of
radius `B`. No velocity bound outside that ball is used.

## Main results

* `EulerComparatorLocalFlow.norm_sub_le_mul_of_hasDerivAt_Ioo`: the mean-value bound with
  derivatives only in the interior.
* `EulerComparatorLocalFlow.norm_lt_of_local_speed_bound`: the confinement statement.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace EulerComparatorLocalFlow

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mean-value bound up to both endpoints, with derivatives required only in the interior. -/
private theorem norm_sub_le_mul_of_hasDerivAt_Ioo (X X' : ℝ → E) {T M : ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hX : ContinuousOn X (Icc 0 T))
    (hderiv : ∀ s ∈ Ioo 0 T, HasDerivAt X (X' s) s)
    (hbound : ∀ s ∈ Ioo 0 T, ‖X' s‖ ≤ M) :
    ‖X T - X 0‖ ≤ M * T := by
  have hlip : LipschitzOnWith ⟨M, hM⟩ X (Ioo 0 T) :=
    (convex_Ioo (0 : ℝ) T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) (fun s hs ↦ hbound s hs)
  have hcl : closure (Ioo (0 : ℝ) T) = Icc 0 T := closure_Ioo hT.ne
  have hlipclosed : LipschitzOnWith ⟨M, hM⟩ X (Icc 0 T) := by
    rw [← hcl]
    exact LipschitzOnWith.closure (by simpa only [hcl] using hX) hlip
  have h := lipschitzOnWith_iff_dist_le_mul.mp hlipclosed
    T (right_mem_Icc.mpr hT.le) 0 (left_mem_Icc.mpr hT.le)
  change dist (X T) (X 0) ≤ M * dist T 0 at h
  simpa only [dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_pos hT] using h

/-- A trajectory with `‖X 0‖ ≤ A` stays in the open ball of radius `B` on `[0, δ]` when
`δ M < B - A` and the speed is at most `M` on `‖x‖ ≤ B`. No bound on the velocity outside
`‖x‖ ≤ B` is used. -/
theorem norm_lt_of_local_speed_bound (X : ℝ → E) (V : ℝ → E → E)
    {δ A B M : ℝ} (hM : 0 ≤ M) (hAB : A < B) (hsmall : δ * M < B - A)
    (hX : ContinuousOn X (Icc 0 δ))
    (hderiv : ∀ s ∈ Ioo 0 δ, HasDerivAt X (V s (X s)) s)
    (hinitial : ‖X 0‖ ≤ A)
    (hbound : ∀ s ∈ Icc 0 δ, ∀ x : E, ‖x‖ ≤ B → ‖V s x‖ ≤ M) :
    ∀ t ∈ Icc 0 δ, ‖X t‖ < B := by
  intro t ht
  by_contra hnot
  let S : Set ℝ := {s ∈ Icc 0 δ | B ≤ ‖X s‖}
  have hSc : IsCompact S :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le continuousOn_const hX.norm) (fun _ h ↦ h.1)
  have hSn : S.Nonempty := ⟨t, ht, le_of_not_gt hnot⟩
  obtain ⟨s, hs⟩ := hSc.exists_isLeast hSn
  have hsI : s ∈ Icc 0 δ := hs.1.1
  have hsbound : B ≤ ‖X s‖ := hs.1.2
  have hspos : 0 < s := by
    have hsne : s ≠ 0 := by
      intro h
      rw [h] at hsbound
      exact (not_le_of_gt hAB) (hsbound.trans hinitial)
    exact lt_of_le_of_ne hsI.1 hsne.symm
  have hinside : ∀ r ∈ Ioo 0 s, ‖X r‖ < B := by
    intro r hr
    by_contra hn
    have hrS : r ∈ S := ⟨⟨hr.1.le, hr.2.le.trans hsI.2⟩, le_of_not_gt hn⟩
    exact (not_le_of_gt hr.2) (hs.2 hrS)
  have hdisplacement : ‖X s - X 0‖ ≤ M * s :=
    norm_sub_le_mul_of_hasDerivAt_Ioo X (fun r ↦ V r (X r)) hspos hM
      (hX.mono (fun _ hr ↦ ⟨hr.1, hr.2.trans hsI.2⟩))
      (fun r hr ↦ hderiv r ⟨hr.1, hr.2.trans_le hsI.2⟩)
      (fun r hr ↦ hbound r ⟨hr.1.le, hr.2.le.trans hsI.2⟩ (X r) (hinside r hr).le)
  have hnorm : ‖X s‖ ≤ M * s + A := by
    calc
      ‖X s‖ = ‖(X s - X 0) + X 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖X s - X 0‖ + ‖X 0‖ := norm_add_le _ _
      _ ≤ M * s + A := add_le_add hdisplacement hinitial
  have hbudget : M * s ≤ M * δ := mul_le_mul_of_nonneg_left hsI.2 hM
  nlinarith

end EulerComparatorLocalFlow
