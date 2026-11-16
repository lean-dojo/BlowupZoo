/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PDE.Analysis.ODE.SturmComparison

/-!
# Exact comparison against a positive solution

The two-component positive system `w' = ρ p`, `p' = ρ κ w`, with `ρ, κ ≥ 0`,
is contractive in the maximum norm after division by any positive solution.
This requires no clock bound and no upper bound on the stiffness.

The proof reuses the positivity theorem in `SturmComparison`: compare an
arbitrary solution with `(M + ε)` times the positive reference, then let
`ε` decrease to zero. No fundamental matrix or Wronskian kernel is constructed.
-/

@[expose] public section

namespace PDE.Analysis.ODE.Sturm.Solves

open Set Real

variable {ρ κ w p y q : ℝ → ℝ} {a b M : ℝ}

/-- A positive reference bounds both components of another solution whenever
the corresponding inequalities hold at the initial time. -/
theorem div_le_of_initial_le
    (h : Solves ρ κ w p a b) (hy : Solves ρ κ y q a b)
    (hρ : ∀ t ∈ Icc a b, 0 ≤ ρ t)
    (hκ : ∀ t ∈ Icc a b, 0 ≤ κ t)
    (hw : ∀ t ∈ Icc a b, 0 < w t)
    (hp : ∀ t ∈ Icc a b, 0 < p t)
    (hy₀ : y a ≤ M * w a) (hq₀ : q a ≤ M * p a) :
    ∀ t ∈ Icc a b, y t / w t ≤ M ∧ q t / p t ≤ M := by
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hε : ∀ ε : ℝ, 0 < ε →
      y t / w t ≤ M + ε ∧ q t / p t ≤ M + ε := by
    intro ε hε
    have hpos := ((h.const_mul (M + ε)).sub hy).pos hρ hκ
      (show 0 < (M + ε) * w a - y a by
        nlinarith [mul_pos hε (hw a ha)])
      (show 0 ≤ (M + ε) * p a - q a by
        nlinarith [mul_pos hε (hp a ha)]) t ht
    exact ⟨(div_le_iff₀ (hw t ht)).mpr (by linarith [hpos.1]),
      (div_le_iff₀ (hp t ht)).mpr (by linarith [hpos.2])⟩
  exact ⟨le_of_forall_pos_le_add (fun ε hε₀ ↦ (hε ε hε₀).1),
    le_of_forall_pos_le_add (fun ε hε₀ ↦ (hε ε hε₀).2)⟩

/-- Exact maximum-norm contraction after division by a positive reference
solution. Only nonnegative rate and stiffness are required. -/
theorem abs_div_le_max_initial
    (h : Solves ρ κ w p a b) (hy : Solves ρ κ y q a b)
    (hρ : ∀ t ∈ Icc a b, 0 ≤ ρ t)
    (hκ : ∀ t ∈ Icc a b, 0 ≤ κ t)
    (hw : ∀ t ∈ Icc a b, 0 < w t)
    (hp : ∀ t ∈ Icc a b, 0 < p t) :
    ∀ t ∈ Icc a b,
      max (|y t| / w t) (|q t| / p t) ≤
        max (|y a| / w a) (|q a| / p a) := by
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  let M := max (|y a| / w a) (|q a| / p a)
  have hyM : |y a| ≤ M * w a :=
    (div_le_iff₀ (hw a ha)).mp (le_max_left _ _)
  have hqM : |q a| ≤ M * p a :=
    (div_le_iff₀ (hp a ha)).mp (le_max_right _ _)
  have hu := h.div_le_of_initial_le hy hρ hκ hw hp
    ((le_abs_self _).trans hyM) ((le_abs_self _).trans hqM) t ht
  have hl := h.div_le_of_initial_le (hy.const_mul (-1)) hρ hκ hw hp
    (show (-1 : ℝ) * y a ≤ M * w a by simpa using (neg_le_abs _).trans hyM)
    (show (-1 : ℝ) * q a ≤ M * p a by simpa using (neg_le_abs _).trans hqM) t ht
  simp only [neg_one_mul, neg_div] at hl
  apply max_le
  · rw [← abs_of_pos (hw t ht), ← abs_div]
    exact abs_le.mpr ⟨by linarith [hl.1], hu.1⟩
  · rw [← abs_of_pos (hp t ht), ← abs_div]
    exact abs_le.mpr ⟨by linarith [hl.2], hu.2⟩

/-- The same comparison in physical components, useful when the reference
denominators should not appear in downstream estimates. -/
theorem abs_le_mul_of_initial_le
    (h : Solves ρ κ w p a b) (hy : Solves ρ κ y q a b)
    (hρ : ∀ t ∈ Icc a b, 0 ≤ ρ t)
    (hκ : ∀ t ∈ Icc a b, 0 ≤ κ t)
    (hw : ∀ t ∈ Icc a b, 0 < w t)
    (hp : ∀ t ∈ Icc a b, 0 < p t)
    (hy₀ : |y a| ≤ M * w a) (hq₀ : |q a| ≤ M * p a) :
    ∀ t ∈ Icc a b, |y t| ≤ M * w t ∧ |q t| ≤ M * p t := by
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hM : max (|y a| / w a) (|q a| / p a) ≤ M :=
    max_le ((div_le_iff₀ (hw a ha)).mpr hy₀)
      ((div_le_iff₀ (hp a ha)).mpr hq₀)
  have hb := (h.abs_div_le_max_initial hy hρ hκ hw hp t ht).trans hM
  exact ⟨(div_le_iff₀ (hw t ht)).mp ((le_max_left _ _).trans hb),
    (div_le_iff₀ (hp t ht)).mp ((le_max_right _ _).trans hb)⟩

/-- Constant barriers for the momentum-to-amplitude ratio. The strict
coefficient inequalities are convenient for the Euler parameter range. -/
theorem momentum_div_mem
    {lo hi : ℝ}
    (h : Solves ρ κ w p a b)
    (hρ : ∀ t ∈ Icc a b, 0 < ρ t)
    (hw : ∀ t ∈ Icc a b, 0 < w t)
    (hκ : ∀ t ∈ Icc a b, lo ^ 2 < κ t ∧ κ t < hi ^ 2)
    (hinit : lo ≤ p a / w a ∧ p a / w a ≤ hi) :
    ∀ t ∈ Icc a b, lo ≤ p t / w t ∧ p t / w t ≤ hi := by
  have hd : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ p s / w s) (ρ t * (κ t - (p t / w t) ^ 2)) t := by
    intro t ht
    apply ((h.snd t ht).div (h.fst t ht) (hw t ht).ne').congr_deriv
    field_simp [(hw t ht).ne']
  have hupper := image_le_of_deriv_right_lt_deriv_boundary
    (HasDerivAt.continuousOn hd)
    (fun t ht ↦ (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hinit.2
    (fun t ↦ hasDerivAt_const t hi)
    (fun t ht heq ↦ by
      rw [heq]
      exact mul_neg_of_pos_of_neg (hρ t (Ico_subset_Icc_self ht))
        (sub_neg.mpr (hκ t (Ico_subset_Icc_self ht)).2))
  have hlower := image_le_of_deriv_right_lt_deriv_boundary
    (B := fun _ ↦ -lo) (B' := fun _ ↦ 0)
    (HasDerivAt.continuousOn fun t ht ↦ (hd t ht).neg)
    (fun t ht ↦ (hd t (Ico_subset_Icc_self ht)).neg.hasDerivWithinAt)
    (neg_le_neg hinit.1) (fun t ↦ hasDerivAt_const t (-lo))
    (fun t ht heq ↦ by
      change -(p t / w t) = -lo at heq
      have heq' : p t / w t = lo := neg_inj.mp heq
      rw [heq']
      exact neg_neg_of_pos (mul_pos (hρ t (Ico_subset_Icc_self ht))
        (sub_pos.mpr (hκ t (Ico_subset_Icc_self ht)).1)))
  intro t ht
  exact ⟨neg_le_neg_iff.mp (hlower ht), hupper ht⟩

/-- The exact normalized forced equations. They put the off-diagonal
coefficients into a nonnegative consensus system with zero row sums. -/
theorem forced_ratio_derivatives
    {f g : ℝ → ℝ} {t : ℝ}
    (h : Solves ρ κ w p a b) (ht : t ∈ Icc a b)
    (hy : HasDerivAt y (ρ t * q t + f t) t)
    (hq : HasDerivAt q (ρ t * κ t * y t + g t) t)
    (hw : w t ≠ 0) (hp : p t ≠ 0) :
    HasDerivAt (fun s ↦ y s / w s)
      ((ρ t * p t / w t) * (q t / p t - y t / w t) + f t / w t) t ∧
    HasDerivAt (fun s ↦ q s / p s)
      ((ρ t * κ t * w t / p t) * (y t / w t - q t / p t) + g t / p t) t := by
  constructor
  · apply (hy.div (h.fst t ht) hw).congr_deriv
    field_simp
    ring
  · apply (hq.div (h.snd t ht) hp).congr_deriv
    field_simp
    ring

end PDE.Analysis.ODE.Sturm.Solves
