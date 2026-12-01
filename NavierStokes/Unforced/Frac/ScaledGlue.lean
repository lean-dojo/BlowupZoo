/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.ScaledStatements
public import NavierStokes.Unforced.Transfer.Glue

/-!
# Gluing rescaled pieces into one mild solution on `[0, 1)`

## Motivation

The transfer theorem builds its solution step by step: the time `[0, 1)` is cut at the points
`1 - μⁿ`, and each step, rescaled to `[0, 1 - μ]`, is a piece. This module shows that pieces
which are mild solutions and match at their ends glue to a mild solution on `[0, 1)`. It
serves the transfer theorem in the analogue with fractional dissipation
(question `unforced`).

## The idea

On `[1 - μⁿ, 1 - μⁿ⁺¹]` the glued curve is `D(μⁿ)⁻¹ uₙ((t - (1 - μⁿ))/μⁿ)`. By the rescaling
statement a dilated and time-rescaled mild solution is a mild solution, and by the shift
statement it can be moved to start at `1 - μⁿ`. So on each step the glued curve satisfies the
Duhamel formula from the start of the step. The matching condition
`uₙ₊₁(0) = D μ (uₙ(1 - μ))` makes the two descriptions agree at the common end point, which
gives continuity. Induction on `n` with the concatenation statement gives the Duhamel
formula from `0` on `[0, 1 - μⁿ]`, and every `t < 1` lies in such an interval.

## Main results

* **all** `Breakdown.scaledGlue_of`: `ScaledScaleStatement`, `ConcatStatement` and
  `ShiftStatement` imply `ScaledGlueStatement`: for a scaled framework `F`, `0 < μ < 1` and
  pieces `u n` on `[0, 1 - μ]` that are mild solutions with
  `u (n + 1) 0 = F.D μ (u n (1 - μ))`, the curve `F.gluePieces μ u` is a mild solution on
  `[0, 1)`; and for every `t` in `[0, 1)` there are `n` and `s` in `[0, 1 - μ)` with
  `1 - t = μⁿ (1 - s)` and `F.D (1 - t) (F.gluePieces μ u t) = F.D (1 - s) (u n s)`.
* **all** `Breakdown.FracInternal.scaledGlue_upto`: under the same hypotheses, the glued curve
  is continuous and satisfies the Duhamel formula from `0` on `[0, 1 - μⁿ]`, for every `n`.
* **all** `Breakdown.FracInternal.scaledPiece_mildIdentity`: the Duhamel formula of the
  rescaled piece `n` from `1 - μⁿ` on its step.
* **all** `Breakdown.FracInternal.scaledGlue_eq`: under the matching condition, the glued
  curve equals the rescaled piece `n` on the closed step `[1 - μⁿ, 1 - μⁿ⁺¹]`.
* **definition** `Breakdown.FracInternal.scaledGluePiece`: the rescaled piece `n` as a
  function on `ℝ`; it is continuous
  (`Breakdown.FracInternal.scaledGluePiece_continuous`).

## Relations

`Breakdown.ScaledGlueStatement` is defined in `NavierStokes.Unforced.Frac.ScaledStatements`;
the module follows `NavierStokes.Unforced.Transfer.Glue`, which it imports. The theorem is
closed in `NavierStokes.Unforced.Frac.ScaledExports` as `Breakdown.scaledGlue` and is a
hypothesis of `Breakdown.scaledTransferHolds_of`.

## What stays open

The three statements are hypotheses here; `NavierStokes.Unforced.Frac.ScaledExports` supplies
them.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

namespace FracInternal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {κ : ℝ}

def scaledGluePiece (F : ScaledMildFramework X κ) (μ : ℝ) (u : ℕ → Piece X (1 - μ)) (n : ℕ)
    (t : ℝ) : X :=
  F.D (μ ^ n)⁻¹ (extendPiece (u n) ((μ ^ n)⁻¹ * (t - (1 - μ ^ n))))

theorem scaledGluePiece_continuous (F : ScaledMildFramework X κ) (μ : ℝ)
    (u : ℕ → Piece X (1 - μ)) (n : ℕ) : Continuous (scaledGluePiece F μ u n) :=
  (F.D (μ ^ n)⁻¹).continuous.comp
    ((GlueInternal.extendPiece_continuous (u n)).comp
      (continuous_const.mul (continuous_id.sub continuous_const)))

theorem scaledGlue_eq (F : ScaledMildFramework X κ) {μ : ℝ} (u : ℕ → Piece X (1 - μ))
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hmatch : ∀ n, extendPiece (u (n + 1)) 0 = F.D μ (extendPiece (u n) (1 - μ))) (n : ℕ) :
    EqOn (F.gluePieces μ u) (scaledGluePiece F μ u n) (Icc (1 - μ ^ n) (1 - μ ^ (n + 1))) := by
  intro t ht
  have hpn : 0 < μ ^ n := pow_pos hμ0 n
  rcases eq_or_lt_of_le ht.2 with h | h
  · subst h
    have hidx : MildFramework.stepIndex μ (1 - μ ^ (n + 1)) = n + 1 := by
      refine GlueInternal.index_eq hμ0 hμ1 ?_ ?_
      · rw [sub_sub_cancel, pow_succ μ (n + 1)]
        exact mul_lt_of_lt_one_right (pow_pos hμ0 _) hμ1
      · rw [sub_sub_cancel]
    simp only [ScaledMildFramework.gluePieces]
    rw [hidx, sub_self, zero_div, hmatch n, ← ContinuousLinearMap.comp_apply,
      ← F.D_mul _ _ (inv_pos.2 (pow_pos hμ0 _)) hμ0]
    have e1 : (μ ^ (n + 1))⁻¹ * μ = (μ ^ n)⁻¹ := by
      rw [pow_succ]
      field_simp
    have e2 : (μ ^ n)⁻¹ * (1 - μ ^ (n + 1) - (1 - μ ^ n)) = 1 - μ := by
      rw [pow_succ]
      field_simp
      ring
    simp only [scaledGluePiece]
    rw [e1, e2]
  · have hidx : MildFramework.stepIndex μ t = n :=
      GlueInternal.index_eq hμ0 hμ1 (by linarith) (by linarith [ht.1])
    simp only [ScaledMildFramework.gluePieces, scaledGluePiece, hidx, div_eq_inv_mul]

theorem scaledPiece_mildIdentity (F : ScaledMildFramework X κ) (h1 : ScaledScaleStatement)
    (h4 : ShiftStatement) {μ : ℝ} (u : ℕ → Piece X (1 - μ)) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hm : ∀ n, F.IsMildOnIcc (extendPiece (u n)) 0 (1 - μ)) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc (1 - μ ^ n) (1 - μ ^ (n + 1))) :
    F.toHeatBilinear.VarConst (scaledGluePiece F μ u n) (1 - μ ^ n) t := by
  have hpn : 0 < μ ^ n := pow_pos hμ0 n
  have hsc := h1 X κ F (extendPiece (u n)) (μ ^ n)⁻¹ (μ ^ n * (1 - μ)) (inv_pos.2 hpn)
    (mul_nonneg hpn.le (by linarith))
    (by rw [← mul_assoc, inv_mul_cancel₀ hpn.ne', one_mul]; exact hm n)
  rw [h4 X F.toHeatBilinear (scaledGluePiece F μ u n) (1 - μ ^ n) t (1 - μ ^ n), sub_self]
  have hfun : (fun s => scaledGluePiece F μ u n (s + (1 - μ ^ n))) =
      fun s => F.D (μ ^ n)⁻¹ (extendPiece (u n) ((μ ^ n)⁻¹ * s)) := by
    funext s
    simp only [scaledGluePiece, add_sub_cancel_right]
  rw [hfun]
  have h2 := ht.2
  rw [pow_succ] at h2
  have e : μ ^ n * (1 - μ) = μ ^ n - μ ^ n * μ := by ring
  exact hsc.2 (t - (1 - μ ^ n)) ⟨by linarith [ht.1], by linarith⟩

theorem scaledGlue_upto (F : ScaledMildFramework X κ) (h1 : ScaledScaleStatement)
    (h2 : ConcatStatement) (h4 : ShiftStatement) {μ : ℝ} (u : ℕ → Piece X (1 - μ))
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hm : ∀ n, F.IsMildOnIcc (extendPiece (u n)) 0 (1 - μ))
    (hmatch : ∀ n, extendPiece (u (n + 1)) 0 = F.D μ (extendPiece (u n) (1 - μ))) (n : ℕ) :
    ContinuousOn (F.gluePieces μ u) (Icc 0 (1 - μ ^ n)) ∧
      ∀ t ∈ Icc 0 (1 - μ ^ n), F.toHeatBilinear.VarConst (F.gluePieces μ u) 0 t := by
  induction n with
  | zero =>
    simp only [pow_zero, sub_self, Icc_self]
    refine ⟨continuousOn_singleton _ _, ?_⟩
    rintro t rfl
    refine ⟨IntervalIntegrable.refl, ?_⟩
    rw [sub_self, intervalIntegral.integral_same, F.toHeatBilinear.G_zero, add_zero]
    rfl
  | succ n ih =>
    obtain ⟨hc, hd⟩ := ih
    have hpn : 0 < μ ^ n := pow_pos hμ0 n
    have hmono : 1 - μ ^ n ≤ 1 - μ ^ (n + 1) := by
      rw [pow_succ]
      have := mul_lt_of_lt_one_right hpn hμ1
      linarith
    have h0 : (0 : ℝ) ≤ 1 - μ ^ n := by linarith [pow_le_one₀ (n := n) hμ0.le hμ1.le]
    have hEq := scaledGlue_eq F u hμ0 hμ1 hmatch n
    have hcn : ContinuousOn (F.gluePieces μ u) (Icc (1 - μ ^ n) (1 - μ ^ (n + 1))) :=
      (scaledGluePiece_continuous F μ u n).continuousOn.congr hEq
    have hc' : ContinuousOn (F.gluePieces μ u) (Icc 0 (1 - μ ^ (n + 1))) := by
      rw [← Icc_union_Icc_eq_Icc h0 hmono]
      exact hc.union_of_isClosed hcn isClosed_Icc isClosed_Icc
    refine ⟨hc', fun t ht => ?_⟩
    by_cases htn : t ≤ 1 - μ ^ n
    · exact hd t ⟨ht.1, htn⟩
    · replace htn := not_le.mp htn
      have htI : t ∈ Icc (1 - μ ^ n) (1 - μ ^ (n + 1)) := ⟨htn.le, ht.2⟩
      have hp := scaledPiece_mildIdentity F h1 h4 u hμ0 hμ1 hm n t htI
      have hg := GlueInternal.varConst_congr F.toHeatBilinear htn.le
        (fun s hs => (hEq ⟨hs.1, hs.2.trans ht.2⟩).symm) hp
      exact h2 X F.toHeatBilinear _ 0 (1 - μ ^ n) t h0 htn.le
        (hc'.mono (Icc_subset_Icc le_rfl ht.2)) (hd _ ⟨h0, le_rfl⟩) hg

end FracInternal

theorem scaledGlue_of (h1 : ScaledScaleStatement) (h2 : ConcatStatement) (h4 : ShiftStatement) :
    ScaledGlueStatement := by
  intro X _ _ _ κ F μ u hμ0 hμ1 hm hmatch
  have cover : ∀ t ∈ Ico (0 : ℝ) 1, t < 1 - μ ^ (MildFramework.stepIndex μ t + 1) := by
    intro t ht
    linarith [(GlueInternal.index_spec hμ0 hμ1 ht.1 ht.2).1]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht
    have hlt := cover t ht
    have hc := (FracInternal.scaledGlue_upto F h1 h2 h4 u hμ0 hμ1 hm hmatch
      (MildFramework.stepIndex μ t + 1)).1
    refine (hc t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio _, isOpen_Iio, hlt, fun y hy => ⟨hy.2.1, le_of_lt hy.1⟩⟩
  · intro t ht
    exact (FracInternal.scaledGlue_upto F h1 h2 h4 u hμ0 hμ1 hm hmatch
      (MildFramework.stepIndex μ t + 1)).2 t ⟨ht.1, (cover t ht).le⟩
  · intro t ht
    obtain ⟨hs1, hs2⟩ := GlueInternal.index_spec hμ0 hμ1 ht.1 ht.2
    have hpn : 0 < μ ^ MildFramework.stepIndex μ t := pow_pos hμ0 _
    refine ⟨MildFramework.stepIndex μ t,
      (t - (1 - μ ^ MildFramework.stepIndex μ t)) / μ ^ MildFramework.stepIndex μ t,
      ⟨div_nonneg (by linarith) hpn.le, ?_⟩, ?_, ?_⟩
    · rw [div_lt_iff₀ hpn]
      rw [pow_succ] at hs1
      have e : (1 - μ) * μ ^ MildFramework.stepIndex μ t =
          μ ^ MildFramework.stepIndex μ t - μ ^ MildFramework.stepIndex μ t * μ := by ring
      linarith
    · field_simp
      ring
    · simp only [ScaledMildFramework.gluePieces]
      rw [← ContinuousLinearMap.comp_apply, ← F.D_mul _ _ (by linarith [ht.2]) (inv_pos.2 hpn)]
      congr 3
      field_simp
      ring

end Breakdown
