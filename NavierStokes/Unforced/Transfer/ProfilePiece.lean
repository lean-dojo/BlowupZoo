/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Transfer.StatementsFrame

/-!
# The pieces of a periodic orbit on the steps of self-similar time

## Motivation

The transfer argument cuts the orbit into pieces, one for each step of self-similar time, and
perturbs each piece. What do these pieces satisfy? (question `unforced`) The module proves
their five properties, for the transfer theorem and for the chain `torus`.

## The idea

A step has the length `P/k` in self-similar time. In the original variables, rescaled so
that it starts at time zero with the final time one, it is the interval `[0, L]` with
`L = 1 - e^(-P/k)`. The piece `n` is the orbit in the original variables started at the
self-similar time `n P/k`. It is a mild solution because the orbit in the original variables
is one. The end of the piece `n`, dilated by `e^(-P/k)`, is the start of the piece `n + 1`:
both are the orbit at the self-similar time `(n + 1) P/k`. After `k` steps the orbit has
moved by one period, so the piece `n + k` is the image of the piece `n` under the isometry
`ρ`, which commutes with the dilation. The dilation `D (1 - t)⁻¹` multiplies norms by
`(1 - t)^(-1/4)`, which is at most `e^(P/(4k))` on the step.

## Main results

* **all** `Breakdown.profilePiece_of`: if `OrbitPhysicalStatement` holds, then
  `ProfilePieceStatement` holds: for every framework, every isometry `ρ` that commutes with
  it, every orbit of period `P`, every `k > 0` and every `n`, the piece `profilePiece w P k n`
  has the five properties above; the bound is `‖piece‖ ≤ e^(P/(4k)) M` when `‖w s‖ ≤ M` for
  all `s`.
* **general lemma** `Breakdown.ProfilePiece.Internal.stepLength_pos`,
  `Breakdown.ProfilePiece.Internal.stepLength_lt_one`,
  `Breakdown.ProfilePiece.Internal.one_sub_stepLength`: `0 < L < 1` and `1 - L = e^(-P/k)`.
* **general lemma** `Breakdown.ProfilePiece.Internal.toPiece_apply`: `toPiece T f` has the values of
  `f` when `f` is continuous on `[0, T]`.
* **all** `Breakdown.ProfilePiece.Internal.profilePiece_apply`,
  `Breakdown.ProfilePiece.Internal.extendPiece_profilePiece`: the piece and its extension
  equal the orbit in the original variables on the step.

## Relations

The statement is defined in `NavierStokes.Unforced.Transfer.StatementsFrame` and the piece
`Breakdown.MildFramework.profilePiece` in `NavierStokes.Unforced.Transfer.StatementsDefs`.
`NavierStokes.Unforced.Transfer.Exports` closes the hypothesis in `Breakdown.profilePiece`,
which `Breakdown.monodromy_of`, `Breakdown.stepData_of`, `Breakdown.transferHolds_of` and
`NavierStokes.Unforced.Torus.Main` use. `NavierStokes.Unforced.Frac.ScaledProfilePiece` reuses
the internal lemmas.

## What stays open

Nothing beyond the hypothesis, which `NavierStokes.Unforced.Transfer.OrbitPhysical` proves.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

namespace ProfilePiece.Internal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

theorem stepLength_pos {P : ℝ} {k : ℕ} (hP : 0 < P) (hk : 0 < k) :
    0 < MildFramework.stepLength P k := by
  have h : 0 < P / k := div_pos hP (by exact_mod_cast hk)
  have := Real.exp_lt_exp.mpr (neg_lt_zero.mpr h)
  rw [Real.exp_zero] at this
  simp only [MildFramework.stepLength]
  linarith

theorem stepLength_lt_one (P : ℝ) (k : ℕ) : MildFramework.stepLength P k < 1 := by
  simp only [MildFramework.stepLength]
  linarith [Real.exp_pos (-(P / k))]

theorem one_sub_stepLength (P : ℝ) (k : ℕ) :
    1 - MildFramework.stepLength P k = Real.exp (-(P / k)) := by
  simp [MildFramework.stepLength]

/-- `toPiece T f` has the values of `f` when `f` is continuous on `[0, T]`. -/
theorem toPiece_apply {T : ℝ} {f : ℝ → X} (hf : ContinuousOn f (Icc 0 T)) (t : Icc (0 : ℝ) T) :
    toPiece T f t = f t := by
  have h : Continuous (fun t : Icc (0 : ℝ) T => f t) := continuousOn_iff_continuous_domRestrict.mp hf
  unfold toPiece
  rw [dite_eq_left h]
  rfl

theorem profilePiece_apply (h1 : OrbitPhysicalStatement) (F : MildFramework X) {ρ : X ≃ₗᵢ[ℝ] X}
    {w : ℝ → X} {P : ℝ} (hw : F.IsOrbit ρ w P) (k m : ℕ)
    (t : Icc (0 : ℝ) (MildFramework.stepLength P k)) :
    F.profilePiece w P k m t = F.selfSimilar w (m * (P / k)) t := by
  have hmild := h1 X F w hw.cont hw.flow (m * (P / k))
  have hcont : ContinuousOn (F.selfSimilar w (m * (P / k)))
      (Icc 0 (MildFramework.stepLength P k)) :=
    hmild.1.mono fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 (stepLength_lt_one P k)⟩
  exact toPiece_apply hcont t

theorem extendPiece_profilePiece (h1 : OrbitPhysicalStatement) (F : MildFramework X)
    {ρ : X ≃ₗᵢ[ℝ] X} {w : ℝ → X} {P : ℝ} (hw : F.IsOrbit ρ w P) {k : ℕ} (hk : 0 < k) (m : ℕ)
    (t : ℝ) (ht : t ∈ Icc 0 (MildFramework.stepLength P k)) :
    extendPiece (F.profilePiece w P k m) t = F.selfSimilar w (m * (P / k)) t := by
  have hL := (stepLength_pos hw.pos hk).le
  unfold extendPiece
  rw [dite_eq_left hL, IccExtend_of_mem _ _ ht]
  exact profilePiece_apply h1 F hw k m ⟨t, ht⟩

end ProfilePiece.Internal

open ProfilePiece.Internal in
/-- If `OrbitPhysicalStatement` holds, then `ProfilePieceStatement` holds: five properties of the
pieces `F.profilePiece w P k n` of an orbit `w` of period `P`. For `k > 0` the piece `n` equals
`F.selfSimilar w (n P/k)` on its step and is a mild solution there, `F.D (e^(-P/k))` sends its end
value to the start of the piece `n + 1`, and the piece `n + k` is `ρ` of the piece `n`, where the
isometry `ρ` of the orbit commutes with the framework `F`. Its norm is at most `e^(P/(4k)) M` when
`‖w s‖ ≤ M` for all `s`. -/
theorem profilePiece_of (h1 : OrbitPhysicalStatement) : ProfilePieceStatement := by
  intro X _ _ _ F ρ hρ w P hw k hk n
  have hL := stepLength_pos hw.pos hk
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have happ := profilePiece_apply h1 F hw k
  have hext := extendPiece_profilePiece h1 F hw hk
  refine ⟨happ n, ?_, ?_, ?_, ?_⟩
  · have hmild := h1 X F w hw.cont hw.flow (n * (P / k))
    refine ⟨hmild.1.mono (fun s (hs : s ∈ Icc 0 (MildFramework.stepLength P k)) =>
        ⟨hs.1, lt_of_le_of_lt hs.2 (stepLength_lt_one P k)⟩)
      |>.congr (fun s hs => hext n s hs), ?_⟩
    intro t ht
    have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_lt ht.2 (stepLength_lt_one P k)⟩
    obtain ⟨hi, he⟩ := hmild.2 t ht'
    have heq : EqOn (fun s => F.K (t - s) (F.selfSimilar w (n * (P / k)) s)
        (F.selfSimilar w (n * (P / k)) s))
        (fun s => F.K (t - s) (extendPiece (F.profilePiece w P k n) s)
          (extendPiece (F.profilePiece w P k n) s)) (uIcc 0 t) := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have hs' : s ∈ Icc 0 (MildFramework.stepLength P k) := ⟨hs.1, hs.2.trans ht.2⟩
      simp only [hext n s hs']
    refine ⟨hi.congr (heq.mono uIoc_subset_uIcc), ?_⟩
    rw [hext n t ht, hext n 0 ⟨le_rfl, hL.le⟩, ← intervalIntegral.integral_congr heq]
    exact he
  · have hend : pieceEnd (MildFramework.stepLength P k) (F.profilePiece w P k n) =
        F.profilePiece w P k n ⟨MildFramework.stepLength P k, hL.le, le_rfl⟩ := by
      unfold pieceEnd
      rw [dite_eq_left hL.le]
      rfl
    rw [hend, happ, hext (n + 1) 0 ⟨le_rfl, hL.le⟩]
    simp only [MildFramework.selfSimilar, one_sub_stepLength, Real.log_exp, sub_zero, inv_one,
      Real.log_one, F.D_one, ContinuousLinearMap.id_apply]
    rw [← ContinuousLinearMap.comp_apply, ← F.D_mul _ _ (Real.exp_pos _)
      (inv_pos.mpr (Real.exp_pos _)), mul_inv_cancel₀ (Real.exp_ne_zero _), F.D_one,
      ContinuousLinearMap.id_apply]
    congr 1
    push_cast
    ring
  · intro t
    rw [happ, happ]
    simp only [MildFramework.selfSimilar]
    have harg : ((n + k : ℕ) : ℝ) * (P / k) - Real.log (1 - t) =
        (n * (P / k) - Real.log (1 - t)) + P := by
      push_cast
      field_simp
      ring
    rw [harg, hw.periodic, hρ.comm_D]
  · intro M hM
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    refine (ContinuousMap.norm_le _ (mul_nonneg (Real.exp_pos _).le hM0)).mpr ?_
    intro t
    rw [happ]
    have h1t : Real.exp (-(P / k)) ≤ 1 - (t : ℝ) := by
      rw [← one_sub_stepLength]
      linarith [t.2.2]
    have hpos : 0 < 1 - (t : ℝ) := lt_of_lt_of_le (Real.exp_pos _) h1t
    simp only [MildFramework.selfSimilar]
    rw [F.D_norm _ (inv_pos.mpr hpos)]
    have hinv : (1 - (t : ℝ))⁻¹ ≤ Real.exp (P / k) := by
      have := inv_anti₀ (Real.exp_pos _) h1t
      rwa [← Real.exp_neg, neg_neg] at this
    have hr : ((1 - (t : ℝ))⁻¹) ^ (1 / 4 : ℝ) ≤ Real.exp (P / k / 4) := by
      calc ((1 - (t : ℝ))⁻¹) ^ (1 / 4 : ℝ) ≤ (Real.exp (P / k)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (inv_pos.mpr hpos).le hinv (by norm_num)
        _ = Real.exp (P / k / 4) := by
            rw [← Real.exp_mul]
            ring_nf
    exact mul_le_mul hr (hM _) (norm_nonneg _) (Real.exp_pos _).le

end Breakdown
