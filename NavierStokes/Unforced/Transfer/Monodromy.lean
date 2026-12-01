/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Transfer.StatementsFrame
public import NavierStokes.Unforced.Transfer.StatementsLocal
public import PDE.Analysis.LinearAlgebra.LinearMap

/-!
# The linearized flow over one period is a compact perturbation of a contraction

Cut into `k` steps, the linearized flow over one period is a product of `k` step maps, which differs
by a compact operator from the product of the free steps, of norm at most `e^(-P/4)`.
`Breakdown.monodromy_of` derives this, the proposition `MonodromyStatement`, from
`PieceOperatorStatement`, `CompactPieceStatement` and `ProfilePieceStatement`, when
`‖stepOp n‖ ≤ 1/4` for all `n`. `NavierStokes.Unforced.Transfer.Exports` closes the hypotheses in
`Breakdown.monodromy`, which `Breakdown.stepData` uses.

## Motivation

The spectral dichotomy needs the map that carries a perturbation over one period of the
orbit in the form of a contraction plus a compact operator. Does the linearized flow have
this form? (question `unforced`) The module proves it, for the transfer theorem.

## The idea

On the step `n` the linearized problem is `z = Γ x + A n z`, where `x` is the start value,
`Γ` the free evolution and `A n` twice the bilinear term with the piece of the orbit. If
`‖A n‖ ≤ 1/4`, then `1 - A n` is invertible with inverse of norm at most `4/3`, and the step
map sends `x` to the dilated end value of `z`. The pieces of the orbit repeat after `k` steps
up to the isometry `ρ`, so the step maps repeat up to conjugation by `ρ`. Each step map is
the free step `D μ ∘ G L` plus an operator that contains the end value of the bilinear term,
which is compact. A product of such maps differs from the product of the free steps by a
compact operator. The free step has norm at most `μ^(1/4)`, so `k` of them have norm at most
`e^(-P/4)`.

## Main results

* **all** `Breakdown.monodromy_of`: if `PieceOperatorStatement`, `CompactPieceStatement` and
  `ProfilePieceStatement` hold, then `MonodromyStatement` holds: for every framework, every
  orbit of period `P` and every `k > 0` with `‖stepOp n‖ ≤ 1/4` for all `n`: the operators
  `1 - stepOp n` are invertible with inverses of norm at most `4/3`; the step map of the step
  `n + k` is the conjugate by `ρ` of the step map of the step `n`; the product of `k` step
  maps composed with `ρ⁻¹` differs by a compact operator from `ρ⁻¹ (D μ ∘ G L)ᵏ`; and the
  latter has norm at most `e^(-P/4)`.

The module has no other public declaration; ten private lemmas prepare the proof.

## Relations

The statement is defined in `NavierStokes.Unforced.Transfer.StatementsFrame`, and the step
map `Breakdown.stepMap` in `NavierStokes.Unforced.Transfer.StatementsDefs`.
`NavierStokes.Unforced.Transfer.Exports` closes the hypotheses, and `Breakdown.stepData_of` of
`NavierStokes.Unforced.Transfer.StepData` applies the spectral dichotomy to the result.

## What stays open

The smallness `‖stepOp n‖ ≤ 1/4` is a hypothesis; `Breakdown.stepData_of` obtains it by taking
the number of steps large. Nothing else is assumed beyond the three statements.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def liftPiece (T : ℝ) (e : X ≃ₗᵢ[ℝ] X) : Piece X T →L[ℝ] Piece X T :=
  ContinuousLinearMap.compLeftContinuous ℝ (Icc (0 : ℝ) T) (e.toContinuousLinearEquiv : X →L[ℝ] X)

private theorem liftPiece_apply (T : ℝ) (e : X ≃ₗᵢ[ℝ] X) (f : Piece X T) (t : Icc (0 : ℝ) T) :
    liftPiece T e f t = e (f t) := rfl

private theorem extendPiece_liftPiece {T : ℝ} (hT : 0 ≤ T) (e : X ≃ₗᵢ[ℝ] X) (f : Piece X T) (s : ℝ) :
    extendPiece (liftPiece T e f) s = e (extendPiece f s) := by
  unfold extendPiece
  rw [dite_eq_left hT, dite_eq_left hT, Set.IccExtend_apply, Set.IccExtend_apply]
  rfl

private theorem liftPiece_mul_symm (T : ℝ) (e : X ≃ₗᵢ[ℝ] X) :
    liftPiece T e * liftPiece T e.symm = 1 := by
  ext f t
  simp [liftPiece_apply]

private theorem liftPiece_symm_mul (T : ℝ) (e : X ≃ₗᵢ[ℝ] X) :
    liftPiece T e.symm * liftPiece T e = 1 := by
  ext f t
  simp [liftPiece_apply]

/-- If the step operators are small, the flow over one period is a contraction plus a compact
operator. `PieceOperatorStatement`, `CompactPieceStatement` and `ProfilePieceStatement` give
`MonodromyStatement`: for an orbit of period `P` and `k > 0` with all `‖stepOp n‖ ≤ 1/4`, the
`1 - stepOp n` have inverses of norm at most `4/3`, the step maps repeat after `k` steps up to
conjugation by `ρ`, and `ρ⁻¹` times the product of `k` step maps is `ρ⁻¹ (D μ ∘ G L)ᵏ`, of norm at
most `e^(-P/4)`, plus a compact operator. The proof writes each step map as the free step
`D μ ∘ G L` plus a compact operator, by `CompactPieceStatement`. -/
theorem monodromy_of (h1 : PieceOperatorStatement) (h2 : CompactPieceStatement)
    (h3 : ProfilePieceStatement) : MonodromyStatement := by
  intro X _ _ _ F ρ hc w P ho k hk hA
  have hP := ho.pos
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hPk : 0 < P / k := div_pos hP hkpos
  set μ := Real.exp (-(P / k)) with hμdef
  have hμ0 : 0 < μ := Real.exp_pos _
  have hμ1 : μ < 1 := by rw [hμdef]; exact Real.exp_lt_one_iff.mpr (by linarith)
  set L := MildFramework.stepLength P k with hLdef
  have hL : 0 < L := by simp only [hLdef, MildFramework.stepLength]; linarith
  have hL0 : 0 ≤ L := hL.le
  have hL1 : L ≤ 1 := by simp only [hLdef, MildFramework.stepLength]; linarith
  -- From the hypothesis `h1`: the integral formula `hbil` of the bilinear term on a piece, and
  -- `F.stepFree P k x t = F.G t x`.
  obtain ⟨hbil, -, hfree, -⟩ := h1 X F.toHeatBilinear L hL
  have hU : ∀ n, IsUnit (1 - F.stepOp w P k n) := fun n =>
    isUnit_one_sub_of_norm_lt_one (lt_of_le_of_lt (hA n) (by norm_num))
  have hone : ‖(1 : Piece X L →L[ℝ] Piece X L)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  have hΓ : ∀ x (t : Icc (0 : ℝ) L), F.stepFree P k x t = F.G t x := fun x t => hfree x t
  have hE : ∀ f : Piece X L, F.stepEnd P k f = F.D μ (f ⟨L, hL0, le_rfl⟩) := by
    intro f
    simp only [MildFramework.stepEnd, ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [pieceEnd_apply hL0]
  -- The free step `T₀` is `(F.D μ).comp (F.G L)`. First two parts, by `hA`: `1 - F.stepOp w P k n`
  -- is a unit (`hU`) with inverse of norm at most `4 / 3`.
  set T₀ := (F.D μ).comp (F.G L) with hT₀
  refine ⟨hU, fun n => norm_inverse_one_sub_le_four_thirds hone (hU n) (hA n), ?_, ?_, ?_⟩
  -- Third part: the step map at `n + k` is the one at `n` conjugated by `ρ`. By the hypothesis `h3`
  -- the profile piece at `n + k` is `ρP` of that at `n`.
  · intro n
    set ρP := liftPiece L ρ
    set σP := liftPiece L ρ.symm
    have hpp : F.profilePiece w P k (n + k) = ρP (F.profilePiece w P k n) := by
      ext t
      rw [liftPiece_apply]
      exact (h3 X F ρ hc w P ho k hk n).2.2.2.1 t
    -- So `F.stepOp w P k (n + k) = ρP * F.stepOp w P k n * σP` (`hAk`), and the inverse of
    -- `1 - F.stepOp w P k n` is conjugated in the same way (`hinv`).
    have hAk : F.stepOp w P k (n + k) = ρP * F.stepOp w P k n * σP := by
      ext g t
      simp only [MildFramework.stepOp, mul_apply_eq_comp,
        smul_apply, ContinuousMap.smul_apply]
      rw [liftPiece_apply, ContinuousMap.smul_apply, LinearIsometryEquiv.map_smul]
      congr 1
      have hcomm : ∀ (f : ℝ → X) (a b : ℝ), ρ (∫ s in a..b, f s) = ∫ s in a..b, ρ (f s) :=
        fun f a b => (ρ.toLinearIsometry.intervalIntegral_comp_comm f).symm
      rw [hbil, hbil, hcomm]
      congr 1
      funext s
      rw [hpp, extendPiece_liftPiece hL0, extendPiece_liftPiece hL0]
      show F.K _ _ _ = ρ (F.K _ _ _)
      rw [hc.comm_K, ρ.apply_symm_apply]
    have hc1 : 1 - F.stepOp w P k (n + k) = ρP * (1 - F.stepOp w P k n) * σP := by
      rw [hAk, mul_sub, sub_mul, mul_one, liftPiece_mul_symm]
    have hinv : Ring.inverse (1 - F.stepOp w P k (n + k)) =
        ρP * Ring.inverse (1 - F.stepOp w P k n) * σP := by
      rw [hc1]
      refine inverse_mul_mul_eq_mul_inverse_mul _ _ _ (liftPiece_mul_symm L ρ) (liftPiece_symm_mul L ρ) (hU n) ?_
      rw [← hc1]
      exact hU (n + k)
    -- Also `σP (F.stepFree P k x) = F.stepFree P k (ρ.symm x)` and
    -- `F.stepEnd P k (ρP f) = ρ (F.stepEnd P k f)`. The identity of the step maps follows.
    have hΓσ : ∀ x, σP (F.stepFree P k x) = F.stepFree P k (ρ.symm x) := by
      intro x
      ext t
      rw [liftPiece_apply, hΓ, hΓ]
      apply ρ.injective
      rw [ρ.apply_symm_apply, hc.comm_G, ρ.apply_symm_apply]
    have hEρ : ∀ f, F.stepEnd P k (ρP f) = ρ (F.stepEnd P k f) := by
      intro f
      rw [hE, hE, liftPiece_apply, hc.comm_D]
    ext x
    simp only [stepMap, mul_apply_eq_comp, ContinuousLinearMap.coe_comp,
      Function.comp_apply, hinv, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [hΓσ, hEρ]
  -- Fourth part: `(F.stepEnd P k).comp (F.stepFree P k) = T₀`, and
  -- `(F.stepEnd P k).comp (F.stepOp w P k n)` is compact by the hypothesis `h2`.
  · have hEΓ : (F.stepEnd P k).comp (F.stepFree P k) = T₀ := by
      ext x
      rw [ContinuousLinearMap.comp_apply, hE, hΓ, hT₀, ContinuousLinearMap.comp_apply]
    have hEA : ∀ n, IsCompactOperator ⇑((F.stepEnd P k).comp (F.stepOp w P k n)) := by
      intro n
      have key := ((h2 X F.toHeatBilinear L hL hL1 F.hasCompactKernel
        (F.profilePiece w P k n)).clm_comp (F.D μ)).smul (2 : ℝ)
      have hfun : ⇑((F.stepEnd P k).comp (F.stepOp w P k n)) = (2 : ℝ) • (⇑(F.D μ) ∘
          ⇑((pieceEnd L).comp (F.toHeatBilinear.pieceBil L (F.profilePiece w P k n)))) := by
        funext g
        simp only [MildFramework.stepEnd, MildFramework.stepOp, ContinuousLinearMap.comp_apply,
          Function.comp_apply, smul_apply, Pi.smul_apply, map_smul]
        rfl
      rw [hfun]
      exact key
    -- Each step map minus `T₀` factors through that compact operator (`heq`), so it is compact, and
    -- so is the product of `k` steps minus `T₀ ^ k`.
    have hS : ∀ n, IsCompactOperator
        ⇑(stepMap (F.stepOp w P k) (F.stepFree P k) (F.stepEnd P k) n - T₀) := by
      intro n
      have hR : Ring.inverse (1 - F.stepOp w P k n) =
          1 + F.stepOp w P k n * Ring.inverse (1 - F.stepOp w P k n) := by
        have hy : (1 - F.stepOp w P k n) * Ring.inverse (1 - F.stepOp w P k n) = 1 :=
          Ring.mul_inverse_cancel _ (hU n)
        rw [sub_mul, one_mul] at hy
        exact sub_eq_iff_eq_add.mp hy
      have heq : stepMap (F.stepOp w P k) (F.stepFree P k) (F.stepEnd P k) n - T₀ =
          ((F.stepEnd P k).comp (F.stepOp w P k n)).comp
            ((Ring.inverse (1 - F.stepOp w P k n)).comp (F.stepFree P k)) := by
        rw [← hEΓ]
        ext x
        simp only [stepMap, sub_apply, ContinuousLinearMap.coe_comp,
          Function.comp_apply]
        conv_lhs => rw [hR]
        simp only [add_apply, one_apply_eq_self,
          mul_apply_eq_comp, map_add]
        abel
      rw [heq, ContinuousLinearMap.coe_comp]
      exact (hEA n).comp_clm _
    have hprod := iterProd_sub_pow_compact _ T₀ hS k
    rw [← mul_sub, ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp]
    exact hprod.clm_comp _
  -- Fifth part: `‖T₀‖ ≤ μ ^ (1 / 4 : ℝ)` and `(μ ^ (1 / 4 : ℝ)) ^ k = Real.exp (-(P / 4))`, and
  -- composing with `ρ.symm` does not increase the norm.
  · have hD : ‖F.D μ‖ ≤ μ ^ (1 / 4 : ℝ) :=
      ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg hμ0.le _)
        (fun u => (F.D_norm μ hμ0 u).le)
    have hT : ‖T₀‖ ≤ μ ^ (1 / 4 : ℝ) := by
      calc ‖T₀‖ ≤ ‖F.D μ‖ * ‖F.G L‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ μ ^ (1 / 4 : ℝ) * 1 :=
          mul_le_mul hD (F.G_norm L hL0) (norm_nonneg _) (Real.rpow_nonneg hμ0.le _)
        _ = μ ^ (1 / 4 : ℝ) := mul_one _
    have hρs : ‖(ρ.symm.toContinuousLinearEquiv : X →L[ℝ] X)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
    have hval : (μ ^ (1 / 4 : ℝ)) ^ k = Real.exp (-(P / 4)) := by
      rw [hμdef, ← Real.exp_mul, ← Real.exp_nat_mul]
      congr 1
      field_simp
    calc ‖(ρ.symm.toContinuousLinearEquiv : X →L[ℝ] X) * T₀ ^ k‖
        ≤ ‖(ρ.symm.toContinuousLinearEquiv : X →L[ℝ] X)‖ * ‖T₀ ^ k‖ := norm_mul_le _ _
      _ ≤ 1 * ‖T₀‖ ^ k :=
          mul_le_mul hρs (norm_pow_le' _ hk) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (μ ^ (1 / 4 : ℝ)) ^ k := by
          gcongr
      _ = Real.exp (-(P / 4)) := by rw [one_mul, hval]

end Breakdown
