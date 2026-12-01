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
public import NavierStokes.Unforced.Transfer.StatementsAbstract
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# The right inverse of the linearized sequence problem along an orbit

## Motivation

The fixed point argument of the transfer theorem needs a bounded right inverse of the
problem linearized at the orbit, with a correction of the initial value in a prescribed
dense subspace. Where does it come from? (question `unforced`) This module assembles it from
the spectral dichotomy, for the transfer theorem and for the chain `torus`.

## The idea

The orbit is bounded, so for a large number `k` of steps per period the step length
`L = 1 - e^(-P/k)` is small and the step operators have norm at most `1/4`, because the
bilinear term on a piece has norm at most `4 CK L^(1/4)`. Then the map over one period is a
compact perturbation of an operator of norm at most `e^(-P/4)`. The spectral dichotomy gives
radii `e^(-P/4) < r₁ < r₂ < 1` and a projection of finite rank that splits the map into a
part that decays like `r₁ⁿ` and a part that grows at least like `r₂ⁿ`. Take `Θ` between the
radii and `θ = Θ^(1/k)`, so that `e^(-P/(4k)) < θ < 1`. A section moves the unstable space
into the dense subspace, and the periodic inverse gives the right inverse.

## Main results

* **all** `Breakdown.stepData_of`: if `MonodromyStatement`, `ProfilePieceStatement`,
  `OrbitBoundStatement`, `PieceOperatorStatement`, `PeriodicInverseStatement`,
  `SectionStatement` and `DichotomyHolds` hold, then `StepDataStatement` holds for every
  framework, every orbit, every dense subspace and every `t₀ > 0`.

## Relations

The statements are defined in `NavierStokes.Unforced.Transfer.StatementsFrame`,
`NavierStokes.Unforced.Transfer.StatementsLocal` and
`NavierStokes.Unforced.Transfer.StatementsAbstract`; `Breakdown.DichotomyHolds` in
`NavierStokes.Unforced.Base.Framework`. `NavierStokes.Unforced.Transfer.Exports` closes the
first six hypotheses in `Breakdown.stepData`, which `Breakdown.transferHolds_of_dichotomy`
and `Breakdown.Periodic.baseInverse` of `NavierStokes.Unforced.Torus.BaseInverse` use.

The module uses the shared lemmas `PDE.Analysis.exists_step_count` of
`PDE.Analysis.Scalar.Powers.Basic`.

## What stays open

The spectral dichotomy is a hypothesis here; `Breakdown.dichotomyHolds` of
`NavierStokes.Unforced.Spectral.RealDichotomy` proves it. The orbit is given.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

noncomputable section

namespace Breakdown

namespace StepDataInternal

end StepDataInternal

open StepDataInternal in
/-- Seven propositions imply `StepDataStatement`, the right inverse of the linearized sequence
problem along an orbit. They are `MonodromyStatement`, `ProfilePieceStatement`,
`OrbitBoundStatement`, `PieceOperatorStatement`, `PeriodicInverseStatement`, `SectionStatement` and
`DichotomyHolds`. `StepDataStatement` gives, for every framework `F`, orbit `w` of period `P`, dense
subspace `C'` and `t₀ > 0`, a step count `k > 0` with `MildFramework.stepLength P k ≤ t₀` and
`‖F.stepOp w P k n‖ ≤ 1/4`, a weight `θ` with `e^(-P/(4k)) < θ < 1`, and a bounded right inverse of
the linearized steps whose seed lies in a finite-dimensional space and is mapped into `C'`. -/
theorem stepData_of (h1 : MonodromyStatement) (h2 : ProfilePieceStatement)
    (h3 : OrbitBoundStatement) (h4 : PieceOperatorStatement) (h5 : PeriodicInverseStatement)
    (h6 : SectionStatement) (h7 : DichotomyHolds) : StepDataStatement := by
  intro X _ _ _ F ρ hcomm w P horb C' hdense t₀ ht₀
  obtain ⟨M, hM⟩ := h3 X F ρ w P horb
  have hP : 0 < P := horb.pos
  obtain ⟨k, hk, hLt, hsmall⟩ := exists_step_count P F.CK M t₀ ht₀
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hPk : 0 < P / k := div_pos hP hkpos
  have hLpos : 0 < MildFramework.stepLength P k := by
    show 0 < 1 - Real.exp (-(P / k))
    have : Real.exp (-(P / k)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hL1 : MildFramework.stepLength P k ≤ 1 := by
    show 1 - Real.exp (-(P / k)) ≤ 1
    have := Real.exp_pos (-(P / k))
    linarith
  have hstep : ∀ n, ‖F.stepOp w P k n‖ ≤ 1 / 4 := by
    intro n
    have hB : ‖F.toHeatBilinear.pieceBil (MildFramework.stepLength P k)‖ ≤
        4 * F.CK * (MildFramework.stepLength P k) ^ (1 / 4 : ℝ) :=
      (h4 X F.toHeatBilinear _ hLpos).2.1 hL1
    have hpp : ‖F.profilePiece w P k n‖ ≤ Real.exp (P / k / 4) * M :=
      ((h2 X F ρ hcomm w P horb k hk n).2.2.2.2) M hM
    have hle : ‖F.stepOp w P k n‖ ≤
        2 * (‖F.toHeatBilinear.pieceBil (MildFramework.stepLength P k)‖ *
          ‖F.profilePiece w P k n‖) := by
      unfold MildFramework.stepOp
      rw [norm_smul]
      have := ContinuousLinearMap.le_opNorm
        (F.toHeatBilinear.pieceBil (MildFramework.stepLength P k)) (F.profilePiece w P k n)
      have h2n : ‖(2 : ℝ)‖ = 2 := by norm_num
      rw [h2n]
      linarith
    have hprod : ‖F.toHeatBilinear.pieceBil (MildFramework.stepLength P k)‖ *
          ‖F.profilePiece w P k n‖ ≤
        (4 * F.CK * (MildFramework.stepLength P k) ^ (1 / 4 : ℝ)) *
          (Real.exp (P / k / 4) * M) :=
      mul_le_mul hB hpp (norm_nonneg _) ((norm_nonneg _).trans hB)
    have : 2 * ((4 * F.CK * (MildFramework.stepLength P k) ^ (1 / 4 : ℝ)) *
          (Real.exp (P / k / 4) * M)) < 1 / 4 := by
      have e : 2 * ((4 * F.CK * (MildFramework.stepLength P k) ^ (1 / 4 : ℝ)) *
          (Real.exp (P / k / 4) * M)) =
          2 * (4 * F.CK * (1 - Real.exp (-(P / k))) ^ (1 / 4 : ℝ) * (Real.exp (P / k / 4) * M)) :=
        rfl
      rw [e]
      exact hsmall
    linarith
  obtain ⟨hunit, hinv, hper, hcpt, hT0⟩ := h1 X F ρ hcomm w P horb k hk hstep
  set Mono : X →L[ℝ] X := (ρ.symm.toContinuousLinearEquiv : X →L[ℝ] X) *
    iterProd (stepMap (F.stepOp w P k) (F.stepFree P k) (F.stepEnd P k)) k with hMono
  set T₀ : X →L[ℝ] X := (ρ.symm.toContinuousLinearEquiv : X →L[ℝ] X) *
    ((F.D (Real.exp (-(P / k)))).comp (F.G (MildFramework.stepLength P k))) ^ k with hT₀
  have hb0 : 0 ≤ Real.exp (-(P / 4)) := (Real.exp_pos _).le
  have hb1 : Real.exp (-(P / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨r₁, r₂, K, Pu, hbr₁, hr₁₂, hr₂1, hK, hPP, hPc, hfd, hdec, hgrow, hsurj⟩ :=
    h7 X T₀ (Mono - T₀) (Real.exp (-(P / 4))) (Real.exp (-(P / 4))) 1 hb0 le_rfl hb1 hT0 hcpt
  have hsum : T₀ + (Mono - T₀) = Mono := add_sub_cancel T₀ Mono
  rw [hsum] at hPc hdec hgrow hsurj
  obtain ⟨J, hPJ, hJC⟩ := h6 X Pu C' hPP hfd hdense
  set Θ : ℝ := (r₁ + r₂) / 2 with hΘ
  have hr₁pos : 0 < r₁ := (Real.exp_pos _).trans hbr₁
  have hΘpos : 0 < Θ := by rw [hΘ]; linarith
  have hr₁Θ : r₁ < Θ := by rw [hΘ]; linarith
  have hΘr₂ : Θ < r₂ := by rw [hΘ]; linarith
  set θ : ℝ := Θ ^ ((k : ℝ)⁻¹) with hθ
  have hθpos : 0 < θ := Real.rpow_pos_of_pos hΘpos _
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hθk : θ ^ k = Θ := Real.rpow_inv_natCast_pow hΘpos.le hk0
  have hθ1 : θ < 1 := by
    have : θ ^ k < 1 := by rw [hθk]; linarith
    exact (pow_lt_one_iff_of_nonneg hθpos.le hk0).mp this
  have hbθ : Real.exp (-(P / k)) ^ (1 / 4 : ℝ) < θ := by
    have ha : Real.exp (-(P / k)) ^ (1 / 4 : ℝ) = Real.exp (-(P / k) * (1 / 4)) :=
      (Real.exp_mul _ _).symm
    have hak : (Real.exp (-(P / k)) ^ (1 / 4 : ℝ)) ^ k = Real.exp (-(P / 4)) := by
      rw [ha, ← Real.exp_nat_mul]
      congr 1
      field_simp
    apply lt_of_pow_lt_pow_left₀ k hθpos.le
    rw [hak, hθk]
    linarith
  obtain ⟨R, hR1, hR2⟩ := h5 X (Piece X (MildFramework.stepLength P k)) k ρ (F.stepOp w P k)
    (F.stepFree P k) (F.stepEnd P k) J Pu K r₁ r₂ θ (4 / 3) hk hθpos hunit hinv hper hPP hPc
    hr₁pos.le (by rw [hθk]; exact hr₁Θ) (by rw [hθk]; exact hΘr₂) hdec hgrow hsurj hPJ
  exact ⟨k, θ, hk, hLt.le, hbθ, hθ1, hstep, LinearMap.range (Pu : X →ₗ[ℝ] X), J, R, hfd, hJC,
    hR1, hR2⟩

end Breakdown
