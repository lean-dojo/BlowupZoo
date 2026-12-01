/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Frac.ScaledStatements
public import NavierStokes.Unforced.Transfer.StatementsFrame
public import NavierStokes.Unforced.Transfer.StatementsLocal
public import NavierStokes.Unforced.Transfer.StatementsAbstract
public import PDE.Analysis.Scalar.Powers

/-!
# The step data: short steps, the dichotomy and a right inverse of the linearized recursion

## Motivation

The transfer theorem solves a recursion over the steps of the construction. Its linear part
must have a bounded right inverse on bounded sequences, with the correction of the datum in
the given dense subspace. This module assembles that inverse in a `ScaledMildFramework`; it
is the place where the spectral dichotomy enters. It serves the transfer theorem in the
analogue with fractional dissipation (question `unforced`).

## The idea

Choose the number `k` of steps per period so large that the step length `1 - e^{-P/k}` is
below `t₀` and the step operators have norm at most `1/4`: their norm is at most
`2 · 4 CK L^{1/4} · e^{κP/k} M`, with `L` the step length and `M` a bound of the orbit. The
monodromy statement writes the linearized flow over a period as a free part of norm at most
`e^{-κP}` plus a compact operator. The dichotomy, applied with a bound `a < 1` that
dominates `e^{-κP}` and `e^{-κ₀P}`, gives radii `a < r₁ < r₂ < 1` and a projection `Pu` of
finite rank that commutes with the monodromy, with decay like `r₁ⁿ` on its kernel and growth
at least like `r₂ⁿ` on its range. The weight is `θ = ((r₁ + r₂)/2)^{1/k}`. The section
statement gives `J` with values in the dense subspace and `Pu J = Pu`, and the periodic
inverse statement gives the right inverse `R`.

## Main results

* **all** `Breakdown.scaledStepData_of`: `ScaledMonodromyStatement`,
  `ScaledProfilePieceStatement`, `ScaledOrbitBoundStatement`, `PieceOperatorStatement`,
  `PeriodicInverseStatement`, `SectionStatement` and `DichotomyHolds` imply
  `ScaledStepDataStatement`.

## Relations

`Breakdown.ScaledStepDataStatement` is defined in
`NavierStokes.Unforced.Frac.ScaledStatements`; `Breakdown.PeriodicInverseStatement` and
`Breakdown.SectionStatement` in `NavierStokes.Unforced.Transfer.StatementsAbstract`;
`Breakdown.DichotomyHolds` in the folder `Base`. The theorem is closed in
`NavierStokes.Unforced.Frac.ScaledExports` as `Breakdown.scaledStepData`, with
`Breakdown.dichotomyHolds` for the dichotomy, and is used by
`Breakdown.scaledTransferHolds_of` and `NavierStokes.Unforced.Frac.TorusBlowupExports`.

The module uses the shared lemmas `PDE.Analysis.exists_scaled_step_count` of
`PDE.Analysis.Scalar.Powers`.

## What stays open

The seven statements are hypotheses here; `NavierStokes.Unforced.Frac.ScaledExports` supplies
them. The numbers `k` and `θ` are not explicit.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

noncomputable section

namespace Breakdown

namespace FracInternal

end FracInternal

open FracInternal in
theorem scaledStepData_of (h1 : ScaledMonodromyStatement) (h2 : ScaledProfilePieceStatement)
    (h3 : ScaledOrbitBoundStatement) (h4 : PieceOperatorStatement)
    (h5 : PeriodicInverseStatement) (h6 : SectionStatement) (hD : DichotomyHolds) :
    ScaledStepDataStatement := by
  intro X _ _ _ κ hκ F ρ hcomm w P horb C' hdense t₀ ht₀ κ₀ hκ₀
  obtain ⟨M, hM⟩ := h3 X κ hκ F ρ w P horb
  have hP : 0 < P := horb.pos
  obtain ⟨k, hk, hLt, hsmall⟩ := exists_scaled_step_count κ P F.CK M t₀ ht₀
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
    have hpp : ‖F.profilePiece w P k n‖ ≤ Real.exp (κ * (P / k)) * M :=
      ((h2 X κ hκ F ρ hcomm w P horb k hk n).2.2.2.2) M hM
    have hle : ‖F.stepOp w P k n‖ ≤
        2 * (‖F.toHeatBilinear.pieceBil (MildFramework.stepLength P k)‖ *
          ‖F.profilePiece w P k n‖) := by
      unfold ScaledMildFramework.stepOp
      rw [norm_smul]
      have := ContinuousLinearMap.le_opNorm
        (F.toHeatBilinear.pieceBil (MildFramework.stepLength P k)) (F.profilePiece w P k n)
      have h2n : ‖(2 : ℝ)‖ = 2 := by norm_num
      rw [h2n]
      linarith
    have hprod : ‖F.toHeatBilinear.pieceBil (MildFramework.stepLength P k)‖ *
          ‖F.profilePiece w P k n‖ ≤
        (4 * F.CK * (MildFramework.stepLength P k) ^ (1 / 4 : ℝ)) *
          (Real.exp (κ * (P / k)) * M) :=
      mul_le_mul hB hpp (norm_nonneg _) ((norm_nonneg _).trans hB)
    have : 2 * ((4 * F.CK * (MildFramework.stepLength P k) ^ (1 / 4 : ℝ)) *
          (Real.exp (κ * (P / k)) * M)) < 1 / 4 := by
      have e : 2 * ((4 * F.CK * (MildFramework.stepLength P k) ^ (1 / 4 : ℝ)) *
          (Real.exp (κ * (P / k)) * M)) =
          2 * (4 * F.CK * (1 - Real.exp (-(P / k))) ^ (1 / 4 : ℝ) *
            (Real.exp (κ * (P / k)) * M)) :=
        rfl
      rw [e]
      exact hsmall
    linarith
  obtain ⟨hunit, hinv, hper, hcpt, hT0⟩ := h1 X κ hκ F ρ hcomm w P horb k hk hstep
  set Mono : X →L[ℝ] X := (ρ.symm.toContinuousLinearEquiv : X →L[ℝ] X) *
    iterProd (stepMap (F.stepOp w P k) (F.stepFree P k) (F.stepEnd P k)) k with hMono
  set T₀ : X →L[ℝ] X := (ρ.symm.toContinuousLinearEquiv : X →L[ℝ] X) *
    ((F.D (Real.exp (-(P / k)))).comp (F.G (MildFramework.stepLength P k))) ^ k with hT₀
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  set b : ℝ := Real.exp (-(κ * P)) with hb
  have hb0 : 0 ≤ b := (Real.exp_pos _).le
  have hb1 : b < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  set b₀ : ℝ := Real.exp (-(κ₀ * P)) with hb₀
  have hb₀1 : b₀ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  set a : ℝ := max b b₀ with ha
  have hba : b ≤ a := le_max_left _ _
  have hb₀a : b₀ ≤ a := le_max_right _ _
  have ha1 : a < 1 := max_lt hb1 hb₀1
  obtain ⟨r₁, r₂, K, Pu, hbr₁, hr₁₂, hr₂1, hK, hPP, hPc, hfd, hdec, hgrow, hsurj⟩ :=
    hD X T₀ (Mono - T₀) b a 1 hb0 hba ha1 hT0 hcpt
  have hsum : T₀ + (Mono - T₀) = Mono := add_sub_cancel T₀ Mono
  rw [hsum] at hPc hdec hgrow hsurj
  obtain ⟨J, hPJ, hJC⟩ := h6 X Pu C' hPP hfd hdense
  set Θ : ℝ := (r₁ + r₂) / 2 with hΘ
  have hr₁pos : 0 < r₁ := ((Real.exp_pos _).trans_le hba).trans hbr₁
  have hΘpos : 0 < Θ := by rw [hΘ]; linarith
  have hr₁Θ : r₁ < Θ := by rw [hΘ]; linarith
  have hΘr₂ : Θ < r₂ := by rw [hΘ]; linarith
  set θ : ℝ := Θ ^ ((k : ℝ)⁻¹) with hθ
  have hθpos : 0 < θ := Real.rpow_pos_of_pos hΘpos _
  have hθk : θ ^ k = Θ := Real.rpow_inv_natCast_pow hΘpos.le hk0
  have hθ1 : θ < 1 := by
    have : θ ^ k < 1 := by rw [hθk]; linarith
    exact (pow_lt_one_iff_of_nonneg hθpos.le hk0).mp this
  have hbθ : Real.exp (-(P / k)) ^ κ < θ := by
    have hx : Real.exp (-(P / k)) ^ κ = Real.exp (-(P / k) * κ) :=
      (Real.exp_mul _ _).symm
    have hkk : (k : ℝ) * (-(P / k) * κ) = -(κ * P) := by
      field_simp
    have hak : (Real.exp (-(P / k)) ^ κ) ^ k = b := by
      rw [hx, ← Real.exp_nat_mul, hkk]
    apply lt_of_pow_lt_pow_left₀ k hθpos.le
    rw [hak, hθk]
    linarith
  have hθ₁θ : Real.exp (-(P / k)) ^ κ₀ < θ := by
    have hx : Real.exp (-(P / k)) ^ κ₀ = Real.exp (-(P / k) * κ₀) :=
      (Real.exp_mul _ _).symm
    have hkk : (k : ℝ) * (-(P / k) * κ₀) = -(κ₀ * P) := by
      field_simp
    have hak : (Real.exp (-(P / k)) ^ κ₀) ^ k = b₀ := by
      rw [hx, ← Real.exp_nat_mul, hkk]
    apply lt_of_pow_lt_pow_left₀ k hθpos.le
    rw [hak, hθk]
    linarith
  obtain ⟨R, hR1, hR2⟩ := h5 X (Piece X (MildFramework.stepLength P k)) k ρ (F.stepOp w P k)
    (F.stepFree P k) (F.stepEnd P k) J Pu K r₁ r₂ θ (4 / 3) hk hθpos hunit hinv hper hPP hPc
    hr₁pos.le (by rw [hθk]; exact hr₁Θ) (by rw [hθk]; exact hΘr₂) hdec hgrow hsurj hPJ
  exact ⟨k, θ, hk, hLt.le, hbθ, hθ₁θ, hθ1, hstep, LinearMap.range (Pu : X →ₗ[ℝ] X), J, R, hfd,
    hJC, hR1, hR2⟩

end Breakdown
