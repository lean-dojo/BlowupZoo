/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallRadialFunction

/-!
# The radial function of the pairing of the fields `Q ψ̄_a + P_a` is smooth

## Motivation

The radial rule for the Gram matrix on the ball of the fields `P_a + Q ψ̄_a` of the certificate
of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the radial function
`inverseRadialFun a b` to be smooth on the line. Is it, and in which form can its derivatives be
bounded?

## The idea

`r` times a frame component of `P_a + Q ψ̄_a` on the meridian is a finite sum of products of a
function of `r` and a function of `θ`. The table part has one term for each coefficient,
`22 c_{k m l} cos β cos 2mβ · Θ_{k,l}(θ)` with `β = arctan (r / 22)`; the part of `Q ψ̄_a` has
the terms of this library's separation of the rows of `Q c`, times `r`. So the radial function is
a finite sum over the pairs of terms of a product of two radial factors and a constant, the
integral of the two angular factors against `sin θ`. Every radial factor is smooth, hence the
sum is. This is the proof of the smoothness of the Gram integrand of `⟨Q ψ̄_a, Q ψ̄_b⟩`, with
the terms of the table added to the index set.

## Main results

* `InverseTerm`, `inverseRadialTerm a k s`, `inverseAngularTerm k s` (one example): the index
  set of the terms and their two factors.
* `inverseYFrame_eq_sum` (one example, all `r`, `θ`): the separation.
* `inverseRadialFun_eq_sum` (one example, all `r`): the radial function as a sum over the pairs
  of terms.
* `contDiff_inverseRadialFun` (one example): the radial function is smooth.
* `abs_integral_ball_inversePairing_sub_le_of_deriv_bounds` (one example, conditional): the
  Gram entry from the node family, with the bounds of the derivatives of orders `64` and `1` of
  `inverseRadialFun a b` on `[0, 32]` as the only hypotheses left.

## Relations

`Expansion.sum_smoothMatrix_mul_combinationFrame`, `Expansion.gramRadialTerm`,
`Expansion.gramAngularTerm`, `Expansion.contDiff_gramRadialTerm`,
`Expansion.continuous_gramAngularTerm`, `Expansion.gramRadialFunction_combination_eq` (the
same statement for `⟨Q ψ̄_a, Q ψ̄_b⟩`, `Forcing/GramIntegral.lean`); level 8's
`integral_sum_mul_sum_mul_sin`, `eval_intermediateTable`, `continuous_thetaMode`;
`evenPsi_combinationFrame_eq`; `abs_integral_ball_inversePairing_sub_le_of_radial`
(`BallRadial.lean`), `sq_mul_integral_inversePairingFun_eq` (`BallRadialFunction.lean`).

## What stays open

The bounds `B` and `D`. With `inverseRadialFun_eq_sum` they are sums over the pairs of terms
of bounds of products of two radial factors (`IteratedDerivBoundOn.mul`, `.sum`): the factors
of the table are trigonometric terms in `arctan (r / 22)`
(`iteratedDerivBoundOn_trigTerms_arctan`), those of `Q ψ̄_a` are
`Expansion.iteratedDerivBoundOn_gramRadialTerm` times `r`. The sums of the weights need the
sums of the absolute values of the coefficients of the stored table, by a kernel check, and
the budgets of the November `Q`; none of this is written.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real Finset CAS.Numerics
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball (compensationSlot evenMode evenRoot
  symmetricMatrixFromSix_apply integral_sum_mul_sum_mul_sin)
open NavierStokes.Nonuniqueness.FiniteRank (thetaMode continuous_thetaMode
  eval_intermediateTable)
open PDE.Analysis.TrigPoly2 (eval_resize)
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.Forcing NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- The index set of the terms of a frame component of `P_a + Q ψ̄_a`: a coefficient `(m, l)` of
the table, or a term `(m, j, mode, n)` of a row of `Q` applied to the eigenfunction. -/
abbrev InverseTerm : Type := (Fin (300 + 1) × Fin 150) ⊕ (Fin 300 × Fin 3 × Fin 1257 × Fin 150)

/-- **The radial factor of a term** of `r` times component `k` of `P_a + Q ψ̄_a`: for a table
coefficient `(m, l)`, `22 cos β · c_{k m l} cos 2mβ` with `β = arctan (r / 22)`; for a term of
`Q ψ̄_a`, `r` times its radial factor `gramRadialTerm`. -/
def inverseRadialTerm (a : Fin 18) (k : Fin 3) (s : InverseTerm) (r : ℝ) : ℝ :=
  Sum.elim
    (fun ml : Fin (300 + 1) × Fin 150 ↦ 22 * cos (arctan (r / 22)) *
      (tableCoeffs inverseTableLayout inverseTableRow a k ml.1 ml.2 *
        cos (2 * (ml.1 : ℕ) * arctan (r / 22))))
    (fun p : Fin 300 × Fin 3 × Fin 1257 × Fin 150 ↦
      r * compensation.gramRadialTerm (fun m : Fin 1257 ↦ (evenMode m).kind)
        (fun m ↦ (evenMode m).degree) evenRoot (fun m ↦ evenCoeff m a) k p r) s

/-- **The angular factor of a term**: the mode `Θ_{k,l}` for a table coefficient `(m, l)`, the
angular factor `gramAngularTerm` for a term of `Q ψ̄_a`. It does not depend on the field. -/
def inverseAngularTerm (k : Fin 3) (s : InverseTerm) (θ : ℝ) : ℝ :=
  Sum.elim (fun ml : Fin (300 + 1) × Fin 150 ↦ thetaMode k ml.2 θ)
    (fun p : Fin 300 × Fin 3 × Fin 1257 × Fin 150 ↦
      compensation.gramAngularTerm (fun m : Fin 1257 ↦ (evenMode m).kind)
        (fun m ↦ (evenMode m).degree) k p θ) s

/-- **The separation of a frame component.** `r` times component `k` of `P_a + Q ψ̄_a` on the
meridian is the sum over the terms of the radial factor times the angular factor, for all `r`
and `θ`. -/
theorem inverseYFrame_eq_sum (a : Fin 18) (r θ : ℝ) (k : Fin 3) :
    inverseYFrame a r θ k =
      ∑ s : InverseTerm, inverseRadialTerm a k s r * inverseAngularTerm k s θ := by
  have h₁ : 2 * 300 ≤ 2 * 700 + 2 * 300 + 6 := by norm_num
  have h₂ : 2 * 150 ≤ 2 * 350 + 2 * 150 + 1 := by norm_num
  have hQ := compensation.sum_smoothMatrix_mul_combinationFrame
    (fun m : Fin 1257 ↦ (evenMode m).kind) (fun m ↦ (evenMode m).degree) evenRoot
    (fun m ↦ evenCoeff m a) k r θ
  rw [evenPsi_combinationFrame_eq a] at hQ
  simp only [Expansion.smoothMatrix, symmetricMatrixFromSix_apply] at hQ
  have hT : 22 * cos (arctan (r / 22)) * (inverseTable a k).eval (arctan (r / 22)) θ =
      ∑ ml : Fin (300 + 1) × Fin 150,
        inverseRadialTerm a k (Sum.inl ml) r * inverseAngularTerm k (Sum.inl ml) θ := by
    rw [inverseTable, eval_resize h₁ h₂, eval_intermediateTable, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [inverseRadialTerm, inverseAngularTerm, Sum.elim_inl]
    ring
  have hP : r * ∑ j, compensation.normalizedEntry (compensationSlot k j) (π * r / (2 * 32)) θ *
        evenRows.frame evenCoeff a r θ j =
      ∑ p : Fin 300 × Fin 3 × Fin 1257 × Fin 150,
        inverseRadialTerm a k (Sum.inr p) r * inverseAngularTerm k (Sum.inr p) θ := by
    rw [hQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [inverseRadialTerm, inverseAngularTerm, Sum.elim_inr]
    ring
  unfold inverseYFrame
  rw [hT, hP]
  exact (Fintype.sum_sum_type
    (fun s : InverseTerm ↦ inverseRadialTerm a k s r * inverseAngularTerm k s θ)).symm

/-- The angular factors of the terms are continuous. -/
theorem continuous_inverseAngularTerm (k : Fin 3) (s : InverseTerm) :
    Continuous (inverseAngularTerm k s) := by
  rcases s with ml | p
  · change Continuous fun θ ↦ thetaMode k ml.2 θ
    exact continuous_thetaMode k ml.2
  · change Continuous fun θ ↦ compensation.gramAngularTerm
      (fun m : Fin 1257 ↦ (evenMode m).kind) (fun m ↦ (evenMode m).degree) k p θ
    exact compensation.continuous_gramAngularTerm _ _ k p

/-- The radial factors of the terms are smooth on the whole line. -/
theorem contDiff_inverseRadialTerm (a : Fin 18) (k : Fin 3) (s : InverseTerm) :
    ContDiff ℝ ∞ (inverseRadialTerm a k s) := by
  have hβ : ContDiff ℝ ∞ fun r : ℝ ↦ arctan (r / 22) :=
    Real.contDiff_arctan.comp (contDiff_id.div_const 22)
  rcases s with ml | p
  · change ContDiff ℝ ∞ fun r : ℝ ↦ 22 * cos (arctan (r / 22)) *
      (tableCoeffs inverseTableLayout inverseTableRow a k ml.1 ml.2 *
        cos (2 * (ml.1 : ℕ) * arctan (r / 22)))
    exact (contDiff_const.mul (Real.contDiff_cos.comp hβ)).mul
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hβ)))
  · change ContDiff ℝ ∞ fun r : ℝ ↦ r * compensation.gramRadialTerm
      (fun m : Fin 1257 ↦ (evenMode m).kind) (fun m ↦ (evenMode m).degree) evenRoot
      (fun m ↦ evenCoeff m a) k p r
    exact contDiff_id.mul (compensation.contDiff_gramRadialTerm _ _ _ _ k p)

/-- **The radial function as a sum over the pairs of terms.** For all `r`,
`inverseRadialFun a b r = ∑_k ∑_{s, t} R^a_{k s}(r) R^b_{k t}(r) ∫₀^π A_{k s} A_{k t} sin θ dθ`
with the radial factors `R` and the angular factors `A` of the terms. -/
theorem inverseRadialFun_eq_sum (a b : Fin 18) (r : ℝ) :
    inverseRadialFun a b r = ∑ k, ∑ s : InverseTerm, ∑ t : InverseTerm,
      inverseRadialTerm a k s r * inverseRadialTerm b k t r *
        ∫ θ in (0 : ℝ)..π, inverseAngularTerm k s θ * inverseAngularTerm k t θ * sin θ := by
  unfold inverseRadialFun
  have hpt (θ : ℝ) : (∑ k, inverseYFrame a r θ k * inverseYFrame b r θ k) * sin θ =
      ∑ k, (∑ s : InverseTerm, inverseRadialTerm a k s r * inverseAngularTerm k s θ) *
        (∑ t : InverseTerm, inverseRadialTerm b k t r * inverseAngularTerm k t θ) * sin θ := by
    rw [Finset.sum_mul]
    simp only [inverseYFrame_eq_sum]
  have hc (k : Fin 3) : Continuous fun θ ↦
      (∑ s : InverseTerm, inverseRadialTerm a k s r * inverseAngularTerm k s θ) *
        (∑ t : InverseTerm, inverseRadialTerm b k t r * inverseAngularTerm k t θ) * sin θ :=
    ((continuous_finsetSum _ fun s _ ↦ (continuous_inverseAngularTerm k s).const_mul _).mul
      (continuous_finsetSum _ fun t _ ↦
        (continuous_inverseAngularTerm k t).const_mul _)).mul continuous_sin
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ,
    intervalIntegral.integral_finsetSum fun k _ ↦ (hc k).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun k _ ↦ integral_sum_mul_sum_mul_sin _ _ _ _
    (continuous_inverseAngularTerm k) (continuous_inverseAngularTerm k)

/-- **The radial function of the pairing of two fields `P_c + Q ψ̄_c` is smooth** on the whole
line. -/
theorem contDiff_inverseRadialFun (a b : Fin 18) : ContDiff ℝ ∞ (inverseRadialFun a b) := by
  rw [show inverseRadialFun a b = _ from funext (inverseRadialFun_eq_sum a b)]
  exact ContDiff.sum fun k _ ↦ ContDiff.sum fun s _ ↦ ContDiff.sum fun t _ ↦
    ((contDiff_inverseRadialTerm a k s).mul (contDiff_inverseRadialTerm b k t)).mul
      contDiff_const

/-- **The Gram entries on the ball of the fields `P_a + Q ψ̄_a` from the node family, with the
bounds of two derivatives of the radial function as the only hypotheses (conditional).** Let
the flag of the kernel be `1` and the test of the table sums pass at all `1280` nodes, and let
`B` and `D` bound the derivatives of orders `64` and `1` of `inverseRadialFun a b` on `[0, 32]`,
with the remainder constant `c` of the rule for them. Then for `a ≤ b` the integral over the
ball of `inversePairing a b` is within
`tabGramErrorOf (1280 (6 / 32² + inverseBallRE) / 2 ^ 65) inverseBallRE inverseBallRho G_aa
G_bb + 2π c` of `G_ab = tabGramValue 18 inverseBallOut a b`. -/
theorem abs_integral_ball_inversePairing_sub_le_of_deriv_bounds
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut p i) = 1)
    (habs : ∀ p < 40, ∀ i < 32, inverseBallAbsOk p i = true) {a b : Fin 18} (hab : a ≤ b)
    {B D c : ℝ}
    (hB : ∀ x ∈ Icc (0 : ℝ) 32, |iteratedDeriv 64 (inverseRadialFun a b) x| ≤ B)
    (hD : ∀ x ∈ Icc (0 : ℝ) 32, |deriv (inverseRadialFun a b) x| ≤ D)
    (hc : 40 * ((32 / 40 / 2 : ℝ) ^ 2 * D * (1 / 10 ^ 29) +
      (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * (B / ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ c) :
    |(∫ y in ball (0 : ℝ^3) 32, inversePairing a b y) - tabGramValue 18 inverseBallOut a b| ≤
      tabGramErrorOf (1280 * (6 * (1 / 32 : ℝ) ^ 2 + inverseBallRE) / 2 ^ 65) inverseBallRE
          inverseBallRho (tabGramValue 18 inverseBallOut a a)
          (tabGramValue 18 inverseBallOut b b) + 2 * π * c :=
  abs_integral_ball_inversePairing_sub_le_of_radial hflags habs hab
    (contDiff_inverseRadialFun a b) (fun _ hr ↦ sq_mul_integral_inversePairingFun_eq a b hr)
    hB hD hc

end NavierStokes.Nonuniqueness.Exact.November
