/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Framework.Ladder.RowV1

/-!
# Raising rows `E2rho` and `E2zeta`: the covector lengths

The step of the master induction for rows `E2rho` and `E2zeta` of Proposition 4.11, the ladder
bounds on the log lengths `ρ_q` and the lengths `‖ζ_q‖`. The right-hand side `Vrho q` of the
equation of `ρ_q` is a sum of products of a vorticity amplitude with `sin (2 ϑ_q)` or
`sin (2 θ_{p,q})`, a ladder member by the rows and the composition and product rules (`V2_1`,
`V2_2`, `V2_3_stmt`). Integrating gives row `E2rho`, and composing with `exp` gives row `E2zeta`
(`V2_5_stmt`). The `..._stmt` definitions state the steps as propositions, used by the leaf
statements of `AffineCore.Gauge.Leaves.R06`.
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace MasterRun

open Ladders TimeRegularity

/-- Ladder amplitudes of row `E2`: `Γ_q / X_j` times the clock quotient `σ_{q-1} / σ_{j-1}` for
`j ≥ q`. -/
@[expose] def ampE2 (run : MasterRun) (q j : ℕ) : ℝ :=
  if q ≤ j then run.Gam q / run.X j * clockQuot run.sig (q - 1) j else 0

/-- The `E2` amplitudes are nonnegative. -/
theorem ampE2_nonneg (run : MasterRun) (H : run.Facts) (q j : ℕ) : 0 ≤ run.ampE2 q j :=
  ite_nonneg (mul_nonneg (div_nonneg (H.Gam_nonneg q) (H.X_pos j).le) (run.clockQuot_nonneg H _ _))

/-- From row `E2rho` at order `n`: `ρ_q` is a member with size `ρ+`. -/
theorem memE2rho {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 1 ≤ l) (hq : 2 ≤ q) (hql : q ≤ l) :
    LadderMem C n (run.tIn l) (run.tB l) (run.rho q) run.W.rhoPlus
      (Ladder.ofFn run.X (run.ampE2 q) l) :=
  (hI .E2rho l hl q hq hql).ladderMem (run.tIn_lt_tB H hl) (fun j _ ↦ run.ampE2_nonneg H q j)
    (fun j _ ↦ H.X_pos j)

/-- From row `E2zeta` at order `n`: `‖ζ_q‖` and `1 / ‖ζ_q‖` are members with sizes `ζ_hi` and
`ζ_lo⁻¹`. -/
theorem memE2zeta {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 1 ≤ l) (hq : 2 ≤ q) (hql : q ≤ l) :
    LadderMem C n (run.tIn l) (run.tB l) (run.zetaAbs q) run.W.zetaHi
      (Ladder.ofFn run.X (run.ampE2 q) l) ∧
      LadderMem C n (run.tIn l) (run.tB l) (fun t ↦ (run.zetaAbs q t)⁻¹) run.W.zetaLo⁻¹
        (Ladder.ofFn run.X (run.ampE2 q) l) :=
  ⟨(hI .E2zeta l hl q hq hql).1.ladderMem (run.tIn_lt_tB H hl) (fun j _ ↦ run.ampE2_nonneg H q j)
      (fun j _ ↦ H.X_pos j),
    (hI .E2zeta l hl q hq hql).2.ladderMem (run.tIn_lt_tB H hl) (fun j _ ↦ run.ampE2_nonneg H q j)
      (fun j _ ↦ H.X_pos j)⟩

/-- `sin (2 ϑ_q)` is a member with the `bell` constants, when `4 T1 ≤ 1`. -/
theorem V2_1 {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hq : 2 ≤ q) (hql : q ≤ l)
    (h4T : 4 * run.T1 l q ≤ 1) :
    LadderMem C.bell n (run.tIn l) (run.tB l) (fun t ↦ Real.sin (2 * run.vartheta q t))
      (2 * (run.W.Cvth * run.s q)) (Ladder.ofFn run.X (fun j ↦ 2 * run.ampE1 q j) l) := by
  have hl : 1 ≤ l := by omega
  have h2 : LadderMem C n (run.tIn l) (run.tB l) (fun t ↦ 2 * run.vartheta q t)
      (2 * (run.W.Cvth * run.s q))
      (Ladder.ofFn run.X (fun j ↦ 2 * run.ampE1 q j) l) :=
    ((memE1 hI hl hq hql).const_mul_nonneg zero_le_two).ladder_congrL
      (Ladder.WF_ofFn (fun j _ ↦ mul_nonneg zero_le_two (run.ampE1_nonneg H q j))
        (fun j _ ↦ H.X_pos j))
      (fun k ↦ Ladder.L_scale_ofFn _ _ _ _ _)
  have hT : (Ladder.ofFn run.X (fun j ↦ 2 * run.ampE1 q j) l).ampSum ≤ 2 * run.T1 l q := by
    rw [Ladder.ampSum, ← Ladder.L_scale_ofFn, Ladder.L_scale]
    exact mul_le_mul_of_nonneg_left (le_hatS_right _ _) zero_le_two
  exact h2.sin_small hT (by linarith) fun _ ht ↦ Real.abs_sin_le_abs.trans (h2.size_abs ht)

/-- `sin (2 θ_{p,q})` is a member with the `bell` constants, under the matching smallness. -/
theorem V2_2 {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q p : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hql : q ≤ l) (hp : 1 ≤ p) (hpq : p + 2 ≤ q)
    (h4T : 4 * hatS ((1 + run.eps) * run.W.Cvth * run.s (p + 1))
      (Ladder.ofFn run.X (run.ampE7theta p q) l) ≤ 1) :
    LadderMem C.bell n (run.tIn l) (run.tB l) (fun t ↦ Real.sin (2 * run.theta p q t))
      (2 * ((1 + run.eps) * run.W.Cvth * run.s (p + 1)))
      (Ladder.ofFn run.X (fun j ↦ 2 * run.ampE7theta p q j) l) := by
  have hl : 1 ≤ l := by omega
  have h2 : LadderMem C n (run.tIn l) (run.tB l) (fun t ↦ 2 * run.theta p q t)
      (2 * ((1 + run.eps) * run.W.Cvth * run.s (p + 1)))
      (Ladder.ofFn run.X (fun j ↦ 2 * run.ampE7theta p q j) l) :=
    ((memE7theta hI hl hp (by omega) hql).const_mul_nonneg zero_le_two).ladder_congrL
      (Ladder.WF_ofFn (fun j _ ↦ mul_nonneg zero_le_two (run.ampE7theta_nonneg H p q j))
        (fun j _ ↦ H.X_pos j))
      (fun k ↦ Ladder.L_scale_ofFn _ _ _ _ _)
  have hT : (Ladder.ofFn run.X (fun j ↦ 2 * run.ampE7theta p q j) l).ampSum ≤
      2 * hatS ((1 + run.eps) * run.W.Cvth * run.s (p + 1))
        (Ladder.ofFn run.X (run.ampE7theta p q) l) := by
    rw [Ladder.ampSum, ← Ladder.L_scale_ofFn, Ladder.L_scale]
    exact mul_le_mul_of_nonneg_left (le_hatS_right _ _) zero_le_two
  exact h2.sin_small hT (by linarith) fun _ ht ↦ Real.abs_sin_le_abs.trans (h2.size_abs ht)

/-- Size bound of the `sin (2 θ_{p,q})` member. -/
@[expose] def T22 (run : MasterRun) (l p q : ℕ) : ℝ :=
  hatS (2 * ((1 + run.eps) * run.W.Cvth * run.s (p + 1)))
    (Ladder.ofFn run.X (fun j ↦ 2 * run.ampE7theta p q j) l)

/-- Size bound of the `sin (2 ϑ_q)` member. -/
@[expose] def T21 (run : MasterRun) (l q : ℕ) : ℝ :=
  hatS (2 * (run.W.Cvth * run.s q)) (Ladder.ofFn run.X (fun j ↦ 2 * run.ampE1 q j) l)

/-- Ladder amplitudes of `Vrho q`. -/
@[expose] def ampVrho (run : MasterRun) (l q j : ℕ) : ℝ :=
  (1 / 2) * ((∑ s : Fin 2, (∏ s' ∈ Finset.univ.erase s, ![run.TOm l (q - 1), run.T21 l q] s') *
      ![run.ampE4 (q - 1), fun j ↦ 2 * run.ampE1 q j] s j) +
    ∑ p ∈ Finset.Icc 1 (q - 2), ∑ s : Fin 2,
      (∏ s' ∈ Finset.univ.erase s, ![run.TOm l p, run.T22 l p q] s') *
        ![run.ampE4 p, fun j ↦ 2 * run.ampE7theta p q j] s j)

/-- Size bound of `Vrho q`. -/
@[expose] def SVrho (run : MasterRun) (q : ℕ) : ℝ :=
  (1 / 2) * (run.W.CW * run.sig (q - 1) * (2 * (run.W.Cvth * run.s q)) +
    ∑ p ∈ Finset.Icc 1 (q - 2),
      run.W.CW * run.sig p * (2 * ((1 + run.eps) * run.W.Cvth * run.s (p + 1))))

/-- The right-hand side of the equation of `ρ_q`. -/
@[expose] def Vrho (run : MasterRun) (q : ℕ) (t : ℝ) : ℝ :=
  (1 / 2) * (run.Omega (q - 1) t * Real.sin (2 * run.vartheta q t)) +
    (1 / 2) * ∑ p ∈ Finset.Icc 1 (q - 2), run.Omega p t * Real.sin (2 * run.theta p q t)

/-- Step proposition: under the rows at order `n` and the smallness, `Vrho q` is a member with the
convolution constants. -/
@[expose] def V2_3_stmt (run : MasterRun) (H : run.Facts) (C : CSeq) (n l q : ℕ) : Prop :=
  RowsHold (run.rowSystem H) C n → 1 ≤ l → 2 ≤ q → q ≤ l →
    4 * run.T1 l q ≤ 1 →
    (∀ p, 1 ≤ p → p + 2 ≤ q →
      4 * hatS ((1 + run.eps) * run.W.Cvth * run.s (p + 1))
        (Ladder.ofFn run.X (run.ampE7theta p q) l) ≤ 1) →
    LadderMem (CSeq.convN ![C, C.bell]) n (run.tIn l) (run.tB l) (run.Vrho q) (run.SVrho q)
      (Ladder.ofFn run.X (run.ampVrho l q) l)

/-- The smallness of the size bounds for the composition rule. -/
@[expose] def V2SmallStmt (run : MasterRun) (l q : ℕ) : Prop :=
  4 * run.T1 l q ≤ 1 ∧ ∀ p, 1 ≤ p → p + 2 ≤ q →
    4 * hatS ((1 + run.eps) * run.W.Cvth * run.s (p + 1))
      (Ladder.ofFn run.X (run.ampE7theta p q) l) ≤ 1

/-- The high-stage inequality of the step: `ampVrho_j / X_j ≤ r ampE2_j` for `q < j ≤ l`. -/
@[expose] def V2_7_stmt (run : MasterRun) (l q : ℕ) (r : ℝ) : Prop :=
  ∀ j : ℕ, q < j → j ≤ l → run.ampVrho l q j / run.X j ≤ r * run.ampE2 q j

/-- The low-stage inequality of the step. -/
@[expose] def V2_8_stmt (run : MasterRun) (l q : ℕ) (r : ℝ) : Prop :=
  (run.SVrho q + ∑ j ∈ Finset.range (q + 1), run.ampVrho l q j) / run.X q ≤ r * run.ampE2 q q

/-- Step proposition for row `E2rho`: if `Vrho q` is a member and the two inequalities hold with
`0 ≤ r ≤ ρ`, then `ρ_q` satisfies row `E2rho` at order `n + 1`. -/
@[expose] def V2_9_stmt (run : MasterRun) (H : run.Facts) (C : CSeq) (n l q : ℕ) (r : ℝ) : Prop :=
  RowsHold (run.rowSystem H) C n → 1 ≤ l → 2 ≤ q → q ≤ l →
    LadderMem (CSeq.convN ![C, C.bell]) n (run.tIn l) (run.tB l) (run.Vrho q) (run.SVrho q)
        (Ladder.ofFn run.X (run.ampVrho l q) l) →
      run.V2_7_stmt l q r → run.V2_8_stmt l q r →
      0 ≤ r → r ≤ MasterPhi.rho run.phiEnv →
      IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E2rho n C)) (n + 1) (run.tIn l) (run.tB l)
        (run.rho q) run.W.rhoPlus run.X (run.ampE2 q) l

/-- Step proposition for row `E2zeta`: row `E2rho` at order `n + 1` gives row `E2zeta` there for
`‖ζ_q‖` and `1 / ‖ζ_q‖`. -/
@[expose] def V2_5_stmt (run : MasterRun) (H : run.Facts) (C : CSeq) (n l q : ℕ) : Prop :=
  1 ≤ l → 2 ≤ q → q ≤ l → RowsHold (run.rowSystem H) C n →
    IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E2rho n C)) (n + 1) (run.tIn l) (run.tB l)
        (run.rho q) run.W.rhoPlus run.X (run.ampE2 q) l →
      IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E2zeta n C)) (n + 1) (run.tIn l) (run.tB l)
          (run.zetaAbs q) run.W.zetaHi run.X (run.ampE2 q) l ∧
        IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E2zeta n C)) (n + 1)
          (run.tIn l) (run.tB l)
          (fun t ↦ (run.zetaAbs q t)⁻¹) run.W.zetaLo⁻¹ run.X (run.ampE2 q) l

end MasterRun

end AffineCore

end
