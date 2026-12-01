/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Framework.Ladder.RowV34

/-!
# Raising rows `E5`, `E6` and `E7`

The step propositions of the master induction for the remaining rows. Row `E5` (the tilts by phase):
the previous tilt is zero in growth (`V5GStmt`), the newest tilt in the steer is `arcsin` of the
steer prescription `Z1` or `Zl` times `e^(-ρ)`, a member by the profiles of the design
(`V5_S1_1_stmt`, `V5SlStmt`), and the previous tilt in the blend is bounded by `ε s_l`
(`V5BlStmt`). Row `E6` (the top pair) follows from the linear system with the amplitude matrix
`ampGen (â, b̂)` (`V6Stmt`). Rows `E7A`, `E7G` and `E7psi` follow from already raised rows
(`V7AStmt`, `V7GStmt`, `V7PsiStmt`). The propositions enter the leaves of
`AffineCore.Gauge.Leaves.R06`.
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace MasterRun

open Ladders TimeRegularity BoussinesqBlowup

/-- Step proposition for row `E5` in growth: the previous tilt is laddered with zero size and
amplitudes during growth, and also during the blend for `l ≤ 2`. -/
@[expose] def V5GStmt (run : MasterRun) (D : CSeq) (n l : ℕ) : Prop :=
  1 ≤ l →
    IsLaddered D (n + 1) (run.tIn l) (run.tA l) (run.phi (l - 1)) 0 run.X (fun _ ↦ 0) l ∧
      (l ≤ 2 → IsLaddered D (n + 1) (run.tA l) (run.t1 l) (run.phi (l - 1)) 0 run.X (fun _ ↦ 0) l)

/-- The steer prescription of the first stage:
`sin s_* (1 - η(Γ_1 (t - t_1))) - λ_1 η₂(X_1 (t - t_1) - L_1)`. -/
@[expose] def Z1 (run : MasterRun) (t : ℝ) : ℝ :=
  Real.sin run.P.sStar * (1 - run.P.eta (run.Gam 1 * (t - run.t1 1))) -
    run.lam 1 * run.P.eta2 (run.X 1 * (t - run.t1 1) - run.L 1)

/-- The steer prescription of stage `l`: the horizontal covector component at `t_1` times
`1 - η(Γ_l (t - t_1))`, minus the kick `λ_l ‖ζ_l(t_1)‖ η₂(X_l (t - t_1) - L_l)`. -/
@[expose] def Zl (run : MasterRun) (l : ℕ) (t : ℝ) : ℝ :=
  run.zeta1T1 l * (1 - run.P.eta (run.Gam l * (t - run.t1 l))) -
    run.lam l * run.zetaAbs l (run.t1 l) * run.P.eta2 (run.X l * (t - run.t1 l) - run.L l)

/-- The first steer prescription is a member with the profile constants `ν`, size `z_+` and a single
entry at stage one. -/
@[expose] def V5_S1_1_stmt (run : MasterRun) (n : ℕ) : Prop :=
  LadderMem run.nu n (run.t1 1) (run.tB 1) run.Z1 run.P.zPlus
    (Ladder.ofFn run.X (ampAt 1 ((1 + run.P.Lambda1 * run.P.H2) * run.P.sStar)) 1)

/-- Step proposition for row `E5` in the first steer. -/
@[expose] def V5_S1_2_stmt (run : MasterRun) (H : run.Facts) (C : CSeq) (n : ℕ) : Prop :=
  RowsHold (run.rowSystem H) C n → run.V5_S1_1_stmt (n + 1) →
    IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E5 n C)) (n + 1) (run.t1 1) (run.tB 1)
      (run.phi 1) (6 / 5 * run.P.zPlus) run.X (ampAt 1 run.P.sStar) 1

/-- The steer prescription of stage `l` is a member with the profile constants `ν`. -/
@[expose] def V5Sl1Concl (run : MasterRun) (n l : ℕ) : Prop :=
  LadderMem run.nu n (run.t1 l) (run.tB l) (run.Zl l)
    (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l +
        run.P.cLam * run.W.zetaHi * run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
    (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) * steerWeight run.P.cLam
      run.P.sStar run.varpi l)) l)

/-- Step proposition: the steer prescription of stage `l ≥ 2` is a member. -/
@[expose] def V5Sl1Stmt (run : MasterRun) (n l : ℕ) : Prop :=
  2 ≤ l → run.V5Sl1Concl n l

/-- Step proposition for row `E5` in the steer of stage `l ≥ 2`: from the prescription member, the
`1 / ‖ζ_l‖` row and a smallness condition, the tilt `φ_l` is laddered with size `C_φ ϖ_l`. -/
@[expose] def V5SlStmt (run : MasterRun) (H : run.Facts) (C : CSeq) (n l : ℕ) : Prop :=
  RowsHold (run.rowSystem H) C n → 2 ≤ l → run.V5Sl1Concl (n + 1) l →
    IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E2zeta n C)) (n + 1) (run.tIn l) (run.tB l)
        (fun t ↦ (run.zetaAbs l t)⁻¹) run.W.zetaLo⁻¹ run.X (run.ampE2 l) l →
      2 * hatS (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l +
        run.P.cLam * run.W.zetaHi * run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
          (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
            steerWeight run.P.cLam run.P.sStar run.varpi l)) l) *
        hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l) ≤ 1 / 2 →
      IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E5 n C)) (n + 1) (run.t1 l) (run.tB l)
        (run.phi l) (run.W.Cphi * run.varpi l) run.X
        (ampAt l (steerWeight run.P.cLam run.P.sStar run.varpi l)) l

/-- Step proposition for row `E5` in the blend of stage `l ≥ 3`: the previous tilt is laddered with
size `ε s_l`. -/
@[expose] def V5BlStmt (run : MasterRun) (H : run.Facts) (C : CSeq) (n l : ℕ) : Prop :=
  RowsHold (run.rowSystem H) C n → 3 ≤ l →
    IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E5 n C)) (n + 1) (run.tA l) (run.t1 l)
      (run.phi (l - 1)) (run.eps * run.s l) run.X (ampAt l (run.s l)) l

/-- The coefficient `â = 𝒢_l / (σ_{l-1} ‖ζ_l‖)` of the top pair system. -/
@[expose]
def ahat (run : MasterRun) (l : ℕ) (t : ℝ) : ℝ := run.G l t / (run.sig (l - 1) * run.zetaAbs l t)

/-- The coefficient `b̂ = σ_{l-1} ‖ζ_l‖ sin φ_l` of the top pair system. -/
@[expose] def bhat (run : MasterRun) (l : ℕ) (t : ℝ) : ℝ :=
  run.sig (l - 1) * run.zetaAbs l t * Real.sin (run.phi l t)

/-- The amplitude matrix `ampGen (â, b̂)` is smooth with derivative bounds on the stage window. -/
@[expose] def V6CoeffConcl (run : MasterRun) (C : CSeq) (n l : ℕ) : Prop :=
    ContDiffOn ℝ ∞ (fun t ↦ Layer.ampGen (run.ahat l t) (run.bhat l t))
      (Icc (run.tIn l) (run.tB l)) ∧
      ∀ i ≤ n, ∀ t ∈ Icc (run.tIn l) (run.tB l),
        ‖iteratedDerivWithin i (fun t ↦ Layer.ampGen (run.ahat l t) (run.bhat l t))
          (Icc (run.tIn l) (run.tB l)) t‖ ≤
          MasterPhi.rho run.phiEnv * MasterPhi.E run.phiEnv C i *
            (MasterPhi.rho run.phiEnv * run.X l) ^ (i + 1)

/-- Step proposition: under the rows at order `n`, the amplitude matrix bounds hold. -/
@[expose] def V6CoeffStmt (run : MasterRun) (H : run.Facts) (C : CSeq) (n l : ℕ) : Prop :=
  RowsHold (run.rowSystem H) C n → 1 ≤ l → run.V6CoeffConcl C n l

/-- Step proposition for row `E6`: the amplitude matrix bounds give row `E6` for the top pair at
order `n + 1`. -/
@[expose] def V6Stmt (run : MasterRun) (H : run.Facts) (C : CSeq) (n l : ℕ) : Prop :=
  RowsHold (run.rowSystem H) C n → 1 ≤ l → run.V6CoeffConcl C n l →
    RowE6 run.W (stepSeq C n (MasterPhi.Phi run.phiEnv .E6 n C)) (n + 1) l (run.tIn l) (run.tB l)
      run.X run.Pamp run.Y

/-- Step proposition for row `E7A`: rows `E2zeta` and `E3` at order `n + 1` give row `E7A` there. -/
@[expose] def V7AStmt (run : MasterRun) (H : run.Facts) (C : CSeq) (n l : ℕ) : Prop :=
  RowsHold (run.rowSystem H) C n → 1 ≤ l →
    RowE2zeta run.W (stepSeq C n (MasterPhi.Phi run.phiEnv .E2zeta n C)) (n + 1) l
      (run.tIn l) (run.tB l)
        run.X run.sig run.Gam run.zetaAbs →
      RowE3 run.eps (stepSeq C n (MasterPhi.Phi run.phiEnv .E3 n C)) (n + 1) l
        (run.tIn l) (run.tB l)
          run.X run.sig run.tB run.Pamp →
        RowE7A run.W run.eps (stepSeq C n (MasterPhi.Phi run.phiEnv .E7A n C)) (n + 1) l
          (run.tIn l) (run.tB l) run.X run.sig run.Gam run.Aamp

/-- Step proposition for row `E7G`: rows `E7theta` and `E7A` at order `n + 1` give row `E7G`
there. -/
@[expose] def V7GStmt (run : MasterRun) (H : run.Facts) (C : CSeq) (n l : ℕ) : Prop :=
  RowsHold (run.rowSystem H) C n → 1 ≤ l →
    RowE7theta run.W run.P run.eps (stepSeq C n (MasterPhi.Phi run.phiEnv .E7theta n C)) (n + 1) l
        (run.tIn l) (run.tB l) run.X run.sig run.s run.theta →
      RowE7A run.W run.eps (stepSeq C n (MasterPhi.Phi run.phiEnv .E7A n C)) (n + 1) l
          (run.tIn l) (run.tB l) run.X run.sig run.Gam run.Aamp →
        RowE7G run.W run.eps (stepSeq C n (MasterPhi.Phi run.phiEnv .E7G n C)) (n + 1) l
          (run.tIn l) (run.tB l) run.X run.sig run.Gam run.G

/-- Step proposition for row `E7psi`: rows `E7theta` and `E5` at order `n + 1` give row `E7psi`
there. -/
@[expose] def V7PsiStmt (run : MasterRun) (H : run.Facts) (C : CSeq) (n l : ℕ) : Prop :=
  RowsHold (run.rowSystem H) C n → 1 ≤ l →
    RowE7theta run.W run.P run.eps (stepSeq C n (MasterPhi.Phi run.phiEnv .E7theta n C)) (n + 1) l
        (run.tIn l) (run.tB l) run.X run.sig run.s run.theta →
      RowE5 run.W run.P run.eps (stepSeq C n (MasterPhi.Phi run.phiEnv .E5 n C)) (n + 1) l
          run.tIn run.tA run.t1 run.tB run.X run.s run.varpi run.phi →
        RowE7psi run.P (stepSeq C n (MasterPhi.Phi run.phiEnv .E7psi n C)) (n + 1) l
          (run.tIn l) (run.tB l) run.X run.varpi run.psi

end MasterRun

end AffineCore

end
