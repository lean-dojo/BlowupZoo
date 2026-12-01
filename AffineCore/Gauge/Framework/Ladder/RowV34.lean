/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Framework.Ladder.RowV2

/-!
# Raising rows `E4` and `E3`: vorticities and amplitudes

The steps of the master induction for row `E4` (the vorticity amplitudes `Ω_p` of the landed layers)
and row `E3` (their amplitudes `P_q = -Θ_q`). The vorticity solves `Ω_p' = -A_p sin φ_p`: the tilt
`φ_p` is a ladder member in growth and blend and in the steer (`V3_1_stmt`), so is `sin φ_p`
(`V3_2_stmt`), so is the right-hand side `VOm p` by the product rule (`V3_4_stmt`), and integrating
gives row `E4` (`V3_9_stmt`). The amplitude solves `P_q' = -N_q⁻¹ 𝒢_q ‖ζ_q‖⁻¹ Ω_q`: with the
effective gradient `𝒢_q` laddered along a profile `IsGProfile` (`memE7G`), the right-hand side
`VP q` is a member (`V4_1_stmt`), and integrating gives row `E3` (`V4_9_stmt`). The `..._stmt`
definitions are propositions, used by the leaf statements of `AffineCore.Gauge.Leaves.R06`.
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace MasterRun

open Ladders TimeRegularity

/-- Ladder amplitudes of row `E7A` for the gradient amplitudes. -/
@[expose] def ampE7A (run : MasterRun) (q j : ℕ) : ℝ :=
  if q ≤ j then
    TimeRegularity.cSharpA run.W * run.sig q ^ 2 *
      ((if 2 ≤ q then run.Gam q / run.X j * clockQuot run.sig (q - 1) j else 0) +
        run.sig (q - 1) / run.sig q * clockQuotPlus run.sig q j)
  else 0

/-- The `E7A` amplitudes are nonnegative. -/
theorem ampE7A_nonneg (run : MasterRun) (H : run.Facts) (q j : ℕ) : 0 ≤ run.ampE7A q j := by
  unfold MasterRun.ampE7A
  refine MasterRun.ite_nonneg (mul_nonneg (mul_nonneg (run.cSharpA_nonneg H) (sq_nonneg _))
    (add_nonneg (MasterRun.ite_nonneg ?_) ?_))
  · exact mul_nonneg (div_nonneg (H.Gam_nonneg q) (H.X_pos j).le) (run.clockQuot_nonneg H _ _)
  · exact mul_nonneg (div_nonneg (H.sig_pos _).le (H.sig_pos _).le) (run.clockQuotPlus_nonneg H _ _)

/-- Ladder amplitudes of row `E3`: `(1 + 2ε) P_q(t_b) (σ_{q-1}/σ_q)` times the clock quotient for
`j ≥ q`. -/
@[expose] def ampE3 (run : MasterRun) (q j : ℕ) : ℝ :=
  if q ≤ j then
    (1 + 2 * run.eps) * run.Pamp q (run.tB q) * (run.sig (q - 1) / run.sig q) *
        clockQuotPlus run.sig q j
  else 0

/-- The amplitude `x` placed at stage `l` and zero elsewhere. -/
@[expose] def ampAt (l : ℕ) (x : ℝ) (j : ℕ) : ℝ := if j = l then x else 0

/-- From row `E7A`: `A_q` is a member with size `(1 + ε) σ_q²`. -/
theorem memE7A {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hq : 1 ≤ q) (hql : q + 1 ≤ l) :
    LadderMem C n (run.tIn l) (run.tB l) (run.Aamp q) ((1 + run.eps) * run.sig q ^ 2)
      (Ladder.ofFn run.X (run.ampE7A q) l) :=
  have hl : 1 ≤ l := by omega
  (hI .E7A l hl q hq hql).ladderMem (run.tIn_lt_tB H hl)
    (fun j _ ↦ by
      refine ite_nonneg (mul_nonneg (mul_nonneg (run.cSharpA_nonneg H) (sq_nonneg _))
          (add_nonneg (ite_nonneg ?_) ?_))
      · exact mul_nonneg (div_nonneg (H.Gam_nonneg q) (H.X_pos j).le) (run.clockQuot_nonneg H _ _)
      · exact mul_nonneg (div_nonneg (H.sig_pos _).le (H.sig_pos _).le)
            (run.clockQuotPlus_nonneg H _ _))
    (fun j _ ↦ H.X_pos j)

/-- From row `E3`: `P_q` is a member with size `(1 + 2ε) P_q(t_b)`. -/
theorem memE3 {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hq : 1 ≤ q) (hql : q + 1 ≤ l) :
    LadderMem C n (run.tIn l) (run.tB l) (run.Pamp q) ((1 + 2 * run.eps) * run.Pamp q (run.tB q))
      (Ladder.ofFn run.X (run.ampE3 q) l) :=
  have hl : 1 ≤ l := by omega
  (hI .E3 l hl q hq hql).ladderMem (run.tIn_lt_tB H hl)
    (fun _ _ ↦
      ite_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (add_nonneg zero_le_one (mul_nonneg zero_le_two H.eps_nonneg))
      (H.P_end_nonneg q hq)) (div_nonneg (H.sig_pos _).le (H.sig_pos _).le))
        (run.clockQuotPlus_nonneg H _ _)))
    (fun j _ ↦ H.X_pos j)

/-- Ladder amplitudes of the tilt `φ_p` in growth and blend. -/
@[expose] def ampPhiGB (run : MasterRun) (l p j : ℕ) : ℝ :=
  (if 3 ≤ l then ampAt l (run.s l) j else 0) + (if p + 1 < l then run.ampE7theta p (l - 1) j else 0)

/-- Size of the tilt `φ_p` in growth and blend. -/
@[expose] def sizePhiGB (run : MasterRun) (l p : ℕ) : ℝ :=
  (if 3 ≤ l then run.eps * run.s l else 0) +
    (if p + 1 < l then (1 + run.eps) * run.W.Cvth * run.s (p + 1) else 0)

/-- Ladder amplitudes of the tilt `φ_p` in the steer. -/
@[expose] def ampPhiS (run : MasterRun) (l p j : ℕ) : ℝ :=
  ampAt l (steerWeight run.P.cLam run.P.sStar run.varpi l) j + run.ampE7theta p l j

/-- Size of the tilt `φ_p` in the steer: `C_φ ϖ_l + (1 + ε) C_ϑ s_{p+1}`. -/
@[expose] def sizePhiS (run : MasterRun) (l p : ℕ) : ℝ :=
  run.W.Cphi * run.varpi l + (1 + run.eps) * run.W.Cvth * run.s (p + 1)

/-- The tilt `φ_p` is a member on growth and blend and on the steer, with these sizes and
ladders. -/
@[expose] def V3_1_concl (run : MasterRun) (C : CSeq) (n l p : ℕ) : Prop :=
  LadderMem C n (run.tIn l) (run.t1 l) (run.phi p) (run.sizePhiGB l p)
      (Ladder.ofFn run.X (run.ampPhiGB l p) l) ∧
    LadderMem C n (run.t1 l) (run.tB l) (run.phi p) (run.sizePhiS l p)
      (Ladder.ofFn run.X (run.ampPhiS l p) l)

/-- Step proposition: under the rows at order `n`, the tilts are members as in `V3_1_concl`. -/
@[expose] def V3_1_stmt (run : MasterRun) (H : run.Facts) (C : CSeq) (n l p : ℕ) : Prop :=
  RowsHold (run.rowSystem H) C n → 2 ≤ l → 1 ≤ p → p + 1 ≤ l → run.V3_1_concl C n l p

/-- Smallness of the tilt sizes for the composition rule. -/
@[expose] def V3SmallStmt (run : MasterRun) (l p : ℕ) : Prop :=
  2 * hatS (run.sizePhiGB l p) (Ladder.ofFn run.X (run.ampPhiGB l p) l) ≤ 1 ∧
    2 * hatS (run.sizePhiS l p) (Ladder.ofFn run.X (run.ampPhiS l p) l) ≤ 1

/-- `sin φ_p` is a member with the `bell` constants on both phases. -/
@[expose] def V3_2_concl (run : MasterRun) (C : CSeq) (n l p : ℕ) : Prop :=
  LadderMem C.bell n (run.tIn l) (run.t1 l) (fun t ↦ Real.sin (run.phi p t)) (run.sizePhiGB l p)
      (Ladder.ofFn run.X (run.ampPhiGB l p) l) ∧
    LadderMem C.bell n (run.t1 l) (run.tB l) (fun t ↦ Real.sin (run.phi p t)) (run.sizePhiS l p)
      (Ladder.ofFn run.X (run.ampPhiS l p) l)

/-- Step proposition: the tilt members and the smallness give the `sin φ_p` members. -/
@[expose] def V3_2_stmt (run : MasterRun) (C : CSeq) (n l p : ℕ) : Prop :=
  2 ≤ l → 1 ≤ p → p + 1 ≤ l → run.V3_1_concl C n l p → run.V3SmallStmt l p →
    run.V3_2_concl C n l p

/-- Size bound of the `A_p` member. -/
@[expose] def TA (run : MasterRun) (l p : ℕ) : ℝ :=
  hatS ((1 + run.eps) * run.sig p ^ 2) (Ladder.ofFn run.X (run.ampE7A p) l)

/-- Size bound of the tilt in growth and blend. -/
@[expose] def TphiGB (run : MasterRun) (l p : ℕ) : ℝ :=
  hatS (run.sizePhiGB l p) (Ladder.ofFn run.X (run.ampPhiGB l p) l)

/-- Size bound of the tilt in the steer. -/
@[expose] def TphiS (run : MasterRun) (l p : ℕ) : ℝ :=
  hatS (run.sizePhiS l p) (Ladder.ofFn run.X (run.ampPhiS l p) l)

/-- Ladder amplitudes of `VOm` in growth and blend. -/
@[expose] def ampVOmGB (run : MasterRun) (l p j : ℕ) : ℝ :=
  run.TphiGB l p * run.ampE7A p j + run.TA l p * run.ampPhiGB l p j

/-- Ladder amplitudes of `VOm` in the steer. -/
@[expose] def ampVOmS (run : MasterRun) (l p j : ℕ) : ℝ :=
  run.TphiS l p * run.ampE7A p j + run.TA l p * run.ampPhiS l p j

/-- The right-hand side `-A_p sin φ_p` of the vorticity equation. -/
@[expose] def VOm (run : MasterRun) (p : ℕ) (t : ℝ) : ℝ := -(run.Aamp p t * Real.sin (run.phi p t))

/-- `VOm p` is a member with the convolution constants on both phases. -/
@[expose] def V3_4_concl (run : MasterRun) (C : CSeq) (n l p : ℕ) : Prop :=
  LadderMem (CSeq.convN ![C, C.bell]) n (run.tIn l) (run.t1 l) (run.VOm p)
      ((1 + run.eps) * run.sig p ^ 2 * run.sizePhiGB l p) (Ladder.ofFn run.X (run.ampVOmGB l p) l) ∧
    LadderMem (CSeq.convN ![C, C.bell]) n (run.t1 l) (run.tB l) (run.VOm p)
      ((1 + run.eps) * run.sig p ^ 2 * run.sizePhiS l p) (Ladder.ofFn run.X (run.ampVOmS l p) l)

/-- Step proposition: the `sin φ_p` members give the `VOm` members. -/
@[expose] def V3_4_stmt (run : MasterRun) (H : run.Facts) (C : CSeq) (n l p : ℕ) : Prop :=
  RowsHold (run.rowSystem H) C n → 2 ≤ l → 1 ≤ p → p + 1 ≤ l → run.V3_2_concl C n l p →
    run.V3_4_concl C n l p

/-- The high-stage inequality of the `E4` step. -/
@[expose] def V3_7_stmt (run : MasterRun) (l p : ℕ) (r : ℝ) : Prop :=
  ∀ j : ℕ, p + 1 < j → j ≤ l →
    run.ampVOmGB l p j / run.X j ≤ r * run.ampE4 p j ∧ run.ampVOmS l p j / run.X j ≤
      r * run.ampE4 p j

/-- The low-stage inequality of the `E4` step. -/
@[expose] def V3_8_stmt (run : MasterRun) (l p : ℕ) (r : ℝ) : Prop :=
  ((1 + run.eps) * run.sig p ^ 2 * run.sizePhiGB l p +
    ∑ j ∈ Finset.range (p + 2), run.ampVOmGB l p j) /
        run.X (p + 1) ≤ r * run.ampE4 p (p + 1) ∧
    ((1 + run.eps) * run.sig p ^ 2 * run.sizePhiS l p +
      ∑ j ∈ Finset.range (p + 2), run.ampVOmS l p j) /
        run.X (p + 1) ≤ r * run.ampE4 p (p + 1)

/-- Step proposition for row `E4`: the `VOm` members and the inequalities with `0 ≤ r ≤ ρ` give row
`E4` for `Ω_p` at order `n + 1`. -/
@[expose] def V3_9_stmt (run : MasterRun) (H : run.Facts) (C : CSeq) (n l p : ℕ) (r : ℝ) : Prop :=
  RowsHold (run.rowSystem H) C n → 2 ≤ l → 1 ≤ p → p + 1 ≤ l →
    run.V3_4_concl C n l p → run.V3_7_stmt l p r → run.V3_8_stmt l p r →
      0 ≤ r → r ≤ MasterPhi.rho run.phiEnv →
      IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E4 n C)) (n + 1) (run.tIn l) (run.tB l)
        (run.Omega p) (run.W.CW * run.sig p) run.X (run.ampE4 p) l

/-- A profile for the effective gradient: nonnegative weights `e_j`, at most `C♯_G` times the clock
quotient, at most `ε_prev` on the previous layer and of total at most `ε_old` on the older ones. -/
@[expose] def IsGProfile (run : MasterRun) (q l : ℕ) (e : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ e j) ∧ (∀ j, q ≤ j → j ≤ l →
    e j ≤ TimeRegularity.cSharpG run.W run.eps * clockQuot run.sig (q - 1) j) ∧
    (2 ≤ q → e (q - 1) ≤ TimeRegularity.epsGPrev run.eps) ∧
    (∑ j ∈ Finset.range (q - 1), e j ≤ TimeRegularity.epsGOld run.eps) ∧
      (q = 1 → ∀ j, e j = 0)

/-- The weights of a profile of the effective gradient sum to at most
`ε_old + ε_prev + C♯_G (1 + 2ε)`. -/
theorem IsGProfile.sum_le {run : MasterRun} (H : run.Facts) {q l : ℕ} {e : ℕ → ℝ}
    (he : run.IsGProfile q l e) (hq : 1 ≤ q) (hql : q ≤ l) :
    ∑ j ∈ Finset.range (l + 1), e j ≤ TimeRegularity.epsGOld run.eps + TimeRegularity.epsGPrev
        run.eps +
      TimeRegularity.cSharpG run.W run.eps * (1 + 2 * run.eps) := by
  obtain ⟨_, heG, hePrev, heOld, he1⟩ := he
  have hO : (0 : ℝ) ≤ TimeRegularity.epsGOld run.eps := H.eps_nonneg
  have hP : (0 : ℝ) ≤ TimeRegularity.epsGPrev run.eps := H.eps_nonneg
  have hG := run.cSharpG_nonneg H
  have hε := H.eps_nonneg
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · have hq1' : q = 1 := by omega
    rw [Finset.sum_eq_zero fun j _ ↦ he1 hq1' j]
    nlinarith
  · have hsplit : ∑ j ∈ Finset.range (l + 1), e j =
        ∑ j ∈ Finset.range q, e j + ∑ j ∈ Finset.Ico q (l + 1), e j := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le q) (by omega)).symm
    have hlow : ∑ j ∈ Finset.range q, e j ≤
        TimeRegularity.epsGOld run.eps + TimeRegularity.epsGPrev run.eps := by
      have hr : Finset.range q = Finset.range (q - 1 + 1) := by rw [Nat.sub_add_cancel hq]
      rw [hr, Finset.sum_range_succ]
      linarith [hePrev hq2]
    have hhigh : ∑ j ∈ Finset.Ico q (l + 1), e j ≤
        TimeRegularity.cSharpG run.W run.eps * (1 + 2 * run.eps) := by
      have hfil : Finset.Ico q (l + 1) =
          (Finset.range (l + 1)).filter (fun j ↦ q - 1 + 1 ≤ j) := by
        grind
      calc ∑ j ∈ Finset.Ico q (l + 1), e j
          ≤ ∑ j ∈ Finset.Ico q (l + 1),
              TimeRegularity.cSharpG run.W run.eps * clockQuot run.sig (q - 1) j :=
            Finset.sum_le_sum fun j hj ↦
              heG j (Finset.mem_Ico.1 hj).1 (by have := (Finset.mem_Ico.1 hj).2; omega)
        _ = TimeRegularity.cSharpG run.W run.eps * ∑ j ∈ Finset.range (l + 1),
              (if q - 1 + 1 ≤ j then clockQuot run.sig (q - 1) j else 0) := by
            rw [hfil, Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> simp
        _ ≤ TimeRegularity.cSharpG run.W run.eps * (1 + 2 * run.eps) :=
            mul_le_mul_of_nonneg_left (H.kap_sum_le (q - 1) l) hG
    linarith

/-- From row `E7G`: `𝒢_q` is a member with size `(1 + ε) σ_{q-1} Γ_q` and ladder amplitudes along
some profile. -/
theorem memE7G {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hq : 1 ≤ q) (hql : q ≤ l) :
    ∃ e : ℕ → ℝ, run.IsGProfile q l e ∧
      LadderMem C n (run.tIn l) (run.tB l) (run.G q) ((1 + run.eps) * unitU run.sig run.Gam q)
        (Ladder.ofFn run.X (fun j ↦ unitU run.sig run.Gam q * e j) l) := by
  have hl : 1 ≤ l := by omega
  obtain ⟨e, he0, he1, he2, he3, he4, hm⟩ := hI .E7G l hl q hq hql
  exact ⟨e, ⟨he0, he1, he2, he3, he4⟩, hm.ladderMem (run.tIn_lt_tB H hl)
    (fun j _ ↦ mul_nonneg (run.unitU_nonneg H q) (he0 j)) (fun j _ ↦ H.X_pos j)⟩

/-- Size bound of the `𝒢_q` member. -/
@[expose] def TG (run : MasterRun) (l q : ℕ) (e : ℕ → ℝ) : ℝ :=
  hatS ((1 + run.eps) * unitU run.sig run.Gam q)
    (Ladder.ofFn run.X (fun j ↦ unitU run.sig run.Gam q * e j) l)

/-- Size bound of the `1 / ‖ζ_q‖` member. -/
@[expose]
def TzInv (run : MasterRun) (l q : ℕ) : ℝ := hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 q) l)

/-- Ladder amplitudes of `VP q`. -/
@[expose] def ampVP (run : MasterRun) (l q : ℕ) (e : ℕ → ℝ) (j : ℕ) : ℝ :=
  run.Ninv q *
    (run.TzInv l q * run.TOm l q * (unitU run.sig run.Gam q * e j) +
      run.TG l q e * run.TOm l q * (if 2 ≤ q then run.ampE2 q j else 0) +
        run.TG l q e * run.TzInv l q * run.ampE4 q j)

/-- Size bound of `VP q`. -/
@[expose] def SVP (run : MasterRun) (q : ℕ) : ℝ :=
  run.Ninv q * ((1 + run.eps) * unitU run.sig run.Gam q * run.W.zetaLo⁻¹ * (run.W.CW * run.sig q))

/-- The right-hand side `-N_q⁻¹ 𝒢_q ‖ζ_q‖⁻¹ Ω_q` of the amplitude equation. -/
@[expose] def VP (run : MasterRun) (q : ℕ) (t : ℝ) : ℝ :=
  -(run.Ninv q * run.G q t * (run.zetaAbs q t)⁻¹ * run.Omega q t)

/-- `VP q` is a member with the convolution of three copies of the constants. -/
@[expose] def V4_1_concl (run : MasterRun) (C : CSeq) (n l q : ℕ) (e : ℕ → ℝ) : Prop :=
  LadderMem (CSeq.convN ![C, C, C]) n (run.tIn l) (run.tB l) (run.VP q) (run.SVP q)
    (Ladder.ofFn run.X (run.ampVP l q e) l)

/-- Step proposition: the `𝒢_q` member along a profile gives the `VP` member. -/
@[expose]
def V4_1_stmt (run : MasterRun) (H : run.Facts) (C : CSeq) (n l q : ℕ) (e : ℕ → ℝ) : Prop :=
  RowsHold (run.rowSystem H) C n → 2 ≤ l → 1 ≤ q → q + 1 ≤ l → run.IsGProfile q l e →
    IsLaddered C n (run.tIn l) (run.tB l) (run.G q) ((1 + run.eps) * unitU run.sig run.Gam q) run.X
        (fun j ↦ unitU run.sig run.Gam q * e j) l →
      run.V4_1_concl C n l q e

/-- The high-stage inequality of the `E3` step, for every profile. -/
@[expose] def V4_7_stmt (run : MasterRun) (l q : ℕ) (r : ℝ) : Prop :=
  ∀ e : ℕ → ℝ, run.IsGProfile q l e → ∀ j : ℕ, q < j → j ≤ l → run.ampVP l q e j / run.X j ≤
    r * run.ampE3 q j

/-- The low-stage inequality of the `E3` step, for every profile. -/
@[expose] def V4_8_stmt (run : MasterRun) (l q : ℕ) (r : ℝ) : Prop :=
  ∀ e : ℕ → ℝ, run.IsGProfile q l e →
    (run.SVP q + ∑ j ∈ Finset.range (q + 1), run.ampVP l q e j) / run.X q ≤ r * run.ampE3 q q

/-- Step proposition for row `E3`: the `VP` members and the inequalities with `0 ≤ r ≤ ρ` give row
`E3` for `P_q` at order `n + 1`. -/
@[expose] def V4_9_stmt (run : MasterRun) (H : run.Facts) (C : CSeq) (n l q : ℕ) (r : ℝ) : Prop :=
  RowsHold (run.rowSystem H) C n → 2 ≤ l → 1 ≤ q → q + 1 ≤ l →
    (∀ e, run.IsGProfile q l e →
      IsLaddered C n (run.tIn l) (run.tB l) (run.G q)
        ((1 + run.eps) * unitU run.sig run.Gam q) run.X
          (fun j ↦ unitU run.sig run.Gam q * e j) l → run.V4_1_concl C n l q e) →
    run.V4_7_stmt l q r → run.V4_8_stmt l q r →
      0 ≤ r → r ≤ MasterPhi.rho run.phiEnv →
      IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E3 n C)) (n + 1) (run.tIn l) (run.tB l)
        (run.Pamp q) ((1 + 2 * run.eps) * run.Pamp q (run.tB q)) run.X (run.ampE3 q) l

end MasterRun

end AffineCore

end
