/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Leaves.R06

/-!
# Proposition 4.11, row E4: ladders of the older tilts

Under the induction hypothesis, the tilt `φ_p` of a landed layer `p < l` is laddered to order `n` on
the growth and blend phase `[t_in, t_1]` with size `sizePhiGB` and on the steer `[t_1, t_b]` with
size `sizePhiS` (`VorticityTiltMemberStatement.proof`). The older tilts differ from the tilt of the
current layer by angles between layers, whose ladders are in the table (Lemma 4.17 (v)).
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace VorticityTiltMemberStatement

open Ladders TimeRegularity MasterRun

/-- The size `ε s_l` of the previous layer's tilt in the blend for `l ≥ 3`, zero otherwise. -/
def sizePrev (run : MasterRun) (l : ℕ) : ℝ := if 3 ≤ l then run.eps * run.s l else 0

/-- The ladder weights of the previous layer's tilt, concentrated at stage `l` for `l ≥ 3`. -/
def ampPrev (run : MasterRun) (l j : ℕ) : ℝ := if 3 ≤ l then ampAt l (run.s l) j else 0

/-- `sizePrev` is nonnegative. -/
private theorem sizePrev_nonneg (run : MasterRun) (H : run.Facts) (l : ℕ) : 0 ≤ sizePrev run l :=
  MasterRun.ite_nonneg (mul_nonneg H.eps_nonneg (H.s_nonneg l))

/-- `ampPrev` is nonnegative. -/
private theorem ampPrev_nonneg (run : MasterRun) (H : run.Facts) (l j : ℕ) : 0 ≤ ampPrev run l j :=
  MasterRun.ite_nonneg (MasterRun.ite_nonneg (H.s_nonneg l))

/-- Under the induction hypothesis the tilt of layer `l - 1` is smooth on `[t_in(l), t_1(l)]`. -/
private theorem phi_prev_smooth {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 2 ≤ l) :
    ContDiffOn ℝ ∞ (run.phi (l - 1)) (Icc (run.tIn l) (run.t1 l)) := by
  have hl1 : 1 ≤ l := by omega
  have hth : ContDiffOn ℝ ∞ (run.theta 0 (l - 1)) (Icc (run.tIn l) (run.tB l)) :=
    (hI .E7theta l hl1 0 (l - 1) (by omega) (by omega)).1
  have hpsi : ContDiffOn ℝ ∞ run.psi (Icc (run.tIn l) (run.tB l)) := (hI .E7psi l hl1).1
  refine ((hth.sub hpsi).mono (Icc_subset_Icc le_rfl (H.t1_lt_tB l hl1).le)).congr fun t ht ↦ ?_
  change run.phi (l - 1) t = run.theta 0 (l - 1) t - run.psi t
  rw [H.psi_eq_GB l hl t ht]
  ring

/-- The tilt of layer `l - 1` is laddered on the growth and blend phase with size `sizePrev l`, from
row E5. -/
private theorem phi_prev_GB {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 2 ≤ l) :
    LadderMem C n (run.tIn l) (run.t1 l) (run.phi (l - 1)) (sizePrev run l)
      (Ladder.ofFn run.X (ampPrev run l) l) := by
  have hl1 : 1 ≤ l := by omega
  obtain ⟨hG, hB12, hB3, -, -⟩ := hI .E5 l hl1
  have hX : ∀ j ≤ l, 0 < run.X j := fun j _ ↦ H.X_pos j
  have ha : ∀ j ≤ l, 0 ≤ ampPrev run l j := fun j _ ↦ ampPrev_nonneg run H l j
  have hwf : (Ladder.ofFn run.X (ampPrev run l) l).WellFormed := Ladder.WF_ofFn ha hX
  have hL0 : ∀ k, (Ladder.ofFn run.X (fun _ ↦ (0 : ℝ)) l).L k ≤
      (Ladder.ofFn run.X (ampPrev run l) l).L k :=
    fun k ↦ Ladder.L_ofFn_mono (fun j hj ↦ (hX j hj).le) ha k
  have hGm : LadderMem C n (run.tIn l) (run.tA l) (run.phi (l - 1)) (sizePrev run l)
      (Ladder.ofFn run.X (ampPrev run l) l) :=
    (hG.ladderMem (H.tIn_lt_tA l hl1) (fun _ _ ↦ le_rfl) hX).mono (sizePrev_nonneg run H l) hwf
      (fun k _ _ ↦ hL0 k) (fun _ _ _ ↦ le_rfl) le_rfl
  have hBm : LadderMem C n (run.tA l) (run.t1 l) (run.phi (l - 1)) (sizePrev run l)
      (Ladder.ofFn run.X (ampPrev run l) l) := by
    by_cases h3 : 3 ≤ l
    · have hs : sizePrev run l = run.eps * run.s l := ite_eq_left h3
      have hamp : ampPrev run l = fun j ↦
          if j = l then run.s l else 0 := funext fun j ↦ ite_eq_left h3
      rw [hs, hamp]
      exact (hB3 h3).ladderMem (H.tA_lt_t1 l hl1) (fun j _ ↦ MasterRun.ite_nonneg (H.s_nonneg l)) hX
    · exact ((hB12 (by omega)).ladderMem (H.tA_lt_t1 l hl1) (fun _ _ ↦ le_rfl) hX).mono
        (sizePrev_nonneg run H l) hwf (fun k _ _ ↦ hL0 k) (fun _ _ _ ↦ le_rfl) le_rfl
  exact hGm.glue hBm (phi_prev_smooth hI hl)

/-- The tilt of a landed layer `p < l` is laddered on the growth and blend phase with size
`sizePhiGB l p`. -/
private theorem phi_GB {run : MasterRun} {H : run.Facts} {C : CSeq} {n l p : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 2 ≤ l) (hp : 1 ≤ p) (hpl : p + 1 ≤ l) :
    LadderMem C n (run.tIn l) (run.t1 l) (run.phi p) (run.sizePhiGB l p)
      (Ladder.ofFn run.X (run.ampPhiGB l p) l) := by
  have hl1 : 1 ≤ l := by omega
  have hX : ∀ j ≤ l, 0 < run.X j := fun j _ ↦ H.X_pos j
  have hprev := phi_prev_GB hI hl
  by_cases hlt : p + 1 < l
  · have hth : LadderMem C n (run.tIn l) (run.t1 l) (run.theta p (l - 1))
        ((1 + run.eps) * run.W.Cvth * run.s (p + 1))
          (Ladder.ofFn run.X (run.ampE7theta p (l - 1)) l) :=
      (memE7theta (k := l - 1) hI hl1 hp (by omega) (by omega)).restrict le_rfl
        (H.t1_lt_tB l hl1).le
        ((H.tIn_lt_tA l hl1).trans (H.tA_lt_t1 l hl1))
    have hsub : LadderMem C n (run.tIn l) (run.t1 l) (run.phi p) _ _ :=
      (hprev.sub_same hth).congr fun t ht ↦ (H.phi_split l p hp).1 hlt t ht
    have hsz : run.sizePhiGB l p = sizePrev run l + (1 + run.eps) * run.W.Cvth * run.s (p + 1) := by
      simp only [MasterRun.sizePhiGB, sizePrev, ite_eq_left hlt]
    have hamp : run.ampPhiGB l p = fun j ↦ ampPrev run l j + run.ampE7theta p (l - 1) j :=
      funext fun j ↦ by simp only [MasterRun.ampPhiGB, ampPrev, ite_eq_left hlt]
    have hwf : (Ladder.ofFn run.X (run.ampPhiGB l p) l).WellFormed :=
      Ladder.WF_ofFn (fun j _ ↦ hamp ▸ add_nonneg (ampPrev_nonneg run H l j)
        (run.ampE7theta_nonneg H p (l - 1) j)) hX
    rw [hsz]
    exact hsub.ladder_congrL hwf fun k ↦ by rw [Ladder.L_append_ofFn, hamp]
  · have hpe : p = l - 1 := by omega
    have hsz : run.sizePhiGB l p = sizePrev run l := by
      simp only [MasterRun.sizePhiGB, sizePrev, ite_eq_right hlt, add_zero]
    have hamp : run.ampPhiGB l p = ampPrev run l :=
      funext fun j ↦ by simp only [MasterRun.ampPhiGB, ampPrev, ite_eq_right hlt, add_zero]
    rw [hsz, hamp, hpe]
    exact hprev

/-- The tilt of a landed layer `p < l` is laddered on the steer phase with size `sizePhiS l p`. -/
private theorem phi_S {run : MasterRun} {H : run.Facts} {C : CSeq} {n l p : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 2 ≤ l) (hp : 1 ≤ p) (hpl : p + 1 ≤ l) :
    LadderMem C n (run.t1 l) (run.tB l) (run.phi p) (run.sizePhiS l p)
      (Ladder.ofFn run.X (run.ampPhiS l p) l) := by
  have hl1 : 1 ≤ l := by omega
  obtain ⟨-, -, -, hS2, -⟩ := hI .E5 l hl1
  have hX : ∀ j ≤ l, 0 < run.X j := fun j _ ↦ H.X_pos j
  have htop : LadderMem C n (run.t1 l) (run.tB l) (run.phi l) (run.W.Cphi * run.varpi l)
      (Ladder.ofFn run.X (ampAt l (steerWeight run.P.cLam run.P.sStar run.varpi l)) l) :=
    (hS2 hl).ladderMem (H.t1_lt_tB l hl1) (fun _ _ ↦
      MasterRun.ite_nonneg (run.steerWeight_nonneg H l)) hX
  have hth : LadderMem C n (run.t1 l) (run.tB l) (run.theta p l)
      ((1 + run.eps) * run.W.Cvth * run.s (p + 1)) (Ladder.ofFn run.X (run.ampE7theta p l) l) :=
    (memE7theta (k := l) hI hl1 hp (by omega) le_rfl).restrict
      ((H.tIn_lt_tA l hl1).trans (H.tA_lt_t1 l hl1)).le le_rfl (H.t1_lt_tB l hl1)
  have hsub : LadderMem C n (run.t1 l) (run.tB l) (run.phi p) _ _ :=
    (htop.sub_same hth).congr fun t ht ↦ (H.phi_split l p hp).2 (by omega) t ht
  exact hsub.ladder_congrL
    (Ladder.WF_ofFn (fun j _ ↦ add_nonneg (MasterRun.ite_nonneg (run.steerWeight_nonneg H l))
      (run.ampE7theta_nonneg H p l j)) hX)
    fun k ↦ Ladder.L_append_ofFn _ _ _ _ _

end VorticityTiltMemberStatement

/-- The leaf `V3_1` of Proposition 4.11 for every readout run. -/
theorem VorticityTiltMemberStatement.proof : VorticityTiltMemberStatement :=
  fun _ _ _ _ _ _ hI hl hp hpl ↦
    ⟨AffineCore.VorticityTiltMemberStatement.phi_GB hI hl hp hpl,
      AffineCore.VorticityTiltMemberStatement.phi_S hI hl hp hpl⟩

end AffineCore

end
