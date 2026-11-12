/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.Analysis.Scalar.ElementaryBounds
import Mathlib.Analysis.Real.Sqrt

public import AffineCore.Cascade.Statement.Main
import AffineCore.Skeleton.Construction.OrderChoice
import AffineCore.Cascade.Proofs.LevelBounds
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Cascade lemma (i): the sup bound on the layer temperature

For a profile with `|F| ≤ B`, the layer temperature satisfies `|θ_m| ≤ 2 B θ*_m` on `[0, T*)`, with
`θ*_m` the target amplitude of stage `m` (`cascadeLemma_i_sup_closed.proof`). Level zero contributes
at most `B θ*_m`, and the higher levels are smaller by the level gain `Π_m^5 N_m^(-7/8)`, which is
below `N_m^(-3/4)` because `Π_m ≤ N_m^(5/Q)` with `Q ≥ 201`. The uniform level bounds of Proposition
5.7 (i) supply the amplitudes.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore

namespace Cascade

open BoussinesqBlowup TwoScale CascadeClasses

namespace cascadeLemma_i_sup_closed.aux

open AffineCore.Construction.Cascade

/-- The level gain is small: `Π^5 N^(-7/8) ≤ N^(-3/4)` when `N > 1`, `Q ≥ 201` and
`0 ≤ Π ≤ N^(5/Q)`. -/
private theorem c1s_gain_le {N Pg Q : ℝ} (hN : 1 < N) (hQ : 201 ≤ Q) (hP0 : 0 ≤ Pg)
    (hPg : Pg ≤ N ^ (5 / Q)) :
    Pg ^ (5 : ℕ) * N ^ (-(7 / 8 : ℝ)) ≤ N ^ (-(3 / 4 : ℝ)) := by
  have hN0 : 0 < N := one_pos.trans hN
  have h1 : Pg ^ (5 : ℕ) ≤ (N ^ (5 / Q)) ^ (5 : ℕ) := pow_le_pow_left₀ hP0 hPg 5
  have h2 : (N ^ (5 / Q)) ^ (5 : ℕ) = N ^ (25 / Q) := by cas
  have hQ0 : 0 < Q := by linarith
  have h3 : (25 : ℝ) / Q ≤ 1 / 8 := by
    rw [div_le_iff₀ hQ0]; linarith
  have h4 : N ^ (25 / Q) ≤ N ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN.le h3
  calc Pg ^ (5 : ℕ) * N ^ (-(7 / 8 : ℝ)) ≤ N ^ (1 / 8 : ℝ) * N ^ (-(7 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_right ((h1.trans_eq h2).trans h4) (Real.rpow_nonneg hN0.le _)
    _ = N ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_add hN0]; norm_num

/-- With `3M ≤ N^(7/10)`, a constant `M` times twice the level gain is at most `N^(-1/20)`. -/
private theorem c1s_sum_factor_le {N Pg Q M : ℝ} (hN : 1 < N) (hQ : 201 ≤ Q) (hP0 : 0 ≤ Pg)
    (hPg : Pg ≤ N ^ (5 / Q)) (hM : 3 * M ≤ N ^ (7 / 10 : ℝ)) :
    M * (2 * (Pg ^ (5 : ℕ) * N ^ (-(7 / 8 : ℝ)))) ≤ N ^ (-(1 / 20 : ℝ)) := by
  have hN0 : 0 < N := one_pos.trans hN
  have hg := c1s_gain_le hN hQ hP0 hPg
  calc M * (2 * (Pg ^ (5 : ℕ) * N ^ (-(7 / 8 : ℝ))))
      ≤ (N ^ (7 / 10 : ℝ) / 3) * (2 * N ^ (-(3 / 4 : ℝ))) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = (2 / 3) * (N ^ (7 / 10 : ℝ) * N ^ (-(3 / 4 : ℝ))) := by ring
    _ = (2 / 3) * N ^ (-(1 / 20 : ℝ)) := by rw [← Real.rpow_add hN0]; norm_num
    _ ≤ N ^ (-(1 / 20 : ℝ)) := by
        have := Real.rpow_nonneg hN0.le (-(1 / 20 : ℝ)); nlinarith

/-- For `N ≥ 4`, the level gain `Π^5 N^(-7/8)` is at most `1/2`. -/
private theorem c1s_gain_le_half {N Pg Q : ℝ} (hN : 4 ≤ N) (hQ : 201 ≤ Q) (hP0 : 0 ≤ Pg)
    (hPg : Pg ≤ N ^ (5 / Q)) :
    Pg ^ (5 : ℕ) * N ^ (-(7 / 8 : ℝ)) ≤ 1 / 2 := by
  have hN1 : 1 < N := by linarith
  have hN0 : 0 < N := by linarith
  refine (c1s_gain_le hN1 hQ hP0 hPg).trans ?_
  have h1 : N ^ (-(3 / 4 : ℝ)) ≤ N ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
  have h2 : N ^ (-(1 / 2 : ℝ)) = (Real.sqrt N)⁻¹ := by cas
  have h3 : 2 ≤ Real.sqrt N := by
    have h4 : Real.sqrt 4 = 2 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
    rw [← h4]; exact Real.sqrt_le_sqrt hN
  rw [h2] at h1
  have h4 : (Real.sqrt N)⁻¹ ≤ 1 / 2 :=
    calc (Real.sqrt N)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos h3
      _ = 1 / 2 := by norm_num
  exact h1.trans h4

/-- If `N ≥ s^(-20)` then `N^(-1/20) ≤ s`. -/
private theorem c1s_threshold {N s : ℝ} (hs : 0 < s) (hN : s ^ (-(20 : ℝ)) ≤ N) :
    N ^ (-(1 / 20 : ℝ)) ≤ s := by
  have h1 : (s ^ (-(20 : ℝ))) ^ (-(1 / 20 : ℝ)) = s := by cas
  calc N ^ (-(1 / 20 : ℝ)) ≤ (s ^ (-(20 : ℝ))) ^ (-(1 / 20 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hs _) hN (by norm_num)
    _ = s := h1

/-- A table row has nonnegative entries `C`, `Cp` and `S` in every order. -/
def C1sRowNonneg (row : TableRow) : Prop := ∀ r, 0 ≤ row.C r ∧ 0 ≤ row.Cp r ∧ 0 ≤ row.S r

/-- The zero row is nonnegative. -/
private theorem c1s_zeroRow_nonneg :
    C1sRowNonneg TableRow.zeroRow := fun _ ↦ ⟨le_rfl, le_rfl, le_rfl⟩

/-- Reading a row of a nonnegative list, with the zero row as default, gives a nonnegative row. -/
private theorem c1s_getD_nonneg {rows : List TableRow} (h : ∀ row ∈ rows, C1sRowNonneg row)
    (i : ℕ) :
    C1sRowNonneg (rows.getD i TableRow.zeroRow) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : rows[i]? with
  | none => exact c1s_zeroRow_nonneg
  | some row => exact h row (List.mem_of_getElem? hi)

/-- The back-reference row `rowBack` of a nonnegative list is nonnegative. -/
private theorem c1s_rowBack_nonneg {rows : List TableRow} (h : ∀ row ∈ rows, C1sRowNonneg row)
    (j : ℕ) :
    C1sRowNonneg (LevelTableCoeffs.rowBack rows j) := by
  unfold LevelTableCoeffs.rowBack
  split_ifs
  · exact c1s_getD_nonneg h _
  · exact c1s_zeroRow_nonneg

/-- The next row `rowNext` built from a nonnegative list with nonnegative coefficients is
nonnegative. -/
private theorem c1s_rowNext_nonneg {LC : LevelTableCoeffs} (hLC : LC.CoeffsNonneg)
    {rows : List TableRow}
    (h : ∀ row ∈ rows, C1sRowNonneg row) : C1sRowNonneg (LC.rowNext rows) := by
  obtain ⟨-, hcp, hcs, hD⟩ := hLC
  have hg := fun i ↦ c1s_getD_nonneg h i
  have hb := fun j ↦ c1s_rowBack_nonneg h j
  have hS : ∀ r, 0 ≤ (LC.rowNext rows).S r := by
    intro r
    change 0 ≤ LC.csfrak r * _
    refine mul_nonneg (hcs r) (add_nonneg (add_nonneg (add_nonneg ((hb 1) _).1 ((hb 2) _).1) ?_) ?_)
    · exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg ((hg i) _).1
        (add_nonneg ((hg _) _).1 ((hg _) _).2.1))
    · exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg ((hg i) _).1
        (add_nonneg ((hg _) _).1 ((hg _) _).2.1))
  intro r
  refine ⟨?_, ?_, hS r⟩
  · change 0 ≤ 4 * LC.Dcoef r * (LC.rowNext rows).S r
    exact mul_nonneg (mul_nonneg (by norm_num) (hD r)) (hS r)
  · change 0 ≤ LC.cprime r * _
    exact mul_nonneg (hcp r) (add_nonneg ((hb 1) _).1 ((hb 2) _).1)

/-- Every row of the level table `tableRows n` is nonnegative when the coefficients are. -/
private theorem c1s_tableRows_nonneg {LC : LevelTableCoeffs} (hLC : LC.CoeffsNonneg) :
    ∀ n, ∀ row ∈ LC.tableRows n, C1sRowNonneg row := by
  intro n
  induction n with
  | zero =>
    intro row hrow
    have : row = LC.rowZero := by simpa [LevelTableCoeffs.tableRows] using hrow
    subst this
    exact fun r ↦ ⟨hLC.1 r, le_rfl, le_rfl⟩
  | succ n ih =>
    intro row hrow
    rw [LevelTableCoeffs.tableRows, List.mem_append, List.mem_singleton] at hrow
    rcases hrow with h | rfl
    · exact ih row h
    · exact c1s_rowNext_nonneg hLC ih

/-- The table constants `calC`, `calCp` and `frakS` are nonnegative. -/
theorem c1s_calC_nonneg {LC : LevelTableCoeffs} (hLC : LC.CoeffsNonneg) (n r : ℕ) :
    0 ≤ LC.calC n r ∧ 0 ≤ LC.calCp n r ∧ 0 ≤ LC.frakS n r :=
  c1s_getD_nonneg (c1s_tableRows_nonneg hLC n) n r

/-- For `n ≤ 4k + 20`, the order zero constant `calC n 0` is at most the table maximum `calM k`. -/
theorem c1s_calC_le_calM {LC : LevelTableCoeffs} (hLC : LC.CoeffsNonneg) {k n : ℕ}
    (hn : n ≤ 4 * k + 20) : LC.calC n 0 ≤ LC.calM k := by
  have hM := LC.term_le_calM (k := k) (n := n) (r := 0) (by omega) (Nat.succ_pos k)
  have h := c1s_calC_nonneg hLC n 0
  linarith [h.1, h.2.1, h.2.2]

/-- The master constant dominates the table: `1 + calM k ≤ masterK K0 CRc Cbar rfrak LC k` for
`K0 ≥ 1`. -/
theorem c1s_calM_le_masterK {K0 : ℝ} {CRc Cbar rfrak : ℕ → ℝ} {LC : LevelTableCoeffs} (k : ℕ)
    (hK0 : 1 ≤ K0) (hC : 0 ≤ CRc k) (hr : 0 ≤ rfrak k) (hLC : LC.CoeffsNonneg) :
    1 + LC.calM k ≤ masterK K0 CRc Cbar rfrak LC k := by
  unfold masterK
  refine le_trans ?_ (Finset.le_sup'
    (fun k' ↦ K0 * (1 + CRc k') * (max 1 (frakX Cbar k')) ^ k' * (1 + rfrak k') * (1 + LC.calM k'))
    (Finset.mem_range.2 (Nat.lt_succ_self k)))
  have hM := LevelTableCoeffs.calM_nonneg hLC.1 k
  have b : (1 : ℝ) ≤ (max 1 (frakX Cbar k)) ^ k := one_le_pow₀ (le_max_left _ _)
  have h1 : (1 : ℝ) ≤ K0 * (1 + CRc k) * (max 1 (frakX Cbar k)) ^ k * (1 + rfrak k) := by
    have h2 : (1 : ℝ) ≤ K0 * (1 + CRc k) := by nlinarith
    have h3 : (1 : ℝ) ≤ K0 * (1 + CRc k) * (max 1 (frakX Cbar k)) ^ k := by nlinarith
    nlinarith
  nlinarith

/-- A function in the class `YMem` with amplitude `A ≥ 0` is bounded by `A` on the frame interval.
-/
private theorem c1s_abs_le_amp {D : Frame} {A : ℝ} {r : ℕ} {φ : P3 → ℝ} (h : YMem D D.wt A r φ)
    (hA : 0 ≤ A) (x : P3) (hx : x.1 ∈ D.I) : |φ x| ≤ A := by
  by_cases ha : ‖x.2.2‖ ≤ D.ell
  · have hb := h.bound [] (by simp) x hx ha
    have hw : D.wcost [] = 1 := by simp [Frame.wcost, nt, na]
    have hwt : D.wt x.1 ≤ 1 := D.wt_le_one _ hx
    have hwt0 : 0 ≤ D.wt x.1 := (D.wt_pos _ hx).le
    rw [hw, mul_one] at hb
    calc |φ x| = |iter [] φ x| := rfl
      _ ≤ A * D.wt x.1 := hb
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left hwt hA
      _ = A := mul_one A
  · rw [h.suppA x (lt_of_not_ge ha), abs_zero]; exact hA

/-- The ramp of a layer is between `-1` and `1` in absolute value. -/
private theorem c1s_abs_ramp_le {P : DesignParams} (hadm : P.Admissible) (S : SkeletonReadout)
    (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (t : ℝ) : |S.ramp P N1 k m t| ≤ 1 := by
  unfold SkeletonReadout.ramp
  split_ifs
  · simp
  · have h := Skeleton.StageAux.RecoverGParentCore.eta_mem_unit hadm
        (S.Gam P N1 k m * (t - S.tIn m))
    rw [abs_of_nonneg h.1]; exact h.2

/-- The temperature amplitude `Θ_m` is at most the norm of the top amplitude pair `Ytop`. -/
private theorem c1s_abs_Theta_le (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (m : ℕ) (t : ℝ) :
    |S.Theta m t| ≤ ‖S.Ytop P N1 m t‖ := by
  have h := BoussinesqBlowup.abs_apply_le_norm (S.Ytop P N1 m t) 0
  have h0 : (S.Ytop P N1 m t) 0 = S.Theta m t := by
    simp [SkeletonReadout.Ytop, e]
  rwa [h0] at h

/-- Truncation at `J + 1` leaves the levels below `J + 1` unchanged. -/
theorem c1s_truncLv {Y : ℕ → LevelPair} {J n : ℕ} (h : n < J + 1) : truncLv Y (J + 1) n = Y n := by
  simp [truncLv, h]

/-- The sup bound at one stage: under the cascade hypotheses, the uniform level bounds of
Proposition 5.7 (i), `N1 ≥ 4` and `N1 ≥ s₀^(-20)`, the layer temperature is at most `2 B θ*_m` for
every profile bound `B`. -/
theorem c1s_main {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ}
    {Θb Ψb : ℝ → R2 → ℝ} {LC : LevelTableCoeffs} {rfrak : ℕ → ℝ} {L : LayerCoeffs}
    {Minv : ℝ → Mat2} {ah bh : ℝ → ℝ} {Sc : Scales} {Y : ℕ → LevelPair} (hLC : LC.CoeffsNonneg)
    (hrf : 0 ≤ rfrak (k m))
    (h57m : StageLevelBounds W Lc P B ε N1 k S m Cb Cprime cj CRc K
      (masterK Lc.cK CRc (Cbar Cb) rfrak LC) LC L Minv ah bh Sc Y)
    (hadm : P.Admissible) (hLcV : Lc.Valid) (hN4 : 4 ≤ N1) (hNs : P.s0 ^ (-(20 : ℝ)) ≤ N1)
    (hm : 1 ≤ m)
    (hyp :
      CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y) :
    cascadeLemma_i_sup W P N1 k S m L Y := by
  obtain ⟨hcasc, -, hLS, hpins, hYΘ, hset⟩ := hyp
  obtain ⟨hbase, -⟩ := hcasc
  have h57at := h57m hbase hLS hpins hYΘ hset
  obtain ⟨hH0H5, hH7, -, -⟩ := hbase
  obtain ⟨hH0p, -, -, -, -, hH5⟩ := hH0H5
  obtain ⟨hℓP, hPN, hQ, -, -, -, -, hK, hNN, hℓ, -⟩ := hH0p
  obtain ⟨⟨-, htin, hT, _, -, -⟩, -, -, -, -⟩ := hLS
  obtain ⟨hdata, ⟨hV0, -, -⟩, -⟩ := hset
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, _, -⟩ := hdata
  have hYs : 0 < Sc.Ystar := Sc.Ystar_pos
  have hΘs : 0 < thetaStar P N1 W.CTheta m := hYs.trans_le hYΘ
  have hN1 : 1 ≤ N1 := by linarith
  have hNm : N1 ≤ N P N1 m := by
    have := OrderChoice.N_mono P hN1 le_rfl hm
    rwa [OrderChoice.N_one] at this
  have hNm1 : 1 < N P N1 m := hNN
  have hNm0 : 0 < N P N1 m := one_pos.trans hNm1
  have hP0 : 0 ≤ gaugePi P N1 m := ((inv_pos.2 hℓ).le.trans hℓP)
  have hQr : (201 : ℝ) ≤ (Q P m : ℝ) := by exact_mod_cast hQ
  have hCRc : 0 ≤ CRc (k m) := (hH7 (k m)).1.1
  have hMK := c1s_calM_le_masterK (Cbar := Cbar Cb) (k m) hLcV.one_le_cK hCRc hrf hLC
  have hM0 := LevelTableCoeffs.calM_nonneg hLC.1 (k m)
  have hM3 : 3 * LC.calM (k m) ≤ N P N1 m ^ (7 / 10 : ℝ) := by
    have h1 := hK (k m) le_rfl
    have h2 : 0 ≤ masterK Lc.cK CRc (Cbar Cb) rfrak LC (k m) := by linarith
    nlinarith
  have hfac : LC.calM (k m) * (2 * levelGain P N1 m) ≤ N P N1 m ^ (-(1 / 20 : ℝ)) := by
    unfold levelGain levelGainExp thetaStarExp
    exact c1s_sum_factor_le hNm1 hQr hP0 hPN hM3
  have hδ0 : 0 ≤ levelGain P N1 m := by
    unfold levelGain; exact mul_nonneg (pow_nonneg hP0 _) (Real.rpow_nonneg hNm0.le _)
  have hδ : levelGain P N1 m ≤ 1 / 2 := by
    unfold levelGain levelGainExp thetaStarExp
    exact c1s_gain_le_half (hN4.trans hNm) hQr hP0 hPN
  have hsmall : N P N1 m ^ (-(1 / 20 : ℝ)) ≤ P.s0 := c1s_threshold hadm.s0_pos (hNs.trans hNm)
  intro Bd hBd t ht x
  have hB0 : 0 ≤ Bd := (abs_nonneg _).trans (hBd 0)
  have hBs : P.s0 ≤ Bd := by
    have h := hBd P.s0
    rwa [hadm.F_linear P.s0 (by rw [abs_of_pos hadm.s0_pos]), abs_of_pos hadm.s0_pos] at h
  have hmem : ∀ n ∈ Finset.range (J k m + 1), YMem Sc.toFrame Sc.toFrame.wt
      (LC.calC n 0 * Sc.Ystar * levelGain P N1 m ^ n) 0 (lvV Y n) := by
    intro n hn
    have hn' : n ≤ J k m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    have hr : 0 + 2 * n + 1 ≤ rStar k m := by unfold rStar; unfold J at hn'; omega
    have h := (h57at.1 n 0 hn' hr).1
    simpa only [lvV, c1s_truncLv (Finset.mem_range.1 hn)] using h
  have hamp0 : ∀ n, 0 ≤ LC.calC n 0 * Sc.Ystar * levelGain P N1 m ^ n := fun n ↦
    mul_nonneg (mul_nonneg (c1s_calC_nonneg hLC n 0).1 hYs.le) (pow_nonneg hδ0 n)
  set pt : P3 := (t, N P N1 m * inner ℝ (S.zeta m t) x, S.Minv m t x)
  change |∑ n ∈ Finset.range (J k m + 1), lvV Y n pt| ≤ 2 * Bd * thetaStar P N1 W.CTheta m
  rcases lt_or_ge t (S.tIn m) with hlt | hge
  · have h0 : ∀ n ∈ Finset.range (J k m + 1), lvV Y n pt = 0 := fun n hn ↦
      (hmem n hn).vanish pt (by rw [htin]; exact hlt.le)
    rw [Finset.sum_eq_zero h0, abs_zero]; positivity
  have htI : pt.1 ∈ Sc.toFrame.I := by
    change t ∈ Ico Sc.toFrame.tin Sc.toFrame.Tstar
    rw [htin, hT]; exact ⟨hge, ht.2⟩
  have htIw : t ∈ S.Iwin m := ⟨hge, ht.2⟩
  rw [Finset.sum_range_succ']
  refine (abs_add_le _ _).trans ?_
  have hzero : |lvV Y 0 pt| ≤ Bd * thetaStar P N1 W.CTheta m := by
    rw [hV0]
    change |S.ramp P N1 k m t * S.Theta m t * P.F (N P N1 m * inner ℝ (S.zeta m t) x)
        * P.fBump (Sc.toFrame.ell⁻¹ • S.Minv m t x)| ≤ _
    rw [abs_mul, abs_mul, abs_mul]
    have h1 := c1s_abs_ramp_le hadm S N1 k m t
    have h2 : |S.Theta m t| ≤ thetaStar P N1 W.CTheta m :=
      (c1s_abs_Theta_le S P N1 m t).trans (hH5 t htIw).1
    have h3 := hBd (N P N1 m * inner ℝ (S.zeta m t) x)
    have h4 : |P.fBump (Sc.toFrame.ell⁻¹ • S.Minv m t x)| ≤ 1 := by
      have h := hadm.fBump_range (Sc.toFrame.ell⁻¹ • S.Minv m t x)
      rw [abs_of_nonneg h.1]; exact h.2
    calc |S.ramp P N1 k m t| * |S.Theta m t| * |P.F (N P N1 m * inner ℝ (S.zeta m t) x)|
          * |P.fBump (Sc.toFrame.ell⁻¹ • S.Minv m t x)|
        ≤ 1 * thetaStar P N1 W.CTheta m * Bd * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (abs_nonneg _)
            (by positivity)) h4 (abs_nonneg _) (by positivity)
      _ = Bd * thetaStar P N1 W.CTheta m := by ring
  have hrest : |∑ i ∈ Finset.range (J k m), lvV Y (i + 1) pt| ≤ Bd * thetaStar P N1 W.CTheta m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i ∈ Finset.range (J k m),
        |lvV Y (i + 1) pt|
          ≤ LC.calM (k m) * Sc.Ystar * (levelGain P N1 m * levelGain P N1 m ^ i) := by
      intro i hi
      have hi' : i + 1 ∈ Finset.range (J k m + 1) := by grind
      have hb := c1s_abs_le_amp (hmem (i + 1) hi') (hamp0 (i + 1)) pt htI
      refine hb.trans ?_
      rw [pow_succ']
      have hC : LC.calC (i + 1) 0 ≤ LC.calM (k m) := by
        apply c1s_calC_le_calM hLC
        have := Finset.mem_range.1 hi; unfold J at this; omega
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hYs.le)
        (mul_nonneg hδ0 (pow_nonneg hδ0 i))
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hgeo := PDE.Analysis.geom_sum_range_le_two hδ0 hδ (J k m)
    calc LC.calM (k m) * Sc.Ystar
          * (levelGain P N1 m * ∑ i ∈ Finset.range (J k m), levelGain P N1 m ^ i)
        ≤ LC.calM (k m) * Sc.Ystar * (levelGain P N1 m * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeo hδ0) (mul_nonneg hM0 hYs.le)
      _ = Sc.Ystar * (LC.calM (k m) * (2 * levelGain P N1 m)) := by ring
      _ ≤ thetaStar P N1 W.CTheta m * P.s0 :=
          mul_le_mul hYΘ (hfac.trans hsmall) (by positivity) hΘs.le
      _ ≤ thetaStar P N1 W.CTheta m * Bd := mul_le_mul_of_nonneg_left hBs hΘs.le
      _ = Bd * thetaStar P N1 W.CTheta m := mul_comm _ _
  linarith

end cascadeLemma_i_sup_closed.aux

open cascadeLemma_i_sup_closed.aux in
/-- Lemma 5.3 (i), sup bound, by Proposition 5.7 (i) (`LevelBoundsStatement.proof`). Beyond the
threshold, under the cascade hypotheses, `|layerTheta| ≤ 2 B thetaStar` on `[0, T*) × ℝ²` whenever
`|F| ≤ B`. -/
theorem cascadeLemma_i_sup_closed.proof : cascadeLemma_i_sup_closed := by
  intro W Lc A Cb P B ε Cprime cj CRc
  obtain ⟨LC, hLC, N57, h57'⟩ := LevelBoundsStatement.proof W Lc A Cb P B ε Cprime cj CRc
  refine ⟨LC, hLC, fun _ ↦ 0, fun _ ↦ le_rfl, max N57 (max 4 (P.s0 ^ (-(20 : ℝ)))), ?_⟩
  intro N1 k S hA hLcV _ hN m hm K Θb Ψb L Minv ah bh Sc Y hyp
  have hN57 : N57 ≤ N1 := (le_max_left _ _).trans hN
  have hN4 : 4 ≤ N1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNs : P.s0 ^ (-(20 : ℝ)) ≤ N1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  exact c1s_main hLC (le_refl _) (h57' N1 k S hA hLcV hN57 m hm K _ L Minv ah bh Sc Y)
    hA.skel.admissible hLcV hN4 hNs hm hyp

end Cascade

end AffineCore
