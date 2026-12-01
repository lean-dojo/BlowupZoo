/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Bridge

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Skeleton.Framework.StageAux.FamilyAtLam
import AffineCore.Skeleton.Framework.StageAux.ReadoutRates
import AffineCore.Skeleton.Framework.StageAux.CarriedDrift
import AffineCore.Skeleton.Framework.StageAux.OldStrainErrorsCore
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Ordered angles and old amplitudes at landing

Helpers of `ClockStepClosed.proof` for the first and fourth clauses of the clock
step. The pair angles `θ_{i,j} = tilt j - tilt i` at the landing time `t_b m` are nonnegative,
ordered and at most `θ_{0,m} ≤ (1 + k_Θ0 εs) s_*` (`cso_k1_of_member`), and the gradient amplitude
of every older layer is at most `3/2 σ_i²` (`cso_oldAmps_of_member`).

Both read their inputs off the family readout at the landing root, which agrees with the protocol
readout on stage `m` (`familyAtLam`). `cso_vartheta_one_tb` keeps the angle between base and first
layer equal to `s_*` through a later stage.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Construction
namespace StageAnalysis
namespace ClockStepOldAux

open AffineCore.StageAnalysis

/-- Pair angles add along a chain: `θ_{i,j} = θ_{i,l} + θ_{l,j}`. -/
private theorem cso_thetaPair_split (S : SkeletonReadout) (i l j : ℕ) (t : ℝ) :
    S.thetaPair i j t = S.thetaPair i l t + S.thetaPair l j t := by
  unfold SkeletonReadout.thetaPair; ring

/-- The angle of a layer with itself is zero. -/
private theorem cso_thetaPair_self (S : SkeletonReadout) (i : ℕ) (t : ℝ) :
    S.thetaPair i i t = 0 := by
  unfold SkeletonReadout.thetaPair; ring

/-- The angle from the base to layer `m` is the sum of the consecutive gaps `ϑ_1 + ... + ϑ_m`. -/
private theorem cso_thetaPair_zero_eq_sum (S : SkeletonReadout) (m : ℕ) (t : ℝ) :
    S.thetaPair 0 m t = ∑ l ∈ Finset.range m, S.vartheta (l + 1) t := by
  induction m with
  | zero => rw [cso_thetaPair_self, Finset.sum_range_zero]
  | succ n ih =>
      have hv : S.vartheta (n + 1) t = S.thetaPair n (n + 1) t := by rfl
      rw [Finset.sum_range_succ, ← ih, hv, cso_thetaPair_split S 0 n (n + 1) t]

/-- If all pair angles `θ_{i,j}` with `i < j ≤ m` are nonnegative, they are ordered: each lies in
`[0, θ_{0,m}]`. -/
private theorem cso_angles_ordered (S : SkeletonReadout) (m : ℕ) (t : ℝ)
    (hnn : ∀ i j : ℕ, i < j → j ≤ m → 0 ≤ S.thetaPair i j t) :
    ∀ i j : ℕ, i ≤ j → j ≤ m → 0 ≤ S.thetaPair i j t ∧ S.thetaPair i j t ≤ S.thetaPair 0 m t := by
  intro i j hij hjm
  have h1 : 0 ≤ S.thetaPair i j t := by
    rcases hij.eq_or_lt with h | h
    · rw [h, cso_thetaPair_self]
    · exact hnn i j h hjm
  have h0i : 0 ≤ S.thetaPair 0 i t := by
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, cso_thetaPair_self]
    · exact hnn 0 i h (hij.trans hjm)
  have hjm' : 0 ≤ S.thetaPair j m t := by
    rcases hjm.eq_or_lt with h | h
    · rw [h, cso_thetaPair_self]
    · exact hnn j m h le_rfl
  refine ⟨h1, ?_⟩
  rw [cso_thetaPair_split S 0 i m t, cso_thetaPair_split S i j m t]
  linarith

/-- The pair angles are nonnegative: from `θ_{0,j} ≥ s_*`, the cone bound
`θ_{i,j} ≥ c_ϑ s_{i+1} / 2` for every pair but the top one, and `ϑ_m ≥ 0`. -/
private theorem cso_pairs_nonneg (S : SkeletonReadout) (P : DesignParams) (W : StageWindows)
    (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} (t : ℝ)
    (hsStar : 0 ≤ P.sStar) (hcvth : 0 ≤ W.cvth)
    (hsn : ∀ q : ℕ, 2 ≤ q → q ≤ m → 0 ≤ S.sTilt P N1 k q)
    (h0 : ∀ j : ℕ, 1 ≤ j → j ≤ m → P.sStar ≤ S.thetaPair 0 j t)
    (hcone : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ m → ¬(i = m - 1 ∧ j = m) →
      1 / 2 * W.cvth * S.sTilt P N1 k (i + 1) ≤ S.thetaPair i j t)
    (htop : 0 ≤ S.vartheta m t) :
    ∀ i j : ℕ, i < j → j ≤ m → 0 ≤ S.thetaPair i j t := by
  intro i j hij hjm
  rcases Nat.eq_zero_or_pos i with hi | hi
  · rw [hi]; exact hsStar.trans (h0 j (by omega) hjm)
  by_cases hlast : i = m - 1 ∧ j = m
  · rw [hlast.1, hlast.2, Skeleton.StageAux.OldStrainErrorsCore.thetaPair_top S m]; exact htop
  · refine le_trans ?_ (hcone i j hi hij hjm hlast)
    exact mul_nonneg (mul_nonneg (by norm_num) hcvth) (hsn (i + 1) (by omega) (by omega))

/-- The total angle at landing: from `ϑ_1 = s_*`, the middle gaps `ϑ_l ≤ 2 C_ϑ (1 + ε) s_l`, the top
gap `ϑ_m ≤ (1 + k εs) s_m`, the cone bound `2 C_ϑ s_l ≤ εs s_*` and the tilt tail, the angle
`θ_{0,m}` is at most `(1 + k_Θ0 εs) s_*`. -/
private theorem cso_theta0m_le (S : SkeletonReadout) (P : DesignParams) (W : StageWindows)
    (L : StageLetters) (N1 : ℝ) (k : ℕ → ℕ) {ε εs : ℝ} {m : ℕ} (hm : 2 ≤ m) (t : ℝ)
    (hsStar : 0 ≤ P.sStar) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) (hεs0 : 0 ≤ εs) (hεs : εs ≤ 1 / 2)
    (hkT : 2 ≤ L.kTheta0) (hCvth : 0 ≤ W.Cvth) (hvh : 1 + L.kVarthetaHi * εs ≤ 2 * W.Cvth)
    (hsn : ∀ q : ℕ, 2 ≤ q → q ≤ m → 0 ≤ S.sTilt P N1 k q)
    (hone : S.vartheta 1 t = P.sStar)
    (hmid : ∀ l : ℕ, 2 ≤ l → l ≤ m - 1 →
      S.vartheta l t ≤ 2 * W.Cvth * (1 + ε) * S.sTilt P N1 k l)
    (htopHi : S.vartheta m t ≤ (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k m)
    (hcone_s : ∀ l : ℕ, 2 ≤ l → l ≤ m → 2 * W.Cvth * S.sTilt P N1 k l ≤ εs * P.sStar)
    (htail : ∑ l ∈ Finset.Icc 2 m, S.sTilt P N1 k l ≤ (1 + εs) * S.sTilt P N1 k 2) :
    S.thetaPair 0 m t ≤ (1 + L.kTheta0 * εs) * P.sStar := by
  have hall : ∀ l : ℕ, 2 ≤ l → l ≤ m →
      S.vartheta l t ≤ 2 * W.Cvth * (1 + ε) * S.sTilt P N1 k l := by
    intro l h2 hlm
    rcases (Nat.lt_or_ge l m) with hlt | hge
    · exact hmid l h2 (by omega)
    · have hl : l = m := le_antisymm hlm hge
      rw [hl]
      refine htopHi.trans ?_
      have hs := hsn m hm le_rfl
      have h2 : 2 * W.Cvth ≤ 2 * W.Cvth * (1 + ε) := by nlinarith
      exact (mul_le_mul_of_nonneg_right hvh hs).trans (mul_le_mul_of_nonneg_right h2 hs)
  have hsplit : S.thetaPair 0 m t = S.vartheta 1 t + ∑ l ∈ Finset.Icc 2 m, S.vartheta l t := by
    rw [cso_thetaPair_zero_eq_sum, Finset.range_eq_Ico]
    have himg : Finset.Icc 2 m = (Finset.Ico 1 m).image (fun l ↦ l + 1) := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
      constructor
      · intro h; exact ⟨q - 1, by omega, by omega⟩
      · rintro ⟨l, hl, rfl⟩; omega
    rw [himg, Finset.sum_image (fun a _ b _ h ↦ by simpa using h)]
    have h01 : Finset.Ico 0 m = insert 0 (Finset.Ico 1 m) := by grind
    rw [h01, Finset.sum_insert (by simp)]
  have hsum : ∑ l ∈ Finset.Icc 2 m, S.vartheta l t ≤
      2 * W.Cvth * (1 + ε) * ∑ l ∈ Finset.Icc 2 m, S.sTilt P N1 k l := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl ↦
      hall l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2
  have hs2 : 2 * W.Cvth * S.sTilt P N1 k 2 ≤ εs * P.sStar := hcone_s 2 le_rfl hm
  have hC : 0 ≤ 2 * W.Cvth := by linarith
  have htail' : 2 * W.Cvth * (1 + ε) * ∑ l ∈ Finset.Icc 2 m, S.sTilt P N1 k l ≤
      (1 + ε) * (1 + εs) * (εs * P.sStar) := by
    have h1 : 2 * W.Cvth * (1 + ε) * ∑ l ∈ Finset.Icc 2 m, S.sTilt P N1 k l ≤
        2 * W.Cvth * (1 + ε) * ((1 + εs) * S.sTilt P N1 k 2) :=
      mul_le_mul_of_nonneg_left htail (mul_nonneg hC (by linarith))
    have h2 : 2 * W.Cvth * (1 + ε) * ((1 + εs) * S.sTilt P N1 k 2) =
        (1 + ε) * (1 + εs) * (2 * W.Cvth * S.sTilt P N1 k 2) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hs2 (by positivity))
  have hsmall : (1 + ε) * (1 + εs) * (εs * P.sStar) ≤ L.kTheta0 * εs * P.sStar := by
    have h15 : (1 + ε) * (1 + εs) ≤ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right (h15.trans hkT) (mul_nonneg hεs0 hsStar)
    linarith
  rw [hsplit, hone]
  linarith

/-- The first clause of the clock step from nonnegativity and the total angle bound. -/
private theorem cso_k1 (S : SkeletonReadout) (P : DesignParams) (L : StageLetters) {εs : ℝ} {m : ℕ}
    (t : ℝ) (hnn : ∀ i j : ℕ, i < j → j ≤ m → 0 ≤ S.thetaPair i j t)
    (h0m : S.thetaPair 0 m t ≤ (1 + L.kTheta0 * εs) * P.sStar) :
    (∀ i j : ℕ, i ≤ j → j ≤ m → 0 ≤ S.thetaPair i j t ∧ S.thetaPair i j t ≤ S.thetaPair 0 m t) ∧
      S.thetaPair 0 m t ≤ (1 + L.kTheta0 * εs) * P.sStar :=
  ⟨cso_angles_ordered S m t hnn, h0m⟩

/-- First and second clauses of the clock step for the protocol readout: at `t_b m` all pair angles
lie in `[0, θ_{0,m}]` and `θ_{0,m} ≤ (1 + k_Θ0 εs) s_*`. The cone and landing bounds of the family
readout at the root are transported to the protocol readout through `FamilyAtLam`. -/
theorem cso_k1_of_member (W : StageWindows) (L : StageLetters) (P : DesignParams) {ε εs : ℝ}
    (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} (hm : 2 ≤ m)
    (hW : W.Valid) (hL : L.Valid) (hDom : L.Dominates W P) (hP : P.Admissible)
    (hε : 0 < ε) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs)
    (hAt : FamilyAtLam W P N1 k m)
    (htIB : (Protocol.readout W P N1 k).tIn m ≤ (Protocol.readout W P N1 k).tB m)
    (hsn : ∀ q : ℕ, 2 ≤ q → q ≤ m → 0 ≤ (Protocol.readout W P N1 k).sTilt P N1 k q)
    (hRcone : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ m → ¬(i = m - 1 ∧ j = m) →
      1 / 2 * W.cvth *
          (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).sTilt P N1 k
            (i + 1) ≤
        (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).thetaPair i j
          ((Protocol.readout W P N1 k).tB m) ∧
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).thetaPair i j
          ((Protocol.readout W P N1 k).tB m) ≤
        2 * W.Cvth * (1 + ε) *
          (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).sTilt P N1 k
            (i + 1))
    (hR0 : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      P.sStar ≤ (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).thetaPair
          0 j ((Protocol.readout W P N1 k).tB m) ∧
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).thetaPair 0 j
          ((Protocol.readout W P N1 k).tB m) ≤ (1 + ε) * P.sStar)
    (hLVd : ∀ t ∈ (Protocol.readout W P N1 k).Wwin m,
      0 < (Protocol.readout W P N1 k).vartheta m t ∧
      (Protocol.readout W P N1 k).vartheta m t ≤
        (1 + L.kVarthetaHi * εs) * (Protocol.readout W P N1 k).sTilt P N1 k m ∧
      1 - L.kZeta2 * εs ≤ ((Protocol.readout W P N1 k).zeta m t) 1)
    (hone : (Protocol.readout W P N1 k).vartheta 1 ((Protocol.readout W P N1 k).tB m) = P.sStar)
    (hcone_s : ∀ l : ℕ, 2 ≤ l → l ≤ m →
      2 * W.Cvth * (Protocol.readout W P N1 k).sTilt P N1 k l ≤ εs * P.sStar)
    (htail : ∑ l ∈ Finset.Icc 2 m, (Protocol.readout W P N1 k).sTilt P N1 k l ≤
      (1 + εs) * (Protocol.readout W P N1 k).sTilt P N1 k 2) :
    (∀ i j : ℕ, i ≤ j → j ≤ m →
      0 ≤ (Protocol.readout W P N1 k).thetaPair i j ((Protocol.readout W P N1 k).tB m) ∧
      (Protocol.readout W P N1 k).thetaPair i j ((Protocol.readout W P N1 k).tB m) ≤
        (Protocol.readout W P N1 k).thetaPair 0 m ((Protocol.readout W P N1 k).tB m)) ∧
    (Protocol.readout W P N1 k).thetaPair 0 m ((Protocol.readout W P N1 k).tB m) ≤
      (1 + L.kTheta0 * εs) * P.sStar := by
  set S := Protocol.readout W P N1 k
  set R := Protocol.familyReadout W P N1 k m (S.lam m)
  set tb := S.tB m
  have htbI : tb ∈ Icc (S.tIn m) (S.tB m) := ⟨htIB, le_rfl⟩
  have hsT : ∀ q : ℕ, R.sTilt P N1 k q = S.sTilt P N1 k q := fun q ↦ rfl
  have hθ : ∀ i j : ℕ, i ≤ m → j ≤ m → R.thetaPair i j tb = S.thetaPair i j tb :=
    fun i j hi hj ↦ Skeleton.StageAux.FamilyAtLam.atLam_thetaPair_eq hAt htbI hi hj
  have hsStar : 0 ≤ P.sStar := hP.sStar_pos.le
  have hcvth : 0 ≤ W.cvth := hW.cvth_pos.le
  have hCvth : 0 ≤ W.Cvth := (zero_lt_one.trans hW.Cvth_gt).le
  have hε4 : ε ≤ 1 / 4 := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεsh : εs ≤ 1 / 2 := hsmall.epss_le_half
  have hkT : 2 ≤ L.kTheta0 := by
    have h1 := hDom.kTheta0_dom2
    have h2 := hDom.kVarthetaHi_dom
    have := hL.kChi_pos; have := hL.kChi1_pos
    linarith
  have hvh : 1 + L.kVarthetaHi * εs ≤ 2 * W.Cvth := by
    have h1 := hsmall.vth_real
    have := hL.kVarthetaFloor_pos; have := hL.kGrowthDrift_pos; have := hL.kBlendDrift_pos
    have hC := hW.Cvth_gt
    nlinarith
  have htop := hLVd tb htbI
  have hnn : ∀ i j : ℕ, i < j → j ≤ m → 0 ≤ S.thetaPair i j tb := by
    refine cso_pairs_nonneg S P W N1 k tb hsStar hcvth hsn ?_ ?_ htop.1.le
    · intro j hj hjm
      rw [← hθ 0 j (Nat.zero_le m) hjm]; exact (hR0 j hj hjm).1
    · intro i j hi hij hjm hne
      rw [← hθ i j (by omega) hjm, ← hsT]; exact (hRcone i j hi hij hjm hne).1
  refine cso_k1 S P L tb hnn ?_
  refine cso_theta0m_le S P W L N1 k hm tb hsStar hε.le hε4 hεs.le hεsh hkT hCvth hvh hsn hone
    ?_ htop.2.1 hcone_s htail
  intro l h2 hlm
  have h := (hRcone (l - 1) l (by omega) (by omega) (by omega) (by omega)).2
  rw [hθ (l - 1) l (by omega) (by omega), Skeleton.StageAux.OldStrainErrorsCore.thetaPair_top, hsT,
    show l - 1 + 1 = l by omega] at h
  exact h

/-- Fourth-clause input of the clock step: every older layer `1 ≤ i ≤ m - 1` has gradient amplitude
at most `3/2 σ_i²` at `t_b m`, from the hold bound `A_j / σ_j² ≤ 1 + k εs` of the family readout and
the small correction `epsA`. -/
theorem cso_oldAmps_of_member (W : StageWindows) (L : StageLetters) (P : DesignParams)
    {ε εs : ℝ} (N1 : ℝ) (k : ℕ → ℕ) {m : ℕ} (hm : 2 ≤ m)
    (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl) (hsmall : SmallEnough W L P ε εs)
    (hAt : FamilyAtLam W P N1 k m)
    (htIB : (Protocol.readout W P N1 k).tIn m ≤ (Protocol.readout W P N1 k).tB m)
    (hσ : ∀ i : ℕ, 1 ≤ i → i ≤ m - 1 → 0 < (Protocol.readout W P N1 k).sigma i)
    (hRold : ∀ j : ℕ, 1 ≤ j → j ≤ m - 2 →
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).Aamp P N1 j
          ((Protocol.readout W P N1 k).tB m) /
        (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).sigma j ^ 2 ≤
        1 + L.kAmpHold * εs)
    (hReps : |epsA P N1 (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)) m
        ((Protocol.readout W P N1 k).tB m)| ≤ L.kEpsA * εs) :
    ∀ i : ℕ, 1 ≤ i → i ≤ m - 1 →
      (Protocol.readout W P N1 k).Aamp P N1 i ((Protocol.readout W P N1 k).tB m) ≤
        3 / 2 * (Protocol.readout W P N1 k).sigma i ^ 2 := by
  set S := Protocol.readout W P N1 k
  set R := Protocol.familyReadout W P N1 k m (S.lam m)
  intro i hi him
  have htbI : S.tB m ∈ Icc (S.tIn m) (S.tB m) := ⟨htIB, le_rfl⟩
  have hσi := hσ i hi him
  have hσ2 : 0 < S.sigma i ^ 2 := pow_pos hσi 2
  have hε4 : ε ≤ 1 / 4 := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsig : R.sigma i = S.sigma i := rfl
  have hA : R.Aamp P N1 i (S.tB m) = S.Aamp P N1 i (S.tB m) :=
    Skeleton.StageAux.FamilyAtLam.atLam_Aamp_eq hAt htbI (by omega)
  have hratio : S.Aamp P N1 i (S.tB m) / S.sigma i ^ 2 ≤ 3 / 2 := by
    rcases Nat.lt_or_ge i (m - 1) with hlt | hge
    · have h := hRold i hi (by omega)
      rw [hA, hsig] at h
      have := hsmall.ampHold_eps
      linarith
    · have hieq : i = m - 1 := le_antisymm him hge
      have h := (abs_le.1 hReps).2
      unfold epsA at h
      rw [← hieq] at h
      rw [hA, hsig] at h
      have := hsmall.epsA_half
      linarith
  rwa [div_le_iff₀ hσ2] at hratio

/-- The angle between the base and the first layer stays `s_*` through stage `n + 1`: it equals
`s_*` at the planting time and the stage solution keeps it, so it equals `s_*` at the landing
time. -/
theorem cso_vartheta_one_tb (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ}
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.readout W P N1 k).lam (n + 1)))
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.readout W P N1 k).lam (n + 1))))
    (hRchart : ∀ t ∈ Icc (Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n)
        (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n),
      0 < ((Protocol.familyReadout W P N1 k (n + 1) ((Protocol.readout W P N1 k).lam (n + 1))).zeta
        1 t) 1)
    (hAt : FamilyAtLam W P N1 k (n + 1))
    (hIB : (Protocol.readout W P N1 k).tIn (n + 1) ≤ (Protocol.readout W P N1 k).tB (n + 1))
    (h01 : (Protocol.readout W P N1 k).vartheta 1 ((Protocol.readout W P N1 k).tIn (n + 1)) =
      P.sStar) :
    (Protocol.readout W P N1 k).vartheta 1 ((Protocol.readout W P N1 k).tB (n + 1)) = P.sStar := by
  set S := Protocol.readout W P N1 k
  set pd := Protocol.protocolData W.CS P N1 k
  set R := Protocol.familyReadout W P N1 k (n + 1) (S.lam (n + 1))
  have e1 : S.tIn (n + 1) = Protocol.Readout.tIn pd n :=
    Skeleton.StageAux.Bridge.readout_tIn_succ W P N1 k n
  have e2 : S.tB (n + 1) = Protocol.Readout.tB pd n :=
    Skeleton.StageAux.Bridge.readout_tB_succ W P N1 k n
  have etin : Protocol.Readout.tIn pd n = (Protocol.Readout.stageSetup pd n).tin := rfl
  have etb : Protocol.Readout.tB pd n = (Protocol.Readout.stageSetup pd n).tb pd.pr pd.th := rfl
  have hIB' : Protocol.Readout.tIn pd n ≤ Protocol.Readout.tB pd n := by rw [← e1, ← e2]; exact hIB
  have hR : ∀ t ∈ Icc (Protocol.Readout.tIn pd n) (Protocol.Readout.tB pd n), R.vartheta 1 t =
      Skeleton.StageAux.BoxesGeneric.varthetaIdx (Protocol.Readout.stageSetup pd n).P
        ((Protocol.Readout.stageSetup pd n).family pd.pr pd.th (S.lam (n + 1)) t)
        ⟨0, Nat.succ_pos n⟩ := by
    intro t ht
    rw [Skeleton.StageAux.Bridge.vartheta_one,
      Skeleton.StageAux.ReadoutRates.phi_state_eq W P N1 k _ ht ⟨0, Nat.succ_pos n⟩,
      Skeleton.StageAux.Bridge.familyReadout_psi_eq W P N1 k _ ⟨ht.1, ht.2⟩]
    unfold Skeleton.StageAux.BoxesGeneric.varthetaIdx
    rw [dite_eq_left rfl]
    change _ = Skeleton.StageAux.BoxesGrowth.tiltChart _ _ _ - -_
    unfold Skeleton.StageAux.BoxesGrowth.tiltChart
    ring
  have hchart : ∀ t ∈ Icc (Protocol.Readout.stageSetup pd n).tin
      ((Protocol.Readout.stageSetup pd n).tb pd.pr pd.th),
      0 < Readings.zeta (Protocol.Readout.stageSetup pd n).P
        ((Protocol.Readout.stageSetup pd n).family pd.pr pd.th (S.lam (n + 1)) t)
        ⟨0, Nat.succ_pos n⟩ 1 := by
    intro t ht
    have ht' : t ∈ Icc (Protocol.Readout.tIn pd n) (Protocol.Readout.tB pd n) := ht
    have h := hRchart t ht'
    have hz := Skeleton.StageAux.ReadoutRates.zeta_state_eq W P N1 k (S.lam (n + 1)) ht'
      ⟨0, Nat.succ_pos n⟩
    rw [← hz]
    simpa using h
  have key := Skeleton.StageAux.CarriedDrift.c3_varthetaIdx_first_const hsol hchart
    (t := (Protocol.Readout.stageSetup pd n).tb pd.pr pd.th)
    ⟨by rw [← etin, ← etb]; exact hIB', le_rfl⟩
  have hRB := hR (Protocol.Readout.tB pd n) ⟨hIB', le_rfl⟩
  have hRI := hR (Protocol.Readout.tIn pd n) ⟨le_rfl, hIB'⟩
  rw [etb] at hRB
  rw [etin] at hRI
  have hSB : S.vartheta 1 (S.tB (n + 1)) = R.vartheta 1 (S.tB (n + 1)) :=
    (Skeleton.StageAux.FamilyAtLam.atLam_vartheta_eq hAt ⟨hIB, le_rfl⟩ (by omega)).symm
  have hSI : S.vartheta 1 (S.tIn (n + 1)) = R.vartheta 1 (S.tIn (n + 1)) :=
    (Skeleton.StageAux.FamilyAtLam.atLam_vartheta_eq hAt ⟨le_rfl, hIB⟩ (by omega)).symm
  rw [hSB, e2, etb, hRB, key, ← hRI, ← etin, ← e1, ← hSI, h01]

end ClockStepOldAux
end StageAnalysis
end Construction
end AffineCore
