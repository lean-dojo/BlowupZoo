/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Construction.TimeRegularity.TransferRows
import AffineCore.Gauge.Construction.TimeRegularity.TransferWindows
import AffineCore.Gauge.Construction.TimeRegularity.TransferSums
import AffineCore.Gauge.Framework.Ladder.PiControl
import AffineCore.Gauge.Proofs.TimeRegularity.SteeringSums
import AffineCore.Gauge.Proofs.TimeRegularity.ClockSums
import AffineCore.Gauge.Proofs.TimeRegularity.SinCosControl
import AffineCore.Skeleton.Construction.OrderChoice
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import BoussinesqBlowup.Kit.ODE
import Mathlib.Analysis.Real.Pi.Bounds
import PDE.Analysis.Normed.PiLp.CoordinateProjection

public import AffineCore.Gauge.Proofs.TimeRegularity.GaugeBounds.LadderItems
import AffineCore.Gauge.Proofs.TimeRegularity.LadderBounds
import AffineCore.Gauge.Proofs.TimeRegularity.SteeringSumBound
import AffineCore.Skeleton.Proofs.ScheduleFactsClosed

/-!
# Proposition 4.20: the ladder bounds in the gauge of Theorem A

Proposition 4.20 restates the ladder bounds of Proposition 4.11 in the gauge `Π_m` of Theorem A:
under the hypotheses of Theorem A every readout in standing satisfies the items `Pi1` to `Pi8` at
every stage (`GaugeBoundsStatement.proof`). Item 3 passes through `sin` and `cos` by Lemma 4.19
(ii) (`directionControl_of_tiltControl`), and items 7 and 8 bound `Θ_m` and `Ω̂_m` through the top
pair (`thetaControl_of_ladderBounds`, `omegaHatControl_of_ladderBounds`). The constants of the items
are collected into one constant sequence `maxItemConst`; items 1 and 4 take `C` itself, and items 7
and 8 take `C_j (1 + Ĉ_Ω)`. Items 1, 2, 4 and 5 are in
`AffineCore.Gauge.Proofs.TimeRegularity.GaugeBounds.LadderItems`.
-/

public section

noncomputable section
open Set Filter Topology
open scoped ContDiff
open AffineCore.StageAnalysis
namespace AffineCore.TimeRegularity
open SkeletonReadout Ladders TransferAux BoussinesqBlowup
namespace GaugeBoundsStatement
open TransferAux
open AffineCore.StageAnalysis SkeletonReadout Ladders TransferAux BoussinesqBlowup

/-- The derivative constants `max 1 (C'_2j (c_unit + c_Q^j))` fed to Lemma 4.19 (ii). -/
private def tiltDerivConst (A : Letters) (CPi2 : ℕ → ℝ) : ℕ → ℝ :=
  fun j ↦ max 1 (CPi2 j * (A.cUnit + A.cQ ^ j))

/-- `tiltDerivConst` is a constant sequence. -/
private theorem isConstSeq_tiltDerivConst (A : Letters) (CPi2 : ℕ → ℝ) :
    IsConstSeq (tiltDerivConst A CPi2) :=
  fun _ ↦ le_max_left _ _

/-- The constants of item 3, twice the constants of Lemma 4.19 (ii) for `D3`. -/
private def directionItemConst (A : Letters) (CPi2 : ℕ → ℝ) : ℕ → ℝ :=
  fun j ↦ 2 * Classical.choose (SinCosControlStatement.proof
    (tiltDerivConst A CPi2) (isConstSeq_tiltDerivConst A CPi2)) j

/-- `F3_j ≥ 1`. -/
private theorem one_le_directionItemConst (A : Letters) (CPi2 : ℕ → ℝ) (j : ℕ) :
    1 ≤ directionItemConst A CPi2 j := by
  have := (Classical.choose_spec
    (SinCosControlStatement.proof (tiltDerivConst A CPi2) (isConstSeq_tiltDerivConst A CPi2))).1 j
  unfold directionItemConst; linarith

/-- The basis vectors have norm at most `1`. -/
private theorem norm_e_le_one (i : Fin 2) : ‖(e i : R2)‖ ≤ 1 := by
  have h : ‖(e i : R2)‖ = 1 := by simp [e]
  exact h.le

/-- Item 3, from Lemma 4.19 (ii): the directions, their perpendiculars and `sin`, `cos` of the tilts
are `Π_m`-controlled with size `1`. -/
private theorem directionControl_of_tiltControl {W : StageWindows} {A : Letters} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (CPi2 : ℕ → ℝ)
    (hPi : ∀ m : ℕ, 1 ≤ m → 1 ≤ gaugePi P N1 m)
    (hPi2 : ∀ m : ℕ, 1 ≤ m → Pi2 A CPi2 (Q P) (gaugePi P N1) S.tIn S.Tstar S.tilt m)
    (C' : ℕ → ℝ) (hC' : ∀ j, directionItemConst A CPi2 j ≤ C' j) :
    ∀ m : ℕ, 1 ≤ m →
      Pi3 C' (Q P) (gaugePi P N1) S.tIn S.Tstar S.ehat (fun i t ↦
        Mat2.perp (S.ehat i t)) S.tilt m := by
  intro m hm i him
  obtain ⟨hKc, hKspec⟩ := Classical.choose_spec
    (SinCosControlStatement.proof (tiltDerivConst A CPi2) (isConstSeq_tiltDerivConst A CPi2))
  have hK : ∀ j, 2 * Classical.choose (SinCosControlStatement.proof (tiltDerivConst A CPi2)
      (isConstSeq_tiltDerivConst A CPi2)) j ≤ C' j :=
    fun j ↦ hC' j
  set K := Classical.choose
    (SinCosControlStatement.proof (tiltDerivConst A CPi2) (isConstSeq_tiltDerivConst A CPi2))
  have hP1 : 1 ≤ gaugePi P N1 m := hPi m hm
  have hP0 : 0 ≤ gaugePi P N1 m := zero_le_one.trans hP1
  have hφ : ContDiffOn ℝ ∞ (S.tilt i) (Ico (S.tIn m) S.Tstar) := transfer_tilt_smooth hS him hm
  have hbd : ∀ kk : ℕ, 1 ≤ kk → kk ≤ Q P m → ∀ t ∈ Ico (S.tIn m) S.Tstar,
      ‖iteratedDerivWithin kk (S.tilt i) (Ico (S.tIn m) S.Tstar) t‖ ≤
        tiltDerivConst A CPi2 kk * gaugePi P N1 m ^ kk := by
    intro kk hk1 hk2 t ht
    refine (hPi2 m hm i him kk hk1 hk2 t ht).trans ?_
    unfold unitTwo tiltDerivConst
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hP0 _)
  obtain ⟨hsin, hcos⟩ := hKspec (Q P m) (S.tIn m) S.Tstar (gaugePi P N1 m) (S.tilt i) hφ hbd
  have hKC' : ∀ kk, K kk ≤ C' kk := fun kk ↦ by have := hK kk; have := hKc kk; linarith
  have hmono : ∀ {f : ℝ → ℝ}, IsPiControlled K (Q P m) (S.tIn m) S.Tstar f 1 (gaugePi P N1 m) →
      IsPiControlled C' (Q P m) (S.tIn m) S.Tstar f 1 (gaugePi P N1 m) := fun h ↦
    h.piMonoEnvelope fun kk _ ↦ by
      rw [mul_one, mul_one]
      exact mul_le_mul_of_nonneg_right (hKC' kk) (pow_nonneg hP0 _)
  have he := IsPiControlled.piAddSame hP0 (hsin.piSmulConst (e 0 : R2) (norm_e_le_one 0))
    (hcos.piSmulConst (e 1 : R2) (norm_e_le_one 1))
  have he' : IsPiControlled C' (Q P m) (S.tIn m) S.Tstar (S.ehat i) 1 (gaugePi P N1 m) := by
    refine (he.piMonoEnvelope fun kk _ ↦ ?_).piCongr fun t _ ↦ ?_
    · have := hK kk
      nlinarith [pow_nonneg hP0 kk]
    · rw [AffineCore.SkeletonReadout.ehat_eq_unitAt_tilt]; rfl
  have hperp : IsPiControlled C' (Q P m) (S.tIn m) S.Tstar (fun t ↦ Mat2.perp (S.ehat i t)) 1
      (gaugePi P N1 m) :=
    (he'.piClm Mat2.rotGen AffineCore.Planar.norm_rotGen.le).piCongr fun t _ ↦
      (Mat2.rotGen_apply _).symm
  exact ⟨he', hperp, hmono hsin, hmono hcos⟩

/-- `Π_m^k ≤ unitTwo` for `c_unit ≥ 0` and `c_Q ≥ 1`. -/
private theorem pow_le_unitTwo {cU cQ : ℝ} {Pi : ℕ → ℝ} (hcU : 0 ≤ cU) (hcQ : 1 ≤ cQ)
    {m : ℕ} (hPi : 0 ≤ Pi m) (k : ℕ) : Pi m ^ k ≤ unitTwo cU cQ Pi m k := by
  unfold unitTwo
  have h1 : (1 : ℝ) ≤ cU + cQ ^ k := by nlinarith [one_le_pow₀ (n := k) hcQ]
  calc Pi m ^ k = 1 * Pi m ^ k := (one_mul _).symm
    _ ≤ (cU + cQ ^ k) * Pi m ^ k := mul_le_mul_of_nonneg_right h1 (pow_nonneg hPi k)

/-- The ladder sum of the E3 weights is bounded by the clock sum. -/
private theorem ladderSum_clockQuotPlus_le_clockSum {sig X : ℕ → ℝ} {m l k : ℕ} {SP : ℝ}
    (hSP : 0 ≤ SP) (hsig : ∀ j, 0 < sig j) (hX : ∀ j, 0 ≤ X j) (hsum : ClockSummable sig X m k) :
    ladderSum X (fun j ↦ if m ≤
      j then SP * (sig (m - 1) / sig m) * clockQuotPlus sig m j else 0) l k ≤
      SP * (sig (m - 1) / sig m) * (X m ^ k + clockSum sig X m k) := by
  have hr : 0 ≤ sig (m - 1) / sig m := div_nonneg (hsig _).le (hsig _).le
  have hc : 0 ≤ SP * (sig (m - 1) / sig m) := mul_nonneg hSP hr
  have hsplit : ∀ j, (if m ≤ j then SP * (sig (m - 1) / sig m) * clockQuotPlus sig m j else 0) =
      (if j = m then SP * (sig (m - 1) / sig m) else 0) +
        SP * (sig (m - 1) / sig m) * (if m + 1 ≤ j then clockQuot sig m j else 0) := by
    intro j
    unfold clockQuotPlus
    by_cases h1 : j = m
    · subst h1; simp
    · by_cases h2 : m ≤ j
      · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_right h1, ite_eq_left (by omega)]; ring
      · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (by omega)]; ring
  have heq : ladderSum X (fun j ↦
      if m ≤ j then SP * (sig (m - 1) / sig m) * clockQuotPlus sig m j else 0) l k =
      ladderSum X (fun j ↦ if j = m then SP * (sig (m - 1) / sig m) else 0) l k +
        ladderSum X (fun j ↦ SP * (sig (m - 1) / sig m) *
          (if m + 1 ≤ j then clockQuot sig m j else 0)) l k := by
    rw [← transfer_ladderSum_add]
    unfold ladderSum
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [hsplit j]
  rw [heq, mul_add]
  refine add_le_add ?_ ?_
  · unfold ladderSum
    by_cases hm : m ∈ Finset.range (l + 1)
    · rw [Finset.sum_eq_single_of_mem m hm (fun j _ hne ↦ by simp [hne])]
      simp
    · rw [Finset.sum_eq_zero (fun j hj ↦ by grind)]
      exact mul_nonneg hc (pow_nonneg (hX m) k)
  · rw [transfer_ladderSum_smul]
    refine mul_le_mul_of_nonneg_left ?_ hc
    have := transfer_ladderSum_le_clockSum (c := 1) zero_le_one hsum
      (fun j ↦ transfer_clockTerm_nonneg hsig hX m k j)
      (a := fun j ↦ if m + 1 ≤ j then clockQuot sig m j else 0) (l := l)
      (fun j _ ↦ by unfold clockTerm; split_ifs <;> simp)
    simpa using this

/-- After the landing, the derivatives of `Θ_m` are bounded through the top pair. -/
private theorem norm_iteratedDerivWithin_Theta_le_after_landing {W : StageWindows} {A : Letters}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ}
    (hS : ReadoutFacts W P ε N1 k S) (hI : LadderBounds W P B ε N1 k S C)
    (h18b : ∀ m : ℕ, 1 ≤ m → ClockSums A P N1 k S m) (hC : MasterConstFamily C) (hcU : 0 ≤ A.cUnit)
    (hcQ : 1 ≤ A.cQ) (hε : 0 < ε ∧ ε ≤ 1 / 4) (hPi : ∀ m : ℕ, 1 ≤ m → 0 ≤ gaugePi P N1 m)
    (hXPi : ∀ m : ℕ, 1 ≤ m → rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) m ≤ gaugePi P N1 m)
    (hX0 : ∀ j, 0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j) {m l : ℕ} (hm : 1 ≤ m)
    (hml : m + 1 ≤ l) {j : ℕ} (hj : 1 ≤ j) (hjQ : j ≤ Q P m) {t : ℝ} (ht : t ∈ S.Wwin l) :
    ‖iteratedDerivWithin j (S.Theta m) (S.Wwin l) t‖ ≤
      C j * (thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j) := by
  set X : ℕ → ℝ := rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)
  have hrow := transfer_row_E3 hI (Q P m) (l := l) (by omega) m hm hml
  have hder := hrow.2.2 j hj hjQ t ht
  have hneg : iteratedDerivWithin j (S.Pamp m) (S.Wwin l) t =
      -iteratedDerivWithin j (S.Theta m) (S.Wwin l) t := by
    change iteratedDerivWithin j (fun s ↦ -S.Theta m s) (S.Wwin l) t = _
    exact iteratedDerivWithin_fun_neg (S.Theta m)
  have hder' : ‖iteratedDerivWithin j (S.Theta m) (S.Wwin l) t‖ ≤
      C j * ladderSum X (fun i ↦ if m ≤ i then (1 + 2 * ε) * S.Pamp m (S.tB m) *
        (S.sigma (m - 1) / S.sigma m) * clockQuotPlus S.sigma m i else 0) l j := by
    have := hder
    rw [show S.Wwin l = Icc (S.tIn l) (S.tB l) from rfl] at hneg
    rw [hneg, norm_neg] at this
    exact this
  have htB : S.tB m ∈ S.Iwin m :=
    ⟨((hS.tIn_lt_tA hm).trans ((hS.tA_lt_tOne hm).trans (hS.tOne_lt_tB hm))).le,
    hS.tB_lt_Tstar hm⟩
  have hθ := hS.theta_bound hm htB
  have hθneg := hS.theta_neg hm htB
  have hP0 : 0 ≤ S.Pamp m (S.tB m) := by unfold SkeletonReadout.Pamp; linarith
  have hPle : S.Pamp m (S.tB m) ≤ thetaStar P N1 W.CTheta m := by
    unfold SkeletonReadout.Pamp; rw [abs_of_neg hθneg] at hθ; exact hθ.2
  have hth0 : 0 ≤ thetaStar P N1 W.CTheta m := (abs_nonneg _).trans hθ.2
  have hSP0 : 0 ≤ (1 + 2 * ε) * S.Pamp m (S.tB m) := mul_nonneg (by linarith) hP0
  have hsep := (hS.sigma_separation hm).1
  have hσ := hS.sigma_pos
  have hε0 : ε ≠ 0 := hε.1.ne'
  have hratio : S.sigma (m - 1) / S.sigma m ≤ ε := by
    rw [div_le_iff₀ (hσ m)]
    calc S.sigma (m - 1) = ε * (ε⁻¹ * S.sigma (m - 1)) := by rw [← mul_assoc,
        mul_inv_cancel₀ hε0, one_mul]
      _ ≤ ε * S.sigma m := mul_le_mul_of_nonneg_left hsep hε.1.le
  have hratio0 : 0 ≤ S.sigma (m - 1) / S.sigma m := div_nonneg (hσ _).le (hσ _).le
  obtain ⟨hsum, hclock⟩ := (h18b m hm).1 j hjQ m le_rfl
  have hlad := ladderSum_clockQuotPlus_le_clockSum (m := m) (l := l) (k := j) hSP0 hσ hX0 hsum
  have hU0 : 0 ≤ unitTwo A.cUnit A.cQ (gaugePi P N1) m j := by
    unfold unitTwo; exact mul_nonneg (add_nonneg hcU (pow_nonneg (zero_le_one.trans hcQ) j))
        (pow_nonneg (hPi m hm) j)
  have hXm : X m ^ j ≤ unitTwo A.cUnit A.cQ (gaugePi P N1) m j :=
    (pow_le_pow_left₀ (hX0 m) (hXPi m hm) j).trans (pow_le_unitTwo hcU hcQ (hPi m hm) j)
  have hCj : 0 ≤ C j := zero_le_one.trans (hC.1 j)
  refine hder'.trans (mul_le_mul_of_nonneg_left ?_ hCj)
  refine hlad.trans ?_
  have hcs0 : 0 ≤ clockSum S.sigma X m j := tsum_nonneg fun i ↦
      transfer_clockTerm_nonneg hσ hX0 m j i
  have h12 : 0 ≤ 1 + 2 * ε := by linarith
  calc (1 + 2 * ε) * S.Pamp m (S.tB m) * (S.sigma (m - 1) / S.sigma m) *
        (X m ^ j + clockSum S.sigma X m j)
      ≤ ((1 + 2 * ε) * thetaStar P N1 W.CTheta m) * ε *
        (2 * unitTwo A.cUnit A.cQ (gaugePi P N1) m j) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hPle h12) hratio hratio0
          (mul_nonneg h12 hth0)) (by linarith) (add_nonneg (pow_nonneg (hX0 m) j) hcs0)
          (mul_nonneg (mul_nonneg h12 hth0) hε.1.le)
    _ = ((1 + 2 * ε) * ε * 2) *
        (thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j) := by ring
    _ ≤ 1 * (thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hth0 hU0)
        nlinarith [hε.1, hε.2]
    _ = _ := one_mul _

/-- `Θ_l` is the first coordinate of the top pair. -/
private theorem Theta_eq_proj_Ytop (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (l : ℕ) (s : ℝ) :
    S.Theta l s = (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ) (S.Ytop P N1 l s) := by
  simp [SkeletonReadout.Ytop, Mat2.e_apply]

/-- Each coordinate of the top profile obeys the same derivative bound on the window. -/
private theorem norm_iteratedDerivWithin_proj_Ytop_le {W : StageWindows} {A : Letters}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ}
    (hS : ReadoutFacts W P ε N1 k S) (hI : LadderBounds W P B ε N1 k S C)
    (hC : MasterConstFamily C)
    (hOm0 : 0 ≤ W.COmHat) (hcU : 0 ≤ A.cUnit) (hcQ : 1 ≤ A.cQ)
    (hPi : ∀ m : ℕ, 1 ≤ m → 0 ≤ gaugePi P N1 m)
    (hXPi : ∀ m : ℕ, 1 ≤ m → rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) m ≤ gaugePi P N1 m)
    (hX0 : ∀ j, 0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j)
    {m : ℕ} (hm : 1 ≤ m) {j : ℕ} (hj : 1 ≤ j) (hjQ : j ≤ Q P m) {t : ℝ} (ht : t ∈ S.Wwin m)
    (i : Fin 2) {f : ℝ → ℝ} (hf : ∀ s, f s =
      (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) (S.Ytop P N1 m s)) :
    ‖iteratedDerivWithin j f (S.Wwin m) t‖ ≤
      C j *
        ((1 + W.COmHat) * (thetaStar P N1 W.CTheta m *
          unitTwo A.cUnit A.cQ (gaugePi P N1) m j)) := by
  obtain ⟨hsmY, hsizeY, hops⟩ := transfer_row_E6 hI (Q P m) (l := m) hm
  obtain ⟨Pc, -, hPt⟩ := hops j hj hjQ
  obtain ⟨hPn, hPeq⟩ := hPt t ht
  have hab : S.tIn m < S.tB m :=
    (hS.tIn_lt_tA hm).trans ((hS.tA_lt_tOne hm).trans (hS.tOne_lt_tB hm))
  have htI : t ∈ S.Iwin m := transfer_Wwin_subset_Iwin hS hm le_rfl ht
  have hθ := (hS.theta_bound hm htI).2
  have hth0 : 0 ≤ thetaStar P N1 W.CTheta m := (abs_nonneg _).trans hθ
  have hfun : f = fun s ↦ (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) (S.Ytop P N1 m s) := funext hf
  have hderiv : iteratedDerivWithin j f (S.Wwin m) t =
      (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) (Pc t (S.Ytop P N1 m t)) := by
    rw [hfun, show S.Wwin m = Icc (S.tIn m) (S.tB m) from rfl,
      BoussinesqBlowup.Kit.iteratedDerivWithin_comp_left_Icc _ hab hsmY j ht, hPeq]
  have hproj : ∀ v : R2, ‖(EuclideanSpace.proj i : R2 →L[ℝ] ℝ) v‖ ≤ ‖v‖ := fun v ↦
    ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right
        (PiLp.norm_proj_le i : ‖(EuclideanSpace.proj i : R2 →L[ℝ] ℝ)‖ ≤ 1) (norm_nonneg v)).trans
        (by rw [one_mul]))
  have hP : S.Pamp m t ≤ thetaStar P N1 W.CTheta m := by
    unfold SkeletonReadout.Pamp
    rw [abs_of_neg (hS.theta_neg hm htI)] at hθ; exact hθ
  have hXm : rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) m ^ j ≤
      unitTwo A.cUnit A.cQ (gaugePi P N1) m j :=
    (pow_le_pow_left₀ (hX0 m) (hXPi m hm) j).trans (pow_le_unitTwo hcU hcQ (hPi m hm) j)
  have hCj : 0 ≤ C j := zero_le_one.trans (hC.1 j)
  rw [hderiv]
  calc ‖(EuclideanSpace.proj i : R2 →L[ℝ] ℝ) (Pc t (S.Ytop P N1 m t))‖
      ≤ ‖Pc t (S.Ytop P N1 m t)‖ := hproj _
    _ ≤ ‖Pc t‖ * ‖S.Ytop P N1 m t‖ := (Pc t).le_opNorm _
    _ ≤ (C j * rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) m ^ j) *
        ((1 + W.COmHat) * S.Pamp m t) :=
        mul_le_mul hPn (hsizeY t ht) (norm_nonneg _) (mul_nonneg hCj (pow_nonneg (hX0 m) j))
    _ ≤ (C j * unitTwo A.cUnit A.cQ (gaugePi P N1) m j) *
        ((1 + W.COmHat) * thetaStar P N1 W.CTheta m) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hXm hCj)
            (mul_le_mul_of_nonneg_left hP (by linarith)) ?_ ?_
        · exact mul_nonneg (by linarith)
              (by unfold SkeletonReadout.Pamp; linarith [hS.theta_neg hm htI])
        · exact mul_nonneg hCj ((pow_nonneg (hX0 m) j).trans hXm)
    _ = C j * ((1 + W.COmHat) *
        (thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j)) := by ring

/-- The constants `C_j (1 + Ĉ_Ω)` of items 7 and 8. -/
private def topPairItemConst (W : StageWindows) (C : ℕ → ℝ) : ℕ → ℝ :=
  fun j ↦ C j * (1 + W.COmHat)

/-- Item 7: `|Θ_m| ≤ θ*_m` and its derivatives are at most `C'_k θ*_m unitTwo`. -/
private theorem thetaControl_of_ladderBounds (W : StageWindows) (A : Letters) (P : DesignParams)
    (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (C : ℕ → ℝ) (hC : MasterConstFamily C)
    (hI : LadderBounds W P B ε N1 k S C)
    (h18b : ∀ m : ℕ, 1 ≤ m → ClockSums A P N1 k S m)
    (hS : ReadoutFacts W P ε N1 k S) (hOm0 : 0 ≤ W.COmHat) (hcU : 0 ≤ A.cUnit) (hcQ : 1 ≤ A.cQ)
    (hε : 0 < ε ∧ ε ≤ 1 / 4)
    (hPi : ∀ m : ℕ, 1 ≤ m → 0 ≤ gaugePi P N1 m)
    (hXPi : ∀ m : ℕ, 1 ≤ m → rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) m ≤ gaugePi P N1 m)
    (hX0 : ∀ j, 0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j)
    (C' : ℕ → ℝ) (hC' : ∀ j, topPairItemConst W C j ≤ C' j) :
    ∀ m : ℕ, 1 ≤ m → Pi7 A C' (Q P) (gaugePi P N1) S.tIn (thetaStar P N1 W.CTheta) S.Tstar
      S.Theta m := by
  intro m hm
  refine ⟨fun t ht ↦ ?_, fun j hj hjQ t ht ↦ ?_⟩
  · rw [Real.norm_eq_abs]; exact (hS.theta_bound hm ht).2
  · obtain ⟨l, hml, htl⟩ := transfer_locate hS hm ht
    have hbr := transfer_deriv_window hS hm hml (transfer_Theta_smooth hS hm le_rfl) j htl
    rw [show iteratedDerivWithin j (S.Theta m) (Ico (S.tIn m) S.Tstar) t =
      iteratedDerivWithin j (S.Theta m) (S.Wwin l) t from hbr.symm]
    have htI : t ∈ S.Iwin m := ht
    have hth0 : 0 ≤ thetaStar P N1 W.CTheta m := (abs_nonneg _).trans (hS.theta_bound hm htI).2
    have hU0 : 0 ≤ unitTwo A.cUnit A.cQ (gaugePi P N1) m j := by
      unfold unitTwo
      exact mul_nonneg (add_nonneg hcU (pow_nonneg (zero_le_one.trans hcQ) j))
          (pow_nonneg (hPi m hm) j)
    have hTU : 0 ≤ thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j :=
      mul_nonneg hth0 hU0
    have hCj : 0 ≤ C j := zero_le_one.trans (hC.1 j)
    have hfin :
        C j *
        ((1 + W.COmHat) * (thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j)) ≤
        C' j * thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j := by
      have := hC' j
      unfold topPairItemConst at this
      calc C j * ((1 + W.COmHat) *
          (thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j))
          = (C j * (1 + W.COmHat)) *
            (thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j) := by ring
        _ ≤ C' j * (thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j) :=
            mul_le_mul_of_nonneg_right this hTU
        _ = _ := by ring
    rcases Nat.eq_or_lt_of_le hml with heq | hlt
    · subst heq
      exact (norm_iteratedDerivWithin_proj_Ytop_le hS hI hC hOm0 hcU hcQ hPi hXPi hX0
          hm hj hjQ htl 0
        (Theta_eq_proj_Ytop S P N1 m)).trans hfin
    · refine
        (norm_iteratedDerivWithin_Theta_le_after_landing hS hI h18b hC hcU hcQ hε hPi hXPi hX0 hm
          (by omega) hj hjQ htl).trans ?_
      refine le_trans ?_ hfin
      refine mul_le_mul_of_nonneg_left ?_ hCj
      calc thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j
          = 1 * (thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j) :=
            (one_mul _).symm
        _ ≤ (1 + W.COmHat) * (thetaStar P N1 W.CTheta m *
            unitTwo A.cUnit A.cQ (gaugePi P N1) m j) :=
            mul_le_mul_of_nonneg_right (by linarith) hTU

/-- `Ω̂_l` is the second coordinate of the top pair. -/
private theorem OmegaHat_eq_proj_Ytop (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    (l : ℕ) (s : ℝ) :
    S.OmegaHat P N1 l s = (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (S.Ytop P N1 l s) := by
  simp [SkeletonReadout.Ytop, Mat2.e_apply]

/-- After the landing, the derivatives of `Ω̂_m` are bounded through the top pair. -/
private theorem norm_iteratedDerivWithin_OmegaHat_le_after_landing {W : StageWindows} {A : Letters}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ}
    (hS : ReadoutFacts W P ε N1 k S) (hI : LadderBounds W P B ε N1 k S C)
    (h18b : ∀ m : ℕ, 1 ≤ m → ClockSums A P N1 k S m) (hC : MasterConstFamily C)
    (hX0 : ∀ j, 0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j) {m l : ℕ} (hm : 1 ≤ m)
    (hml : m + 1 ≤ l) (hN : 0 < N P N1 m)
    (hκ : S.sigma (m - 1) * S.sigma m / N P N1 m ≤ thetaStar P N1 W.CTheta m) {j : ℕ} (hj : 1 ≤ j)
    (hjQ : j ≤ Q P m) {t : ℝ} (ht : t ∈ S.Wwin l) :
    ‖iteratedDerivWithin j (S.OmegaHat P N1 m) (S.Wwin l) t‖ ≤
      C j * (thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j) := by
  set X : ℕ → ℝ := rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)
  have hrow := transfer_row_E4 hI (Q P m) (l := l) (by omega) m hm hml
  have hder := hrow.2.2 j hj hjQ t ht
  have hσ := hS.sigma_pos
  have hfun : S.OmegaHat P N1 m = fun s ↦ (S.sigma (m - 1) / N P N1 m) * S.Omega m s := by
    funext s; unfold SkeletonReadout.OmegaHat; ring
  have hsmΩ : ContDiffOn ℝ ∞ (S.Omega m) (S.Wwin l) := hrow.1
  have hab : S.tIn l < S.tB l :=
    (hS.tIn_lt_tA (by omega)).trans ((hS.tA_lt_tOne (by omega)).trans (hS.tOne_lt_tB (by omega)))
  have hderiv : iteratedDerivWithin j (S.OmegaHat P N1 m) (S.Wwin l) t =
      (S.sigma (m - 1) / N P N1 m) * iteratedDerivWithin j (S.Omega m) (S.Wwin l) t := by cas
  obtain ⟨hsum, hclock⟩ := (h18b m hm).1 j hjQ m le_rfl
  have hlad : ladderSum X (fun i ↦ if m + 1 ≤ i then S.sigma m * clockQuot S.sigma m i else 0) l j ≤
      S.sigma m * clockSum S.sigma X m j := by
    exact transfer_ladderSum_le_clockSum (hσ m).le hsum (fun i ↦
        transfer_clockTerm_nonneg hσ hX0 m j i)
      (fun i _ ↦ by unfold clockTerm; split_ifs <;> simp [mul_assoc])
  have hc0 : 0 ≤ S.sigma (m - 1) / N P N1 m := div_nonneg (hσ _).le hN.le
  have hCj : 0 ≤ C j := zero_le_one.trans (hC.1 j)
  have hU0 : 0 ≤ unitTwo A.cUnit A.cQ (gaugePi P N1) m j := by
    have := hclock; have h0 : 0 ≤ clockSum S.sigma X m j := tsum_nonneg fun i ↦
        transfer_clockTerm_nonneg hσ hX0 m j i
    linarith
  rw [hderiv, norm_mul, Real.norm_eq_abs, abs_of_nonneg hc0]
  calc S.sigma (m - 1) / N P N1 m * ‖iteratedDerivWithin j (S.Omega m) (S.Wwin l) t‖
      ≤ S.sigma (m - 1) / N P N1 m * (C j * (S.sigma m * clockSum S.sigma X m j)) :=
        mul_le_mul_of_nonneg_left (hder.trans (mul_le_mul_of_nonneg_left hlad hCj)) hc0
    _ ≤ S.sigma (m - 1) / N P N1 m *
        (C j * (S.sigma m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hclock (hσ m).le) hCj) hc0
    _ = C j * ((S.sigma (m - 1) * S.sigma m / N P N1 m) *
        unitTwo A.cUnit A.cQ (gaugePi P N1) m j) := by ring
    _ ≤ C j * (thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ hU0) hCj

/-- Item 8: `|Ω̂_m| ≤ θ*_m` and its derivatives are at most `C'_k θ*_m unitTwo`. -/
private theorem omegaHatControl_of_ladderBounds (W : StageWindows) (A : Letters) (P : DesignParams)
    (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (C : ℕ → ℝ) (hC : MasterConstFamily C)
    (hI : LadderBounds W P B ε N1 k S C)
    (h18b : ∀ m : ℕ, 1 ≤ m → ClockSums A P N1 k S m)
    (hS : ReadoutFacts W P ε N1 k S) (hW : W.Valid) (hP : P.Admissible) (hPW : P.Compatible W)
    (hE : 0 ≤ ε ∧ ε * letterGauge W A P ^ 8 ≤ 1) (hε : 0 < ε ∧ ε ≤ 1 / 4)
    (hcU : 0 ≤ A.cUnit) (hcQ : 1 ≤ A.cQ)
    (hPi : ∀ m : ℕ, 1 ≤ m → 0 ≤ gaugePi P N1 m)
    (hXPi : ∀ m : ℕ, 1 ≤ m → rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) m ≤ gaugePi P N1 m)
    (hX0 : ∀ j, 0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j)
    (hN : ∀ m : ℕ, 1 ≤ m → 0 < N P N1 m)
    (C' : ℕ → ℝ) (hC' : ∀ j, topPairItemConst W C j ≤ C' j) :
    ∀ m : ℕ, 1 ≤ m →
      Pi8 A C' (Q P) (gaugePi P N1) S.tIn (thetaStar P N1 W.CTheta) S.Tstar
        (S.OmegaHat P N1) m := by
  intro m hm
  have hOm0 : 0 ≤ W.COmHat := (COmHat_pos hP hPW).le
  refine ⟨fun t ht ↦ ?_, fun j hj hjQ t ht ↦ ?_⟩
  · rw [Real.norm_eq_abs]
    rcases lt_or_ge t (S.tB m) with hlt | hge
    · exact abs_OmegaHat_le_thetaStar_of_mem_Wwin hW hP hPW hE hS hm (hN m hm) ⟨ht.1, hlt.le⟩
    · exact abs_OmegaHat_le_thetaStar_after_landing hW hP hPW hE hε.1 hS hm (hN m hm) ⟨hge, ht.2⟩
  · obtain ⟨l, hml, htl⟩ := transfer_locate hS hm ht
    have hfun : S.OmegaHat P N1 m = fun s ↦ (S.sigma (m - 1) / N P N1 m) • S.Omega m s := by
      funext s; unfold SkeletonReadout.OmegaHat; rw [smul_eq_mul]; ring
    have hsmH : ContDiffOn ℝ ∞ (S.OmegaHat P N1 m) (S.Iwin m) := by
      rw [hfun]; exact (transfer_Omega_smooth hS hm le_rfl).const_smul _
    have hbr := transfer_deriv_window hS hm hml hsmH j htl
    rw [show iteratedDerivWithin j (S.OmegaHat P N1 m) (Ico (S.tIn m) S.Tstar) t =
      iteratedDerivWithin j (S.OmegaHat P N1 m) (S.Wwin l) t from hbr.symm]
    have hth0 : 0 ≤ thetaStar P N1 W.CTheta m := (abs_nonneg _).trans (hS.theta_bound hm ht).2
    have hU0 : 0 ≤ unitTwo A.cUnit A.cQ (gaugePi P N1) m j := by
      unfold unitTwo
      exact mul_nonneg (add_nonneg hcU (pow_nonneg (zero_le_one.trans hcQ) j))
          (pow_nonneg (hPi m hm) j)
    have hTU : 0 ≤ thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j :=
      mul_nonneg hth0 hU0
    have hCj : 0 ≤ C j := zero_le_one.trans (hC.1 j)
    have hfin :
        C j *
        ((1 + W.COmHat) * (thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j)) ≤
        C' j * thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j := by
      have := hC' j
      unfold topPairItemConst at this
      calc C j * ((1 + W.COmHat) *
          (thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j))
          = (C j * (1 + W.COmHat)) *
            (thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j) := by ring
        _ ≤ C' j * (thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j) :=
            mul_le_mul_of_nonneg_right this hTU
        _ = _ := by ring
    rcases Nat.eq_or_lt_of_le hml with heq | hlt
    · subst heq
      exact (norm_iteratedDerivWithin_proj_Ytop_le hS hI hC hOm0 hcU hcQ hPi hXPi hX0
          hm hj hjQ htl 1
        (OmegaHat_eq_proj_Ytop S P N1 m)).trans hfin
    · have hκ := sigma_mul_sigma_div_le_thetaStar hW hP hPW hE hε.1 hS hm (hN m hm)
      refine (norm_iteratedDerivWithin_OmegaHat_le_after_landing hS hI h18b hC hX0 hm (by omega)
          (hN m hm) hκ hj hjQ htl).trans ?_
      refine le_trans ?_ hfin
      refine mul_le_mul_of_nonneg_left ?_ hCj
      calc thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j
          = 1 * (thetaStar P N1 W.CTheta m * unitTwo A.cUnit A.cQ (gaugePi P N1) m j) :=
            (one_mul _).symm
        _ ≤ (1 + W.COmHat) * (thetaStar P N1 W.CTheta m *
            unitTwo A.cUnit A.cQ (gaugePi P N1) m j) :=
            mul_le_mul_of_nonneg_right (by linarith) hTU

/-- The schedule facts at `ε = 1/2` and the clock law give the schedule bounds the items use. -/
private theorem gaugePi_bounds_of_scheduleFacts {W : StageWindows} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hSF : ScheduleFacts W P (1 / 2) N1 k S.sigma)
    (hCL : ∀ M, SchedClockLaw W P N1 S.sigma M) (hP : P.Admissible) :
    (∀ m : ℕ, 1 ≤ m → 1 ≤ gaugePi P N1 m) ∧
    (∀ m i : ℕ, 1 ≤ i → i ≤ m →
      rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) i ≤ gaugePi P N1 m) ∧
    (∀ m i : ℕ, 1 ≤ i → i ≤ m → S.Gam P N1 k i ≤ gaugePi P N1 m) := by
  have h8 : ∀ M, SchedS8 W P (1 / 2) N1 S.sigma (S.sTilt P N1 k) (S.Gam P N1 k)
      (SkeletonReadout.Lam P N1 k) M := fun M ↦ (hSF M (hCL _)).2.2.2.2.2.2.2.1
  have hPi0 : ∀ m, 0 ≤ gaugePi P N1 m := TimeRegularity.SteeringSumsStatement.gaugePi_nonneg P N1
  have hPi1 : ∀ m : ℕ, 1 ≤ m → 1 ≤ gaugePi P N1 m := fun m hm ↦
    (((h8 m).2.2.1 hm).2.2.1).trans ((h8 m).2.2.2.1 m hm le_rfl)
  have hX : ∀ m i : ℕ, 1 ≤ i → i ≤ m → rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) i ≤
      gaugePi P N1 m := by
    intro m i hi him
    have hm : 1 ≤ m := hi.trans him
    have h := ((h8 (m + 1)).2.2.2.2.2.2.1 m hm le_rfl).2.2.1 i hi (by omega)
    refine h.trans ?_
    calc (1 / 2 : ℝ) ^ (m + 1 - i) * gaugePi P N1 m ≤ 1 * gaugePi P N1 m :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (hPi0 m)
      _ = gaugePi P N1 m := one_mul _
  refine ⟨hPi1, hX, fun m i hi him ↦ ?_⟩
  have hm : 1 ≤ m := hi.trans him
  rcases Nat.lt_or_ge i 2 with h1 | h2
  · obtain rfl : i = 1 := by omega
    have h9 := ((hSF 1 (hCL _)).2.2.2.2.2.2.2.2.1).2 le_rfl
    have hG1 : S.Gam P N1 k 1 ≤ P.sStar * P.sigma0 := h9.2.2.1
    have hσ0 : 0 ≤ P.sigma0 := Real.sqrt_nonneg _
    have hsq : P.sigma0 ≤ P.A0 := by
      unfold DesignParams.sigma0
      exact (Real.sqrt_le_left (zero_le_one.trans hP.one_le_A0)).2 (by nlinarith [hP.one_le_A0])
    have hA0 : P.A0 ≤ 1 / 2 * gaugePi P N1 1 := ((h8 1).2.2.1 le_rfl).1
    have hP1m : gaugePi P N1 1 ≤ gaugePi P N1 m := (h8 m).2.2.2.1 m hm le_rfl
    have hs1 : P.sStar ≤ 1 := hP.sStar_lt_one.le
    nlinarith [hPi0 1, hPi0 m, hP.sStar_pos]
  · exact (((h8 m).2.2.2.2.1) i h2 him).trans (hX m i hi him)

/-- The clock rates are nonnegative at every stage. -/
private theorem rateX_nonneg {W : StageWindows} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hP : P.Admissible)
    (hPW : P.Compatible W) (j : ℕ) :
    0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · unfold rateX SkeletonReadout.Lam SkeletonReadout.Gam steerRate stageRate stageTilt
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    have hL : 0 ≤ P.Lambda1 := by
      have := hPW.Lambda1_ge
      nlinarith [hP.cLam_pos, hP.one_le_H2]
    have hsin : 0 ≤ Real.sin P.sStar :=
      Real.sin_nonneg_of_nonneg_of_le_pi hP.sStar_pos.le
        (by linarith [hP.sStar_lt_one, Real.pi_gt_three])
    exact mul_nonneg hL (mul_nonneg (hS.sigma_pos _).le hsin)
  · unfold rateX; exact (mul_pos (hS.Lam_pos hj) (hS.Gam_pos hj)).le

/-- The final constants of Proposition 4.20, the maximum of the constants of the items: `C` for
items 1 and 4, `F2`, `F3`, `F5`, `covectorItemConst` for item 6, and `F78` for items 7 and 8. -/
private def maxItemConst (W : StageWindows) (A : Letters) (C : ℕ → ℝ) : ℕ → ℝ :=
  fun j ↦
    max (max (max (C j) (tiltItemConst W C C j)) (directionItemConst A (tiltItemConst W C C) j))
      (max (max (gradientAmplitudeItemConst W C j)
            (covectorItemConst W A C (directionItemConst A (tiltItemConst W C C)) j))
          (topPairItemConst W C j))

/-- `C ≤ Cfin`. -/
private theorem le_maxItemConst (W : StageWindows) (A : Letters) (C : ℕ → ℝ) (j : ℕ) :
    C j ≤ maxItemConst W A C j :=
  le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
/-- `F2 ≤ Cfin`. -/
private theorem tiltItemConst_le_maxItemConst (W : StageWindows) (A : Letters) (C : ℕ → ℝ) (j : ℕ) :
    tiltItemConst W C C j ≤ maxItemConst W A C j :=
  le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
/-- `F3 ≤ Cfin`. -/
private theorem directionItemConst_le_maxItemConst (W : StageWindows) (A : Letters) (C : ℕ → ℝ)
    (j : ℕ) :
    directionItemConst A (tiltItemConst W C C) j ≤ maxItemConst W A C j :=
  le_trans (le_max_right _ _) (le_max_left _ _)
/-- `F5 ≤ Cfin`. -/
private theorem gradientAmplitudeItemConst_le_maxItemConst (W : StageWindows) (A : Letters)
    (C : ℕ → ℝ) (j : ℕ) :
    gradientAmplitudeItemConst W C j ≤ maxItemConst W A C j :=
  le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
/-- `F6 ≤ Cfin`. -/
private theorem covectorItemConst_le_maxItemConst (W : StageWindows) (A : Letters) (C : ℕ → ℝ)
    (j : ℕ) :
    covectorItemConst W A C (directionItemConst A (tiltItemConst W C C)) j ≤
      maxItemConst W A C j :=
  le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
/-- `F78 ≤ Cfin`. -/
private theorem topPairItemConst_le_maxItemConst (W : StageWindows) (A : Letters) (C : ℕ → ℝ)
    (j : ℕ) :
    topPairItemConst W C j ≤ maxItemConst W A C j :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- `Cfin` is a constant sequence. -/
private theorem isConstSeq_maxItemConst (W : StageWindows) (A : Letters) {C : ℕ → ℝ}
    (hC : MasterConstFamily C) : IsConstSeq (maxItemConst W A C) :=
  fun j ↦ le_trans (hC.1 j) (le_maxItemConst W A C j)

/-- Proposition 4.20: under the hypotheses of Theorem A, every readout in standing satisfies the
items `Pi1` to `Pi8` at every stage, with one constant sequence. It combines Proposition 4.11,
Lemma 4.18 (a) and (b) and the schedule facts; item 3 uses Lemma 4.19 (ii)
(`SinCosControlStatement.proof`). -/
theorem proof : GaugeBoundsStatement := by
  intro W A P B hW hA hP hPW hB
  obtain ⟨C, hC, h411'⟩ := LadderBoundsStatement.proof W A P B hW hA hP hPW hB
  refine ⟨maxItemConst W A C, isConstSeq_maxItemConst W A hC, fun ε hOrd hEps ↦ ?_⟩
  obtain ⟨N411, h411''⟩ := h411' ε hOrd hEps
  obtain ⟨Na, h18a'⟩ := SteeringSumBoundStatement.proof W A P B ε hW hA hOrd hEps hP hPW hB
  obtain ⟨Nb, h18b'⟩ :=
    ClockSumsStatement.proof SteeringSumBoundStatement.proof W A P B ε hW hA hOrd hEps hP hPW hB
  obtain ⟨Ns, hNs⟩ := ScheduleFactsClosed.proof W hW P hP (1 / 2) (by norm_num) (by norm_num)
  refine ⟨max (max N411 Na) (max Nb (max Ns 1)), fun N1 hN1 k S hStd ↦ ?_⟩
  have hN411 : N411 ≤ N1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN1
  have hNa : Na ≤ N1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN1
  have hNb : Nb ≤ N1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN1
  have hNs1 : Ns ≤ N1 :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hN1
  have hN1one : 1 ≤ N1 :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hN1
  have hS : ReadoutFacts W P ε N1 k S := hStd.facts
  have hε : 0 < ε ∧ ε ≤ 1 / 4 :=
    ⟨hStd.eps_pos, le_trans hStd.eps_le (le_trans (min_le_left _ _) (min_le_left _ _))⟩
  have hk : KAdmissible P k := hStd.kAdmissible
  have hI : LadderBounds W P B ε N1 k S C := h411'' N1 hN411 k S hStd
  have h18aS : ∀ m, 1 ≤ m → SteeringSumBound A P N1 k S m := h18a' N1 hNa k S hStd
  have h18bS : ∀ m, 1 ≤ m → ClockSums A P N1 k S m := h18b' N1 hNb k S hStd
  have hSF : ScheduleFacts W P (1 / 2) N1 k S.sigma := hNs N1 hNs1 k hk S.sigma
  have hCL : ∀ M, SchedClockLaw W P N1 S.sigma M :=
    TimeRegularity.ClockSumsStatement.clockLaw_of_lemmaSFacts hS
  obtain ⟨hPi1, hXle, hGamle⟩ := gaugePi_bounds_of_scheduleFacts hSF hCL hP
  have hXPi : ∀ m : ℕ, 1 ≤ m → rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) m ≤
      gaugePi P N1 m :=
    fun m hm ↦ hXle m m hm le_rfl
  have hXPi_lt : ∀ m i : ℕ, 1 ≤ i → i + 1 ≤ m →
      rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) i ≤ gaugePi P N1 m :=
    fun m i hi him ↦ hXle m i hi (by omega)
  have hGamPi : ∀ m : ℕ, 1 ≤ m → S.Gam P N1 k m ≤ gaugePi P N1 m := fun m hm ↦ hGamle m m hm le_rfl
  have hGamPi_lt : ∀ m i : ℕ, 1 ≤ i → i + 1 ≤ m → S.Gam P N1 k i ≤ gaugePi P N1 m :=
    fun m i hi him ↦ hGamle m i hi (by omega)
  have hPi0 : ∀ m : ℕ, 1 ≤ m → 0 ≤ gaugePi P N1 m :=
    fun m _ ↦ TimeRegularity.SteeringSumsStatement.gaugePi_nonneg P N1 m
  have hX0 := rateX_nonneg hS hP hPW
  have hN := AffineCore.Construction.Cascade.OrderChoice.N_pos P
      (zero_lt_one.trans_le hN1one)
  have hOm0 : 0 ≤ W.COmHat := (COmHat_pos hP hPW).le
  have hcU1 : 1 ≤ A.cUnit :=
    le_trans (le_add_of_nonneg_right (mul_nonneg zero_le_two hε.1.le)) hOrd.cUnit_lower
  have hcQ1 : 1 ≤ A.cQ := le_trans (by norm_num) hOrd.cQ_ge_two
  set CPi2 := tiltItemConst W C C
  set CPi3 := directionItemConst A CPi2
  have hCPi3c : IsConstSeq CPi3 := fun j ↦ one_le_directionItemConst A CPi2 j
  have hP1 := stirringAngleControl_of_ladderBounds W A P B ε N1 k S C hI h18aS hS hP hC C
      (fun j ↦ le_rfl)
  have hP2 := tiltControl_of_ladderBounds hC hI hS hε hP hW hA h18aS hSF hCL hcU1 hcQ1
      C hC.1 hP1 CPi2
      (fun j ↦ le_rfl)
  have hP3 := directionControl_of_tiltControl hS CPi2 hPi1 hP2 CPi3 (fun j ↦ le_rfl)
  have hE3 : ∀ m : ℕ, 1 ≤ m →
      IsPiControlled CPi3 (Q P m) (S.tIn m) S.Tstar (S.ehat m) 1 (gaugePi P N1 m) ∧
      IsPiControlled CPi3 (Q P m) (S.tIn m) S.Tstar (fun t ↦ Mat2.perp (S.ehat m t)) 1
        (gaugePi P N1 m) :=
    fun m hm ↦ ⟨(hP3 m hm m le_rfl).1, (hP3 m hm m le_rfl).2.1⟩
  intro m hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stirringAngleControl_of_ladderBounds W A P B ε N1 k S C hI h18aS hS hP hC _
      (le_maxItemConst W A C) m hm
  · exact tiltControl_of_ladderBounds hC hI hS hε hP hW hA h18aS hSF hCL hcU1 hcQ1 C hC.1 hP1 _
      (tiltItemConst_le_maxItemConst W A C) m hm
  · exact directionControl_of_tiltControl hS CPi2 hPi1 hP2 _
      (directionItemConst_le_maxItemConst W A C) m hm
  · exact vorticityControl_of_ladderBounds W A P B ε N1 k S C hI h18bS hS hC _
      (le_maxItemConst W A C) m hm
  · exact gradientAmplitudeControl_of_ladderBounds W A P B ε N1 k S C hI h18bS hS hW hA hOrd hε hC
      hGamPi_lt hXPi_lt _
      (gradientAmplitudeItemConst_le_maxItemConst W A C) m hm
  · exact covectorControl_of_ladderBounds W A P B ε N1 k S C hC hI h18bS hS hW hA hcQ1 hGamPi
        CPi3 hCPi3c hE3 _
      (covectorItemConst_le_maxItemConst W A C) m hm
  · exact thetaControl_of_ladderBounds W A P B ε N1 k S C hC hI h18bS hS hOm0
      (zero_le_one.trans hcU1) hcQ1 hε
        hPi0 hXPi hX0 _
      (topPairItemConst_le_maxItemConst W A C) m hm
  · exact omegaHatControl_of_ladderBounds W A P B ε N1 k S C hC hI h18bS hS hW hP hPW hEps hε
        (zero_le_one.trans hcU1) hcQ1
      hPi0 hXPi hX0 hN _ (topPairItemConst_le_maxItemConst W A C) m hm

end GaugeBoundsStatement

end AffineCore.TimeRegularity

end
