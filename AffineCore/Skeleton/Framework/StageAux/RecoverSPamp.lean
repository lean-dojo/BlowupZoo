/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Solution
import AffineCore.Skeleton.Framework.StageAux.TopPairSign
import AffineCore.Skeleton.Framework.StageAux.TopPairDip
public import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
public import AffineCore.Skeleton.Framework.StageAux.SteerAlong
import AffineCore.Skeleton.Framework.ReadoutDict
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Recovering the amplitude box of the newest layer during the steer

During the steer of a later stage the coefficient `bcoef` of the newest layer is `N · Zsteer`
(`bcoef_top_eq`): nonnegative during the first clock unit, while the horizontal covector is turned
down, and at most `N |l| chi1 H2` during the kick. With `acoef` and `bcoef` bounded this way,
`Theta_neg_and_Pamp_floor` keeps `Theta` negative and `Pamp` above its value at `t1` times
`e^{-k tan (k ℓ) ℓ}`, which gives the lower recovery of the amplitude box (`PampTop_lower`,
`PampTop_lower_of_runs`). The upper recovery comes from a log rate bound over the steer length
(`PampTop_upper`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverSPamp

open Protocol Protocol.StageSetup TopPairSign TopPairDip

/-- Along a solution where `Theta` and `Omega` start negative, `bcoef` is nonnegative up to `td` and
afterwards at most `c₀ k` in absolute value, `Theta` stays negative and `Pamp` stays above its
initial value times `e^{-k tan (k ℓ) ℓ}`. -/
private theorem Theta_neg_and_Pamp_floor {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a c td ℓ : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x) (i : Fin m) (htd : a ≤ td)
    (hℓ0 : 0 ≤ ℓ) (hℓ : c - td ≤ ℓ)
    (hac : ∀ t ∈ Ioo a c, 0 < Readings.acoef eta P t (x t) i)
    (hbc : ∀ t ∈ Ioo a c, t < td → 0 ≤ Readings.bcoef P (x t) i)
    {k c₀ : ℝ} (hk : 0 < k) (hc₀ : 0 < c₀) (hlen : k * ℓ < Real.pi / 2)
    (hak : ∀ t ∈ Ioo a c, td < t → c₀ * Readings.acoef eta P t (x t) i ≤ k)
    (hbk : ∀ t ∈ Ioo a c, td < t → |Readings.bcoef P (x t) i| ≤ c₀ * k)
    (hΘ0 : (x a).Theta i < 0) (hΩ0 : (x a).Omega i < 0) :
    ∀ t ∈ Icc a c, (x t).Theta i < 0 ∧
      Readings.Pamp (x a) i * Real.exp (-(k * Real.tan (k * ℓ)) * ℓ) ≤ Readings.Pamp (x t) i := by
  have hx1 : ODE.SolvesOn (StageField.fieldWith eta P u) U a (min c td) x :=
    hx.mono le_rfl (min_le_left c td)
  have h1 := pair_neg_of_solvesOn hx1 i
    (fun t ht ↦ hac t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left c td)⟩)
    (fun t ht ↦ hbc t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left c td)⟩
      (lt_of_lt_of_le ht.2 (min_le_right c td))) hΘ0 hΩ0
  have hmono := Pamp_monotoneOn hx1 i
    (fun t ht ↦ hac t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left c td)⟩)
    (fun t ht ↦ hbc t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left c td)⟩
      (lt_of_lt_of_le ht.2 (min_le_right c td))) hΘ0 hΩ0
  have hkℓ : 0 ≤ k * ℓ := mul_nonneg hk.le hℓ0
  have htanℓ : 0 ≤ Real.tan (k * ℓ) := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hkℓ hlen.le
  have hE : -(k * Real.tan (k * ℓ)) ≤ 0 := neg_nonpos.2 (mul_nonneg hk.le htanℓ)
  have hfac : Real.exp (-(k * Real.tan (k * ℓ)) * ℓ) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hE hℓ0)
  have hPa : 0 ≤ Readings.Pamp (x a) i := ((Pamp_pos_iff (x a) i).2 hΘ0).le
  intro t ht
  rcases le_or_gt t td with hle | hlt
  · have htI : t ∈ Icc a (min c td) := ⟨ht.1, le_min ht.2 hle⟩
    refine ⟨(h1 t htI).1, ?_⟩
    have hPt : Readings.Pamp (x a) i ≤ Readings.Pamp (x t) i :=
      hmono ⟨le_rfl, le_trans ht.1 (le_min ht.2 hle)⟩ htI ht.1
    calc Readings.Pamp (x a) i * Real.exp (-(k * Real.tan (k * ℓ)) * ℓ)
        ≤ Readings.Pamp (x a) i * 1 := mul_le_mul_of_nonneg_left hfac hPa
      _ ≤ Readings.Pamp (x t) i := by rw [mul_one]; exact hPt
  · have htdc : td ≤ c := hlt.le.trans ht.2
    have htdI : td ∈ Icc a (min c td) := ⟨htd, le_min htdc le_rfl⟩
    have hlen' : k * (c - td) < Real.pi / 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hℓ hk.le) hlen
    have hx2 : ODE.SolvesOn (StageField.fieldWith eta P u) U td c x := hx.mono htd le_rfl
    have h2 := Pamp_ge_mul_exp_dip hx2 i hk hc₀ hlen'
      (fun s hs ↦ hac s ⟨lt_of_le_of_lt htd hs.1, hs.2⟩)
      (fun s hs ↦ hak s ⟨lt_of_le_of_lt htd hs.1, hs.2⟩ hs.1)
      (fun s hs ↦ hbk s ⟨lt_of_le_of_lt htd hs.1, hs.2⟩ hs.1)
      (h1 td htdI).1 (h1 td htdI).2.1.le t ⟨hlt.le, ht.2⟩
    have hΘ2 := (pair_dip_of_solvesOn hx2 i hk hc₀ hlen'
      (fun s hs ↦ hac s ⟨lt_of_le_of_lt htd hs.1, hs.2⟩)
      (fun s hs ↦ hak s ⟨lt_of_le_of_lt htd hs.1, hs.2⟩ hs.1)
      (fun s hs ↦ hbk s ⟨lt_of_le_of_lt htd hs.1, hs.2⟩ hs.1)
      (h1 td htdI).1 (h1 td htdI).2.1.le t ⟨hlt.le, ht.2⟩).1
    refine ⟨hΘ2, ?_⟩
    have hPtd : Readings.Pamp (x a) i ≤ Readings.Pamp (x td) i :=
      hmono ⟨le_rfl, htd.trans (le_min htdc le_rfl)⟩ htdI htd
    have hθ0 : 0 ≤ k * (c - td) := mul_nonneg hk.le (sub_nonneg.2 htdc)
    have hθ1 : k * (c - td) ≤ k * ℓ := mul_le_mul_of_nonneg_left hℓ hk.le
    have htan : Real.tan (k * (c - td)) ≤ Real.tan (k * ℓ) := by
      apply Real.strictMonoOn_tan.monotoneOn
      · exact ⟨by linarith [hθ0, Real.pi_pos], by linarith [hθ1, hlen]⟩
      · exact ⟨by linarith [hkℓ, Real.pi_pos], hlen⟩
      · exact hθ1
    have hexp : Real.exp (-(k * Real.tan (k * ℓ)) * ℓ) ≤
        Real.exp (-(k * Real.tan (k * (c - td))) * (t - td)) := by
      rw [Real.exp_le_exp]
      have h3 : k * Real.tan (k * (c - td)) * (t - td) ≤ k * Real.tan (k * ℓ) * ℓ :=
        mul_le_mul (mul_le_mul_of_nonneg_left htan hk.le) (by linarith [ht.2])
          (by linarith [hlt.le]) (mul_nonneg hk.le htanℓ)
      linarith [h3]
    calc Readings.Pamp (x a) i * Real.exp (-(k * Real.tan (k * ℓ)) * ℓ)
        ≤ Readings.Pamp (x td) i * Real.exp (-(k * Real.tan (k * (c - td))) * (t - td)) :=
          mul_le_mul hPtd hexp (Real.exp_pos _).le (hPa.trans hPtd)
      _ ≤ Readings.Pamp (x t) i := h2

/-- Lower recovery of the amplitude box of the newest layer during the steer, when
`pTopLoR ≤ p₁ e^{-k tan (k ℓ) ℓ}`. -/
private theorem PampTop_lower (cS : BoxesGeneric.SteerBoxConsts) (pd : ProtocolData) (j : ℕ)
    {l c td ℓ : ℝ} {x : ℝ → StageState (j + 1)}
    (hc : c ∈ Icc ((Readout.stageSetup pd j).t1 pd.pr pd.th)
      ((Readout.stageSetup pd j).tb pd.pr pd.th))
    (hx : ODE.SolvesOn ((Readout.stageSetup pd j).fieldAt pd.pr pd.th l)
      ((Readout.stageSetup pd j).U pd.th) ((Readout.stageSetup pd j).t1 pd.pr pd.th) c x)
    (htd : (Readout.stageSetup pd j).t1 pd.pr pd.th ≤ td) (hℓ0 : 0 ≤ ℓ)
    (hℓ : (Readout.stageSetup pd j).tb pd.pr pd.th - td ≤ ℓ)
    (hΘ1 : (x ((Readout.stageSetup pd j).t1 pd.pr pd.th)).Theta (Fin.last j) < 0)
    (hΩ1 : (x ((Readout.stageSetup pd j).t1 pd.pr pd.th)).Omega (Fin.last j) < 0)
    {p₁ : ℝ} (htarget : 0 < (Readout.stageSetup pd j).inp.target)
    (hP1 : p₁ * (Readout.stageSetup pd j).inp.target ≤
      Readings.Pamp (x ((Readout.stageSetup pd j).t1 pd.pr pd.th)) (Fin.last j))
    (hac : ∀ t ∈ Ioo ((Readout.stageSetup pd j).t1 pd.pr pd.th) c,
      0 < Readings.acoef pd.pr.eta (Readout.stageSetup pd j).P t (x t) (Fin.last j))
    (hbc : ∀ t ∈ Ioo ((Readout.stageSetup pd j).t1 pd.pr pd.th) c, t < td →
      0 ≤ Readings.bcoef (Readout.stageSetup pd j).P (x t) (Fin.last j))
    {k c₀ : ℝ} (hk : 0 < k) (hc₀ : 0 < c₀) (hlen : k * ℓ < Real.pi / 2)
    (hak : ∀ t ∈ Ioo ((Readout.stageSetup pd j).t1 pd.pr pd.th) c, td < t →
      c₀ * Readings.acoef pd.pr.eta (Readout.stageSetup pd j).P t (x t) (Fin.last j) ≤ k)
    (hbk : ∀ t ∈ Ioo ((Readout.stageSetup pd j).t1 pd.pr pd.th) c, td < t →
      |Readings.bcoef (Readout.stageSetup pd j).P (x t) (Fin.last j)| ≤ c₀ * k)
    (hlo : cS.pTopLoR ≤ p₁ * Real.exp (-(k * Real.tan (k * ℓ)) * ℓ)) :
    ∀ t ∈ Icc ((Readout.stageSetup pd j).t1 pd.pr pd.th) c,
      (BoxesGeneric.specPampTop cS pd j).lo' ≤ (BoxesGeneric.specPampTop cS pd j).f (x t) := by
  have hℓ' : c - td ≤ ℓ := by linarith [hc.2]
  have h := Theta_neg_and_Pamp_floor hx (Fin.last j) htd hℓ0 hℓ' hac hbc hk hc₀ hlen hak hbk
    hΘ1 hΩ1
  have hE := Real.exp_pos (-(k * Real.tan (k * ℓ)) * ℓ)
  intro t ht
  change cS.pTopLoR ≤ Readings.Pamp (x t) (Fin.last j) / (Readout.stageSetup pd j).inp.target
  rw [le_div_iff₀ htarget]
  calc cS.pTopLoR * (Readout.stageSetup pd j).inp.target
      ≤ p₁ * Real.exp (-(k * Real.tan (k * ℓ)) * ℓ) * (Readout.stageSetup pd j).inp.target :=
        mul_le_mul_of_nonneg_right hlo htarget.le
    _ = p₁ * (Readout.stageSetup pd j).inp.target * Real.exp (-(k * Real.tan (k * ℓ)) * ℓ) := by
        linarith
    _ ≤ Readings.Pamp (x ((Readout.stageSetup pd j).t1 pd.pr pd.th)) (Fin.last j) *
          Real.exp (-(k * Real.tan (k * ℓ)) * ℓ) :=
        mul_le_mul_of_nonneg_right hP1 hE.le
    _ ≤ Readings.Pamp (x t) (Fin.last j) := (h t ht).2

/-- Upper recovery of the amplitude box of the newest layer during the steer, when
`p₁' e^{hi steerLen / Gam} ≤ pTopHiR`. -/
theorem PampTop_upper (cS : BoxesGeneric.SteerBoxConsts) (pd : ProtocolData) (j : ℕ) {l c hi : ℝ}
    {x : ℝ → StageState (j + 1)}
    (hc : c ∈ Icc ((Readout.stageSetup pd j).t1 pd.pr pd.th)
      ((Readout.stageSetup pd j).tb pd.pr pd.th))
    (hx : ODE.SolvesOn ((Readout.stageSetup pd j).fieldAt pd.pr pd.th l)
      ((Readout.stageSetup pd j).U pd.th) ((Readout.stageSetup pd j).t1 pd.pr pd.th) c x)
    (hΘ : ∀ t ∈ Icc ((Readout.stageSetup pd j).t1 pd.pr pd.th) c, (x t).Theta (Fin.last j) < 0)
    {p₁' : ℝ} (htarget : 0 < (Readout.stageSetup pd j).inp.target)
    (hP1 : Readings.Pamp (x ((Readout.stageSetup pd j).t1 pd.pr pd.th)) (Fin.last j) ≤
      p₁' * (Readout.stageSetup pd j).inp.target)
    (hhi : 0 ≤ hi)
    (hrate : ∀ t ∈ Ioo ((Readout.stageSetup pd j).t1 pd.pr pd.th) c,
      Readings.acoef pd.pr.eta (Readout.stageSetup pd j).P t (x t) (Fin.last j) *
        Readings.slope (x t) (Fin.last j) ≤ hi)
    (hcap : p₁' * Real.exp (hi * ((Readout.stageSetup pd j).inp.steerLen /
      (Readout.stageSetup pd j).inp.Gam)) ≤ cS.pTopHiR) :
    ∀ t ∈ Icc ((Readout.stageSetup pd j).t1 pd.pr pd.th) c,
      (BoxesGeneric.specPampTop cS pd j).f (x t) ≤ (BoxesGeneric.specPampTop cS pd j).hi' := by
  have hP : ∀ t ∈ Icc ((Readout.stageSetup pd j).t1 pd.pr pd.th) c,
      0 < Readings.Pamp (x t) (Fin.last j) := fun t ht ↦ (Pamp_pos_iff (x t) _).2 (hΘ t ht)
  have hlen : c - (Readout.stageSetup pd j).t1 pd.pr pd.th ≤
      (Readout.stageSetup pd j).inp.steerLen / (Readout.stageSetup pd j).inp.Gam := by
    have : (Readout.stageSetup pd j).tb pd.pr pd.th =
        (Readout.stageSetup pd j).t1 pd.pr pd.th +
          (Readout.stageSetup pd j).inp.steerLen / (Readout.stageSetup pd j).inp.Gam := rfl
    linarith [hc.2]
  have hcap' : Readings.Pamp (x ((Readout.stageSetup pd j).t1 pd.pr pd.th)) (Fin.last j) /
      (Readout.stageSetup pd j).inp.target *
        Real.exp (hi * (c - (Readout.stageSetup pd j).t1 pd.pr pd.th)) ≤ cS.pTopHiR := by
    have h1 : Readings.Pamp (x ((Readout.stageSetup pd j).t1 pd.pr pd.th)) (Fin.last j) /
        (Readout.stageSetup pd j).inp.target ≤ p₁' := by
      rw [div_le_iff₀ htarget]; exact hP1
    have h2 : Real.exp (hi * (c - (Readout.stageSetup pd j).t1 pd.pr pd.th)) ≤
        Real.exp (hi * ((Readout.stageSetup pd j).inp.steerLen /
          (Readout.stageSetup pd j).inp.Gam)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlen hhi)
    have h0 : 0 ≤ Readings.Pamp (x ((Readout.stageSetup pd j).t1 pd.pr pd.th)) (Fin.last j) /
        (Readout.stageSetup pd j).inp.target :=
      div_nonneg (hP _ ⟨le_rfl, hc.1⟩).le htarget.le
    exact (mul_le_mul h1 h2 (Real.exp_pos _).le (h0.trans h1)).trans hcap
  intro t ht
  change Readings.Pamp (x t) (Fin.last j) / (Readout.stageSetup pd j).inp.target ≤ cS.pTopHiR
  exact Pamp_div_le_of_rate hx (Fin.last j) hP hhi htarget hrate hcap' t ht

/-- One clock unit after the hit the blend weight `omega1` is zero. -/
private theorem omega1_eq_zero_of_le {pr : SteerProfiles} (h : Stage1SteerMass.ProfileFacts pr)
    {c : StageClock} (hΓ : 0 < c.Gam) (F : StageFrozen) {t : ℝ} (ht : F.ta + 1 / c.Gam ≤ t) :
    StageField.omega1 pr c F t = 0 := by
  have h1 : 1 ≤ c.Gam * (t - F.ta) := by
    have := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.2 ht) hΓ.le
    rwa [mul_one_div, div_self hΓ.ne'] at this
  unfold StageField.omega1
  rw [h.eta_one _ h1, sub_self]

/-- With `z1 ≥ 0`, the prescribed horizontal covector is nonnegative during the first clock unit of
the steer. -/
private theorem Zsteer_nonneg_first {pr : SteerProfiles} (h : Stage1SteerMass.ProfileFacts pr)
    {c : StageClock} (hΓ : 0 < c.Gam) (hΛ : 0 < c.Lam) (F : StageFrozen) (hz1 : 0 ≤ F.z1) {t : ℝ}
    (ht : t ≤ F.t1 + 1 / c.Gam) : 0 ≤ StageField.Zsteer pr c F t := by
  rw [Stage1SteerMass.Zsteer_eq_first h hΓ hΛ F ht]
  exact mul_nonneg hz1 (by linarith [(h.eta_range (c.Gam * (t - F.t1))).2])

/-- After the first clock unit of the steer, `|Zsteer| ≤ |lam| |chi1| H2`. -/
private theorem Zsteer_abs_le_dip {pr : SteerProfiles} (h : Stage1SteerMass.ProfileFacts pr)
    {H2 : ℝ}
    (hH2 : ∀ y : ℝ, |pr.eta2 y| ≤ H2) {c : StageClock} (hΓ : 0 < c.Gam) (F : StageFrozen) {t : ℝ}
    (ht : F.t1 + 1 / c.Gam ≤ t) : |StageField.Zsteer pr c F t| ≤ |F.lam| * |F.chi1| * H2 := by
  rw [Stage1SteerMass.Zsteer_eq_dip h hΓ F ht, abs_neg, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hH2 _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Along a steer run from the state at `t1`, `bcoef` of the newest layer is `N · Zsteer`. -/
theorem bcoef_top_eq {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : Protocol.StageSetup m} (hpr : Regularity.ProfileFacts pr)
    (hpf : Stage1SteerMass.ProfileFacts pr) (hΓ : 0 < S.inp.Gam) (hΛ : 0 ≤ S.inp.Lam)
    (hbl : 1 ≤ S.inp.blendLen) (hz2 : 0 ≤ th.z2Lo) {l c : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) (S.t1 pr th) c x)
    (h0 : x (S.t1 pr th) = S.preSteer pr th (S.t1 pr th)) :
    ∀ t ∈ Icc (S.t1 pr th) c,
      Readings.bcoef S.P (x t) (Fin.last m) =
        S.P.Nlay (Fin.last m) * StageField.Zsteer pr S.clock (S.frozenAt pr th l) t := by
  have hω : ∀ t ∈ Ioo (S.t1 pr th) c, StageField.omega1 pr S.clock (S.frozenAt pr th l) t = 0 := by
    intro t ht
    apply omega1_eq_zero_of_le hpf (c := S.clock) hΓ
    change S.ta pr th + 1 / S.inp.Gam ≤ t
    have h1 : S.t1 pr th = S.ta pr th + S.inp.blendLen / S.inp.Gam := rfl
    have h2 : 1 / S.inp.Gam ≤ S.inp.blendLen / S.inp.Gam :=
      div_le_div_of_nonneg_right hbl hΓ.le
    linarith [ht.1]
  have hZ := SteerAlong.zeta1_eq_Zsteer hpr hΓ.le hΛ hz2 hx h0 hω
  intro t ht
  unfold Readings.bcoef
  rw [hZ t ht]

/-- Along a steer run, `bcoef` of the newest layer is nonnegative during the first clock unit and at
most `N |l| |chi1| H2` afterwards. -/
theorem bcoef_top_signs {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : Protocol.StageSetup m} (hpr : Regularity.ProfileFacts pr)
    (hpf : Stage1SteerMass.ProfileFacts pr) {H2 : ℝ} (hH2 : ∀ y : ℝ, |pr.eta2 y| ≤ H2)
    (hΓ : 0 < S.inp.Gam) (hΛ : 0 < S.inp.Lam) (hbl : 1 ≤ S.inp.blendLen) (hz2 : 0 ≤ th.z2Lo)
    (hN : 0 ≤ S.P.Nlay (Fin.last m)) (hz1 : 0 ≤ S.z1 pr th) {l c : ℝ}
    {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) (S.t1 pr th) c x)
    (h0 : x (S.t1 pr th) = S.preSteer pr th (S.t1 pr th)) :
    (∀ t ∈ Icc (S.t1 pr th) c, t ≤ S.t1 pr th + 1 / S.inp.Gam →
        0 ≤ Readings.bcoef S.P (x t) (Fin.last m)) ∧
      ∀ t ∈ Icc (S.t1 pr th) c, S.t1 pr th + 1 / S.inp.Gam ≤ t →
        |Readings.bcoef S.P (x t) (Fin.last m)| ≤
          S.P.Nlay (Fin.last m) * (|l| * |S.chi1 pr th| * H2) := by
  have hb := bcoef_top_eq hpr hpf hΓ hΛ.le hbl hz2 hx h0
  constructor
  · intro t ht htd
    rw [hb t ht]
    exact mul_nonneg hN (Zsteer_nonneg_first hpf (c := S.clock) hΓ hΛ (S.frozenAt pr th l) hz1 htd)
  · intro t ht htd
    rw [hb t ht, abs_mul, abs_of_nonneg hN]
    exact mul_le_mul_of_nonneg_left
      (Zsteer_abs_le_dip hpf hH2 (c := S.clock) hΓ (S.frozenAt pr th l) htd) hN

/-- At the end of a recovered blend, `Theta` and `Omega` of the newest layer are negative and `Pamp`
is at least `pTopLoR` times the target. -/
theorem blendEnd_signs (cB : BoxesGeneric.BlendBoxConsts) (pd : ProtocolData) (j : ℕ)
    {y : StageState (j + 1)}
    (hB : (Boxes.ofList (BoxesGeneric.blendList cB pd j)
      (BoxesGeneric.blendC cB pd j)).InRecovered y)
    (hplo : 0 < cB.pTopLoR) (htarget : 0 < (Readout.stageSetup pd j).inp.target)
    (hu : 0 < BoxesGeneric.ustarAt pd j) (hseed : 0 < BoxesGeneric.seedAmpAt pd j)
    (hlo : 0 < cB.rLoR) :
    y.Theta (Fin.last j) < 0 ∧ y.Omega (Fin.last j) < 0 ∧
      cB.pTopLoR * (Readout.stageSetup pd j).inp.target ≤ Readings.Pamp y (Fin.last j) := by
  rw [Boxes.ofList_inRecovered] at hB
  have hP := (hB.2 _ (BoxesGeneric.spec_PampTopB_mem cB pd j)).1
  have hS := (hB.2 _ (BoxesGeneric.spec_slopeRatioB_mem cB pd j)).1
  change cB.pTopLoR ≤ Readings.Pamp y (Fin.last j) / (Readout.stageSetup pd j).inp.target at hP
  change cB.rLoR ≤ y.Omega (Fin.last j) /
    (BoxesGeneric.ustarAt pd j * min (y.Theta (Fin.last j)) (-(BoxesGeneric.seedAmpAt pd j / 2)))
    at hS
  rw [le_div_iff₀ htarget] at hP
  have hPpos : 0 < Readings.Pamp y (Fin.last j) := lt_of_lt_of_le (mul_pos hplo htarget) hP
  have hΘ : y.Theta (Fin.last j) < 0 := (Pamp_pos_iff y _).1 hPpos
  have hD : BoxesGeneric.ustarAt pd j *
      min (y.Theta (Fin.last j)) (-(BoxesGeneric.seedAmpAt pd j / 2)) < 0 :=
    mul_neg_of_pos_of_neg hu (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hq : 0 < y.Omega (Fin.last j) / (BoxesGeneric.ustarAt pd j *
      min (y.Theta (Fin.last j)) (-(BoxesGeneric.seedAmpAt pd j / 2))) :=
    hlo.trans_le hS
  refine ⟨hΘ, ?_, hP⟩
  rcases div_pos_iff.1 hq with ⟨_, h⟩ | ⟨h, _⟩
  · exact absurd h (not_lt.2 hD.le)
  · exact h

/-- Lower recovery of the amplitude box of the newest layer during the steer, from the blend end and
the signs of `bcoef`, when `pTopLoR(steer) ≤ pTopLoR(blend) e^{-θ tan θ}`. -/
theorem PampTop_lower_of_runs (cB : BoxesGeneric.BlendBoxConsts) (cS : BoxesGeneric.SteerBoxConsts)
    (pd : ProtocolData) (j : ℕ) (hpr : Regularity.ProfileFacts pd.pr)
    (hpf : Stage1SteerMass.ProfileFacts pd.pr) {H2 : ℝ} (hH2 : ∀ y : ℝ, |pd.pr.eta2 y| ≤ H2)
    (hz2 : 0 ≤ pd.th.z2Lo)
    (hΓ : 0 < (Readout.stageSetup pd j).inp.Gam) (hΛ : 0 < (Readout.stageSetup pd j).inp.Lam)
    (hbl : 1 ≤ (Readout.stageSetup pd j).inp.blendLen)
    (hsl : (Readout.stageSetup pd j).inp.steerLen = 1 + 1 / (Readout.stageSetup pd j).inp.Lam)
    (hN : 0 ≤ (Readout.stageSetup pd j).P.Nlay (Fin.last j))
    (hz1 : 0 ≤ (Readout.stageSetup pd j).z1 pd.pr pd.th)
    (hplo : 0 < cB.pTopLoR) (htarget : 0 < (Readout.stageSetup pd j).inp.target)
    (hu : 0 < BoxesGeneric.ustarAt pd j) (hseed : 0 < BoxesGeneric.seedAmpAt pd j)
    (hslo : 0 < cB.rLoR)
    (hB : (Boxes.ofList (BoxesGeneric.blendList cB pd j) (BoxesGeneric.blendC cB pd j)).InRecovered
      ((Readout.stageSetup pd j).preSteer pd.pr pd.th ((Readout.stageSetup pd j).t1 pd.pr pd.th)))
    {l c : ℝ} {x : ℝ → StageState (j + 1)}
    (hc : c ∈ Icc ((Readout.stageSetup pd j).t1 pd.pr pd.th)
      ((Readout.stageSetup pd j).tb pd.pr pd.th))
    (hx : ODE.SolvesOn ((Readout.stageSetup pd j).fieldAt pd.pr pd.th l)
      ((Readout.stageSetup pd j).U pd.th) ((Readout.stageSetup pd j).t1 pd.pr pd.th) c x)
    (hx0 : x ((Readout.stageSetup pd j).t1 pd.pr pd.th) =
      (Readout.stageSetup pd j).preSteer pd.pr pd.th ((Readout.stageSetup pd j).t1 pd.pr pd.th))
    (hac : ∀ t ∈ Ioo ((Readout.stageSetup pd j).t1 pd.pr pd.th) c,
      0 < Readings.acoef pd.pr.eta (Readout.stageSetup pd j).P t (x t) (Fin.last j))
    {k c₀ θ : ℝ} (hk : 0 < k) (hc₀ : 0 < c₀) (hθ : θ < Real.pi / 2)
    (hkθ : k * (1 / ((Readout.stageSetup pd j).inp.Lam * (Readout.stageSetup pd j).inp.Gam)) ≤ θ)
    (hak : ∀ t ∈ Ioo ((Readout.stageSetup pd j).t1 pd.pr pd.th) c,
      (Readout.stageSetup pd j).t1 pd.pr pd.th + 1 / (Readout.stageSetup pd j).inp.Gam < t →
      c₀ * Readings.acoef pd.pr.eta (Readout.stageSetup pd j).P t (x t) (Fin.last j) ≤ k)
    (hbk : (Readout.stageSetup pd j).P.Nlay (Fin.last j) *
      (|l| * |(Readout.stageSetup pd j).chi1 pd.pr pd.th| * H2) ≤ c₀ * k)
    (hlo : cS.pTopLoR ≤ cB.pTopLoR * Real.exp (-(θ * Real.tan θ))) :
    ∀ t ∈ Icc ((Readout.stageSetup pd j).t1 pd.pr pd.th) c,
      (BoxesGeneric.specPampTop cS pd j).lo' ≤ (BoxesGeneric.specPampTop cS pd j).f (x t) := by
  obtain ⟨hΘ1, hΩ1, hP1⟩ := blendEnd_signs cB pd j hB hplo htarget hu hseed hslo
  rw [← hx0] at hΘ1 hΩ1 hP1
  obtain ⟨hb1, hb2⟩ := bcoef_top_signs hpr hpf hH2 hΓ hΛ hbl hz2 hN hz1 hx hx0
  have hℓ0 : 0 ≤ 1 / ((Readout.stageSetup pd j).inp.Lam * (Readout.stageSetup pd j).inp.Gam) :=
    (one_div_pos.2 (mul_pos hΛ hΓ)).le
  have hkℓ0 :
      0 ≤ k * (1 / ((Readout.stageSetup pd j).inp.Lam * (Readout.stageSetup pd j).inp.Gam)) :=
    mul_nonneg hk.le hℓ0
  have hℓ : (Readout.stageSetup pd j).tb pd.pr pd.th -
      ((Readout.stageSetup pd j).t1 pd.pr pd.th + 1 / (Readout.stageSetup pd j).inp.Gam) ≤
      1 / ((Readout.stageSetup pd j).inp.Lam * (Readout.stageSetup pd j).inp.Gam) := by
    have htb : (Readout.stageSetup pd j).tb pd.pr pd.th = (Readout.stageSetup pd j).t1 pd.pr pd.th +
        (Readout.stageSetup pd j).inp.steerLen / (Readout.stageSetup pd j).inp.Gam := rfl
    rw [htb, hsl]
    have : (1 + 1 / (Readout.stageSetup pd j).inp.Lam) / (Readout.stageSetup pd j).inp.Gam =
        1 / (Readout.stageSetup pd j).inp.Gam +
          1 / ((Readout.stageSetup pd j).inp.Lam * (Readout.stageSetup pd j).inp.Gam) := by ring
    rw [this]
    linarith
  have hlen : k * (1 / ((Readout.stageSetup pd j).inp.Lam * (Readout.stageSetup pd j).inp.Gam)) <
      Real.pi / 2 := lt_of_le_of_lt hkθ hθ
  have hlo' : cS.pTopLoR ≤ cB.pTopLoR * Real.exp
      (-(k * Real.tan (k * (1 / ((Readout.stageSetup pd j).inp.Lam *
        (Readout.stageSetup pd j).inp.Gam)))) *
        (1 / ((Readout.stageSetup pd j).inp.Lam * (Readout.stageSetup pd j).inp.Gam))) := by
    refine hlo.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hplo.le)
    have hθ0 : 0 ≤ θ := hkℓ0.trans hkθ
    have htan : Real.tan (k * (1 / ((Readout.stageSetup pd j).inp.Lam *
        (Readout.stageSetup pd j).inp.Gam))) ≤ Real.tan θ := by
      apply Real.strictMonoOn_tan.monotoneOn
      · exact ⟨by linarith [hkℓ0, Real.pi_pos], hlen⟩
      · exact ⟨by linarith [hθ0, Real.pi_pos], hθ⟩
      · exact hkθ
    have htan0 : 0 ≤ Real.tan (k * (1 / ((Readout.stageSetup pd j).inp.Lam *
        (Readout.stageSetup pd j).inp.Gam))) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two hkℓ0 hlen.le
    have h3 := mul_le_mul hkθ htan htan0 hθ0
    nlinarith [h3]
  exact PampTop_lower cS pd j hc hx (le_add_of_nonneg_right (one_div_pos.2 hΓ).le) hℓ0 hℓ hΘ1 hΩ1
    htarget hP1 hac
    (fun t ht htd ↦ hb1 t (Ioo_subset_Icc_self ht) htd.le) hk hc₀ hlen
    (fun t ht htd ↦ hak t ht htd)
    (fun t ht htd ↦ (hb2 t (Ioo_subset_Icc_self ht) htd.le).trans hbk) hlo'

/-- A state in the recovered steer boxes with `pTopLoR > 0` has negative `Theta` in the newest
layer. -/
theorem steerEnd_Theta_neg (cS : BoxesGeneric.SteerBoxConsts) (pd : ProtocolData) (j : ℕ)
    {y : StageState (j + 1)}
    (hS : (Boxes.ofList (BoxesGeneric.steerList cS pd j)
      (BoxesGeneric.steerC cS pd j)).InRecovered y)
    (hplo : 0 < cS.pTopLoR) (htarget : 0 < (Readout.stageSetup pd j).inp.target) :
    y.Theta (Fin.last j) < 0 := by
  rw [Boxes.ofList_inRecovered] at hS
  have hP := (hS.2 _ (BoxesGeneric.spec_PampTop_mem cS pd j)).1
  change cS.pTopLoR ≤ Readings.Pamp y (Fin.last j) / (Readout.stageSetup pd j).inp.target at hP
  rw [le_div_iff₀ htarget] at hP
  exact (Pamp_pos_iff y _).1 (lt_of_lt_of_le (mul_pos hplo htarget) hP)

/-- On the steer window, the horizontal component of the newest covector of the family readout is
the prescribed value `ZsteerAt`. -/
theorem familyReadout_zeta1_eq_ZsteerAt (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) {j : ℕ} (l : ℝ)
    (hpr : Regularity.ProfileFacts (Protocol.protocolData W.CS P N1 k).pr)
    (hpf : Stage1SteerMass.ProfileFacts (Protocol.protocolData W.CS P N1 k).pr)
    (hΓ : 0 < (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.Gam)
    (hΛ : 0 ≤ (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.Lam)
    (hbl : 1 ≤ (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.blendLen)
    (hz2 : 0 ≤ (Protocol.protocolData W.CS P N1 k).th.z2Lo)
    (hord : (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tin ≤
      Readout.tOne (Protocol.protocolData W.CS P N1 k) j)
    (hsol : ODE.SolvesOn
      ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l)
      ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tin
      ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l))
    (hpre : (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l
        (Readout.tOne (Protocol.protocolData W.CS P N1 k) j) =
      (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).preSteer
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        (Readout.tOne (Protocol.protocolData W.CS P N1 k) j)) :
    ∀ t ∈ Icc (Readout.tOne (Protocol.protocolData W.CS P N1 k) j)
        (Readout.tB (Protocol.protocolData W.CS P N1 k) j),
      ((Protocol.familyReadout W P N1 k (j + 1) l).zeta (j + 1) t) 0 =
        (Protocol.familyReadout W P N1 k (j + 1) l).ZsteerAt P N1 k (j + 1) l t := by
  intro t ht
  have hx := hsol.mono hord le_rfl
  have hZ := SteerAlong.zeta1_eq_Zsteer
    (S := Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j) hpr hΓ.le hΛ hz2 hx hpre
    (fun s hs ↦ omega1_eq_zero_of_le hpf
      (c := (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).clock) hΓ _ (by
        change (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).ta
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
          1 / (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.Gam ≤ s
        have h1 : (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).t1
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th =
            (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).ta
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th +
            (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.blendLen /
              (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.Gam := rfl
        have h2 : 1 / (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.Gam ≤
            (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.blendLen /
              (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.Gam :=
          div_le_div_of_nonneg_right hbl hΓ.le
        have : (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).t1
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th < s :=
          hs.1
        linarith)) t ht
  have hw : Readout.tIn (Protocol.protocolData W.CS P N1 k) j ≤ t ∧
      t ≤ Readout.tB (Protocol.protocolData W.CS P N1 k) j := ⟨le_trans hord ht.1, ht.2⟩
  have hζ := Bridge.familyReadout_zeta_eq W P N1 k l hw (Fin.last j)
  simp only [Fin.val_last] at hζ
  have hZ' : (Readings.zeta (Readout.stageOut (Protocol.protocolData W.CS P N1 k) j).P
      ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
        (Fin.last j)) 0 =
      StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
        (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).clock
        ((Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l) t := hZ
  rw [hζ, hZ']
  have hw1 : Readout.tIn (Protocol.protocolData W.CS P N1 k) j ≤
      Readout.tOne (Protocol.protocolData W.CS P N1 k) j ∧
      Readout.tOne (Protocol.protocolData W.CS P N1 k) j ≤
        Readout.tB (Protocol.protocolData W.CS P N1 k) j :=
    ⟨hord, ht.1.trans ht.2⟩
  have hζ1 := Bridge.familyReadout_zeta_eq W P N1 k l hw1 (Fin.last j)
  simp only [Fin.val_last] at hζ1
  have ht1 : (Protocol.familyReadout W P N1 k (j + 1) l).tOne (j + 1) =
      Readout.tOne (Protocol.protocolData W.CS P N1 k) j := Bridge.readout_tOne_succ W P N1 k j
  have hG : (Protocol.familyReadout W P N1 k (j + 1) l).Gam P N1 k (j + 1) =
      (Readout.inputs (Protocol.protocolData W.CS P N1 k) j).Gam :=
    ReadoutDict.readout_Gam_succ W P N1 k j
  have hL : SkeletonReadout.Lam P N1 k (j + 1) =
      (Readout.inputs (Protocol.protocolData W.CS P N1 k) j).Lam :=
    ReadoutDict.readout_Lam_succ W P N1 k j
  have hΓ' : (Readout.inputs (Protocol.protocolData W.CS P N1 k) j).Gam ≠ 0 := hΓ.ne'
  unfold SkeletonReadout.ZsteerAt StageField.Zsteer
  rw [ht1, hζ1, hpre, hG, hL, ReadoutDict.steer_dip_arg hΓ']
  rfl

end RecoverSPamp
end StageAux
end Skeleton
end AffineCore
