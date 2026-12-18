/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.StageAux.Stage1Run

public import AffineCore.Skeleton.Framework.StageAux.Stage1Closed
public import AffineCore.Skeleton.Statement.StageAnalysis.Stage1Landing
import AffineCore.Skeleton.Framework.StageAux.Junction
import CAS.CEGA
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Proposition 4.12 (d): the angle across the first junction

We prove Proposition 4.12 (d) about the angle `psi` near the end of the first stage and the start of
the second. During the steer `psi = s - arcsin Zsteer` with `Zsteer` smooth and bounded below `1`,
so `psi` is smooth there (`contDiff_const_sub_arcsin`). `Zsteer` vanishes just after the hand-off
and near the end of the steer, so the iterated derivatives of `psi` vanish there, which matches the
constant angle `psi` keeps during the second growth (`hold_of_stage2`).
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1PsiSmooth

/-- `s - arcsin Z` is smooth for a smooth `Z` with `|Z| ≤ c < 1`. -/
private theorem contDiff_const_sub_arcsin {Z : ℝ → ℝ} {c s : ℝ} (hZ : ContDiff ℝ ∞ Z)
    (hb : ∀ t : ℝ, |Z t| ≤ c)
    (hc : c < 1) : ContDiff ℝ ∞ (fun t ↦ s - Real.arcsin (Z t)) := by
  have harc : ContDiff ℝ ∞ (fun t ↦ Real.arcsin (Z t)) := by
    refine contDiff_iff_contDiffAt.mpr (fun t ↦ ?_)
    obtain ⟨h1, h2⟩ := abs_le.mp (hb t)
    exact (Real.contDiffAt_arcsin (by linarith) (by linarith)).comp t hZ.contDiffAt
  exact contDiff_const.sub harc

/-- On an open interval where `f` is constant, its iterated derivatives within `[a, b]` vanish. -/
private theorem iteratedDerivWithin_eq_zero_on {f : ℝ → ℝ} {a b u v c : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hconst : ∀ t ∈ Ioo u v, f t = c) :
    ∀ t ∈ Ioo u v, iteratedDerivWithin n f (Icc a b) t = 0 := by
  intro t ht
  have hev : f =ᶠ[𝓝[Icc a b] t] fun _ ↦ c :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) (fun y hy ↦ hconst y hy))
  rw [hev.iteratedDerivWithin_eq (hconst t ht), iteratedDerivWithin_const, ite_eq_right hn]

/-- If a smooth `f` is constant just to the right of `x`, its iterated derivatives within `[a, b]`
vanish at `x`. -/
private theorem iteratedDerivWithin_eq_zero_of_const_right {f : ℝ → ℝ} {a b x d c : ℝ} {n : ℕ}
    (hn : n ≠ 0)
    (hab : a < b) (hf : ContDiffOn ℝ ∞ f (Icc a b)) (hx : x ∈ Icc a b) (hxd : x < d) (hdb : d ≤ b)
    (hconst : ∀ t ∈ Ioo x d, f t = c) : iteratedDerivWithin n f (Icc a b) x = 0 := by
  have hcont : ContinuousOn (iteratedDerivWithin n f (Icc a b)) (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) (uniqueDiffOn_Icc hab)
  have hsub : Ioo x d ⊆ Icc a b := fun t ht ↦ ⟨hx.1.trans ht.1.le, ht.2.le.trans hdb⟩
  have hzero := iteratedDerivWithin_eq_zero_on (a := a) (b := b) hn hconst
  have h1 : Tendsto (iteratedDerivWithin n f (Icc a b)) (𝓝[Ioo x d] x)
      (𝓝 (iteratedDerivWithin n f (Icc a b) x)) := ((hcont x hx).mono hsub).tendsto
  have h2 : Tendsto (iteratedDerivWithin n f (Icc a b)) (𝓝[Ioo x d] x) (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht ↦ (hzero t ht).symm))
  have : (𝓝[Ioo x d] x).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hxd]; infer_instance
  exact tendsto_nhds_unique h1 h2

/-- If a smooth `f` is constant just to the left of `x`, its iterated derivatives within `[a, b]`
vanish at `x`. -/
private theorem iteratedDerivWithin_eq_zero_of_const_left {f : ℝ → ℝ} {a b x d c : ℝ} {n : ℕ}
    (hn : n ≠ 0)
    (hab : a < b) (hf : ContDiffOn ℝ ∞ f (Icc a b)) (hx : x ∈ Icc a b) (hdx : d < x) (had : a ≤ d)
    (hconst : ∀ t ∈ Ioo d x, f t = c) : iteratedDerivWithin n f (Icc a b) x = 0 := by
  have hcont : ContinuousOn (iteratedDerivWithin n f (Icc a b)) (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) (uniqueDiffOn_Icc hab)
  have hsub : Ioo d x ⊆ Icc a b := fun t ht ↦ ⟨had.trans ht.1.le, ht.2.le.trans hx.2⟩
  have hzero := iteratedDerivWithin_eq_zero_on (a := a) (b := b) hn hconst
  have h1 : Tendsto (iteratedDerivWithin n f (Icc a b)) (𝓝[Ioo d x] x)
      (𝓝 (iteratedDerivWithin n f (Icc a b) x)) := ((hcont x hx).mono hsub).tendsto
  have h2 : Tendsto (iteratedDerivWithin n f (Icc a b)) (𝓝[Ioo d x] x) (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht ↦ (hzero t ht).symm))
  have : (𝓝[Ioo d x] x).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hdx]; infer_instance
  exact tendsto_nhds_unique h1 h2

/-- Just after the first clock unit of the steer, the prescribed horizontal covector vanishes on an
interval. -/
private theorem Zsteer_zero_after_handoff {pr : SteerProfiles} (hpr : Regularity.ProfileFacts pr)
    (hη1 : ∀ y : ℝ, 1 ≤ y → pr.eta y = 1) {c : StageClock} (hΓ : 0 < c.Gam) (hΛ : 0 < c.Lam)
    (F : StageFrozen) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (F.t1 + 1 / c.Gam) (F.t1 + 1 / c.Gam + δ),
      StageField.Zsteer pr c F t = 0 := by
  obtain ⟨δ₀, hδ₀, hvan⟩ := hpr.eta2_left
  have hΓne := hΓ.ne'
  have hΛne := hΛ.ne'
  refine ⟨δ₀ / (c.Lam * c.Gam), div_pos hδ₀ (mul_pos hΛ hΓ), fun t ht ↦ ?_⟩
  have e1 : c.Gam * (1 / c.Gam) = 1 := mul_one_div_cancel hΓne
  have e2 : c.Gam * (1 / c.Gam + δ₀ / (c.Lam * c.Gam)) = 1 + δ₀ / c.Lam := by field_simp
  have e3 : c.Lam * (δ₀ / c.Lam) = δ₀ := by field_simp
  have hA : 1 ≤ c.Gam * (t - F.t1) := by cas
  have hB : c.Lam * (c.Gam * (t - F.t1) - 1) ≤ δ₀ := by
    have h1 := mul_le_mul_of_nonneg_left (show t - F.t1 ≤
        1 / c.Gam + δ₀ / (c.Lam * c.Gam) by linarith [ht.2]) hΓ.le
    have h2 : c.Gam * (t - F.t1) - 1 ≤ δ₀ / c.Lam := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hΛ.le
    linarith
  unfold StageField.Zsteer
  rw [hη1 _ hA, hvan _ hB]
  ring

/-- Near the end of the steer, the prescribed horizontal covector vanishes. -/
private theorem Zsteer_zero_near_end {pr : SteerProfiles} (hη1 : ∀ y : ℝ, 1 ≤ y → pr.eta y = 1)
    (hη2 : tsupport pr.eta2 ⊆ Ioo 0 1) {c : StageClock} (hΓ : 0 < c.Gam) (hΛ : 0 < c.Lam)
    (F : StageFrozen) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, F.t1 + (1 + 1 / c.Lam) / c.Gam - δ ≤ t →
    StageField.Zsteer pr c F t = 0 := by
  obtain ⟨δ₀, hδ₀, hvan⟩ := Junction.eta2_right_vanish_of_tsupport hη2
  have hΓne := hΓ.ne'
  have hΛne := hΛ.ne'
  refine ⟨min δ₀ 1 / (c.Lam * c.Gam), div_pos (lt_min hδ₀ one_pos) (mul_pos hΛ hΓ), fun t ht ↦ ?_⟩
  have hmin1 : min δ₀ 1 ≤ 1 := min_le_right _ _
  have hmin0 : min δ₀ 1 ≤ δ₀ := min_le_left _ _
  have h1 : (1 + 1 / c.Lam) / c.Gam - min δ₀ 1 / (c.Lam * c.Gam) ≤ t - F.t1 := by linarith [ht]
  have e1 : c.Gam * ((1 + 1 / c.Lam) / c.Gam - min δ₀ 1 / (c.Lam * c.Gam)) =
      1 + (1 - min δ₀ 1) / c.Lam := by
    grind
  have h2 : 1 + (1 - min δ₀ 1) / c.Lam ≤ c.Gam * (t - F.t1) := by nlinarith
  have h3 : 0 ≤ (1 - min δ₀ 1) / c.Lam := div_nonneg (by linarith) hΛ.le
  have hA : 1 ≤ c.Gam * (t - F.t1) := by linarith
  have hB : 1 - δ₀ ≤ c.Lam * (c.Gam * (t - F.t1) - 1) := by
    have h4 : (1 - min δ₀ 1) / c.Lam ≤ c.Gam * (t - F.t1) - 1 := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hΛ.le
    have e2 : c.Lam * ((1 - min δ₀ 1) / c.Lam) = 1 - min δ₀ 1 := by field_simp
    rw [e2] at h5
    linarith
  unfold StageField.Zsteer
  rw [hη1 _ hA, hvan _ hB]
  ring

/-- The angle formula `ψ = s - arcsin Z` on `[0, T]` from its pieces: `ψ = 0` up to `t1`, where
`Z = sin s`, the steering formula on `[t1, tB]`, `Z = 0` from `tB - δ` on, and the hold after
`tB`. -/
private theorem psi_formula_of_pieces {ψ Z : ℝ → ℝ} {s tin t1 tB T δ : ℝ} (hs0 : 0 < s)
    (hs : s ≤ Real.pi / 2) (h01 : tin ≤ t1) (h1B : t1 ≤ tB) (hδ : 0 < δ)
    (hψ0 : ∀ t, t < tin → ψ t = 0) (hψ1 : ∀ t ∈ Icc tin t1, ψ t = 0)
    (hψ2 : ∀ t ∈ Icc t1 tB, ψ t = s - Real.arcsin (Z t))
    (hZle : ∀ t, t ≤ t1 → Z t = Real.sin s) (hZend : ∀ t, tB - δ ≤ t → Z t = 0)
    (hhold : ∀ t ∈ Ioc tB T, ψ t = ψ tB) :
    ∀ t ∈ Icc 0 T, ψ t = s - Real.arcsin (Z t) := by
  have harc0 : s - Real.arcsin (Real.sin s) = 0 := by
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) hs, sub_self]
  have hψB : ψ tB = s := by
    rw [hψ2 _ ⟨h1B, le_rfl⟩, hZend _ (by linarith), Real.arcsin_zero, sub_zero]
  intro t ht
  by_cases hlt : t < tin
  · rw [hψ0 t hlt, hZle t (hlt.le.trans h01), harc0]
  push Not at hlt
  by_cases hle : t ≤ t1
  · rw [hψ1 t ⟨hlt, hle⟩, hZle t hle, harc0]
  push Not at hle
  by_cases hle' : t ≤ tB
  · exact hψ2 t ⟨hle.le, hle'⟩
  push Not at hle'
  rw [hhold t ⟨hle', ht.2⟩, hψB, hZend t (by linarith), Real.arcsin_zero, sub_zero]

/-- A function smooth on `[0, T]` that is zero on `[tin, t1]`, constant just after `c` and constant
after `tB` has vanishing derivatives of every positive order at `ta`, `t1`, `c` and `tB`. -/
private theorem iteratedDerivWithin_zero_of_flat {ψ : ℝ → ℝ} {tin ta t1 c tB T δ s : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hT : 0 < T) (hsmooth : ContDiffOn ℝ ∞ ψ (Icc 0 T)) (hpos0 : 0 < tin)
    (hA1 : tin ≤ ta) (hA2 : ta < t1) (hc : t1 < c) (hA3 : c < tB) (h12 : tB < T) (hδ : 0 < δ)
    (hψ1 : ∀ t ∈ Icc tin t1, ψ t = 0) (hψc : ∀ t ∈ Ioo c (min (c + δ) tB), ψ t = s)
    (hhold : ∀ t ∈ Ioc tB T, ψ t = ψ tB) :
    iteratedDerivWithin n ψ (Icc 0 T) ta = 0 ∧ iteratedDerivWithin n ψ (Icc 0 T) t1 = 0 ∧
    iteratedDerivWithin n ψ (Icc 0 T) c = 0 ∧ iteratedDerivWithin n ψ (Icc 0 T) tB = 0 := by
  have hn' : n ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact iteratedDerivWithin_eq_zero_of_const_right hn' hT hsmooth
      ⟨hpos0.le.trans hA1, by linarith⟩ hA2 (by linarith)
      (fun t ht ↦ hψ1 t ⟨hA1.trans ht.1.le, ht.2.le⟩)
  · exact iteratedDerivWithin_eq_zero_of_const_left hn' hT hsmooth ⟨by linarith, by linarith⟩ hA2
      (hpos0.le.trans hA1) (fun t ht ↦ hψ1 t ⟨hA1.trans ht.1.le, ht.2.le⟩)
  · exact iteratedDerivWithin_eq_zero_of_const_right hn' hT hsmooth ⟨by linarith, by linarith⟩
      (lt_min (lt_add_of_pos_right _ hδ) hA3) ((min_le_right _ _).trans h12.le) hψc
  · exact iteratedDerivWithin_eq_zero_of_const_right hn' hT hsmooth ⟨by linarith, h12.le⟩ h12
      le_rfl (fun t ht ↦ hhold t ⟨ht.1, ht.2.le⟩)

/-- The first steering field is smooth, bounded by `zPlus`, and equal to `sin sStar` up to
`t1`. -/
private theorem firstLandingAngle_Zsteer {W : StageWindows} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} (h : Stage1RowsA.GrowthHyps W P N1 k) (hS : Stage1RowsA.SteerHyps W P)
    (hP : P.Admissible) {D : Protocol.StageSetup.StageRunData 0}
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ l ∈ Icc 0 (Protocol.Readout.stageSetup
      (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax,
      ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).psi ∈
        Icc (P.sStar - 1) (P.sStar + 1)) :
    ContDiff ℝ ∞ (StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))) ∧
    (∀ t : ℝ, |StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) t| ≤
      P.zPlus) ∧
    ∀ t : ℝ, t ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th →
      StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) t =
        Real.sin P.sStar := by
  have hγ := h.gam_pos
  have hs := h.sin_pos
  have hcl : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock =
      ⟨P.sigma0 * Real.sin P.sStar, P.Lambda1⟩ := Stage1Readout.clock_zero W P N1 k
  have hclG : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Gam =
      P.sigma0 * Real.sin P.sStar := by rw [hcl]
  have hclL : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Lam =
      P.Lambda1 := by rw [hcl]
  have hΓ0 : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Gam := by
    rw [hclG]; exact hγ
  have hΛ0 : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Lam := by
    rw [hclL]; exact h.Lambda1_pos
  have hlam : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∈
      Icc 0 (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax :=
    ⟨hC.lam_mem.1.le, hC.lam_mem.2⟩
  have SR := Stage1Run.steerRun_of_conclusions W P hP hS.sStar_le_eighth N1
      h.one_lt_N1.le k D hC _ hlam
    (hbox _ hlam)
  have hz1 :
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).z1 =
      Real.sin P.sStar := SR.z1_eq
  have hchi :
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).chi1 =
      1 := SR.chi1_eq
  have hZsmooth :
      ContDiff ℝ ∞ (StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))) :=
    Regularity.contDiff_Zsteer _ _ _ h.profiles.eta_smooth h.profiles.eta2_smooth
  have hlamMax : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax =
      P.cLam * P.Lambda1 * Real.sin P.sStar := by
    rw [Stage1Readout.stageSetup_zero_inp, Stage1Readout.inputs_zero_lamMax]
  have hcZl : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax *
      P.H2 ≤ P.zPlus := by
    rw [hlamMax]; unfold DesignParams.zPlus; exact le_of_eq (by ring)
  have hZb : ∀ t : ℝ, |StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) t| ≤
      P.zPlus := fun t ↦
    (Stage1SteerBridge.Zsteer_abs_le SR.prof SR.eta2_bound hΓ0 hΛ0 _ hz1 hs.le hchi
      SR.lam_nonneg SR.lam_le t).1.trans
      (max_le hS.sin_le_zPlus hcZl)
  have hZle : ∀ t : ℝ, t ≤ (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th →
      StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) t =
      Real.sin P.sStar := fun t ht ↦ by
    rw [Regularity.Zsteer_eq_z1 h.profiles hΓ0.le hΛ0.le
        (F := (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) ht, hz1]
  exact ⟨hZsmooth, hZb, hZle⟩

/-- Proposition 4.12 (d) for the readout from the first-stage hypotheses, the stage index facts and
the hold of `psi` during the second growth. -/
private theorem firstLandingAngle_of_conclusions {W : StageWindows} {P : DesignParams} {N1 : ℝ}
    {k : ℕ → ℕ} (h : Stage1RowsA.GrowthHyps W P N1 k) (hS : Stage1RowsA.SteerHyps W P)
    (hP : P.Admissible) {D : Protocol.StageSetup.StageRunData 0}
    (hC : Protocol.StageSetup.StageConclusions (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) D)
    (hbox : ∀ l ∈ Icc 0 (Protocol.Readout.stageSetup
      (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax,
      ∀ t ∈ Icc ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t).psi ∈
        Icc (P.sStar - 1) (P.sStar + 1))
    (hidx : ∀ t ∈ Ico ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tB 1),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 0)
    (hidxB : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = 1)
    (h12 : (Protocol.readout W P N1 k).tB 1 < (Protocol.readout W P N1 k).tOne 2)
    (hhold : ∀ t ∈ Ioc ((Protocol.readout W P N1 k).tB 1) ((Protocol.readout W P N1 k).tOne 2),
      (Protocol.readout W P N1 k).psi t =
      (Protocol.readout W P N1 k).psi ((Protocol.readout W P N1 k).tB 1)) :
    StageAnalysis.FirstLandingAngle P N1 k (Protocol.readout W P N1 k) := by
  have hγ := h.gam_pos
  have hcl : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock =
      ⟨P.sigma0 * Real.sin P.sStar, P.Lambda1⟩ := Stage1Readout.clock_zero W P N1 k
  have hclG : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Gam =
      P.sigma0 * Real.sin P.sStar := by rw [hcl]
  have hclL : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Lam =
      P.Lambda1 := by rw [hcl]
  have hΓ0 : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Gam := by
    rw [hclG]; exact hγ
  have hΛ0 : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Lam := by
    rw [hclL]; exact h.Lambda1_pos
  have htin : (Protocol.readout W P N1 k).tIn 1 = 1 := Bridge.readout_tIn_one W P N1 k
  have ht1R : (Protocol.readout W P N1 k).tOne 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    Stage1Readout.tOne_one W P N1 k
  have htAR : (Protocol.readout W P N1 k).tA 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).ta
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    Stage1Readout.tA_one W P N1 k
  have htBR : (Protocol.readout W P N1 k).tB 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    Stage1Readout.tB_one W P N1 k
  have hΓR : (Protocol.readout W P N1 k).Gam P N1 k 1 = P.sigma0 * Real.sin P.sStar :=
    Stage1Readout.Gam_one W P N1 k
  obtain ⟨h01, h1a⟩ := Stage1RowsA.tin_le_ta_le_t1 h
  have htb := Stage1Run.tb0_eq W P N1 k
  have ht1tb : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    Stage1RowsA.t1_le_tb h
  have hA1 : (Protocol.readout W P N1 k).tIn 1 ≤ (Protocol.readout W P N1 k).tA 1 := by
    rw [htin, htAR]; exact h01
  have hA2 : (Protocol.readout W P N1 k).tA 1 < (Protocol.readout W P N1 k).tOne 1 := by
    rw [htAR, ht1R, Stage1Readout.t1_zero_eq]; exact lt_add_of_pos_right _ (one_div_pos.mpr hγ)
  have hA3 : (Protocol.readout W P N1 k).tOne 1 + ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹ <
      (Protocol.readout W P N1 k).tB 1 := by
    rw [ht1R, htBR, hΓR, htb, add_div, one_div]
    have : 0 < 1 / P.Lambda1 / (P.sigma0 * Real.sin P.sStar) := by have := h.Lambda1_pos; positivity
    linarith
  have hpos0 : 0 < (Protocol.readout W P N1 k).tIn 1 := by rw [htin]; exact one_pos
  have hT : 0 < (Protocol.readout W P N1 k).tOne 2 := by
    have := inv_pos.mpr hγ; rw [hΓR] at hA3; linarith
  have hlam : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∈
      Icc 0 (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).inp.lamMax :=
    ⟨hC.lam_mem.1.le, hC.lam_mem.2⟩
  have SR := Stage1Run.steerRun_of_conclusions W P hP hS.sStar_le_eighth N1
      h.one_lt_N1.le k D hC _ hlam
    (hbox _ hlam)
  have hR := Stage1RowsA.recordOnSteer_readout W P N1 k (h01.trans h1a) ht1tb hidx hidxB
  obtain ⟨hp, _, -, -, _⟩ := Stage1Readout.P_zero W P N1 k
  have hz1 :
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).z1 =
      Real.sin P.sStar := SR.z1_eq
  have hchi :
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).chi1 =
      1 := SR.chi1_eq
  have hz1R : ((Protocol.readout W P N1 k).zeta 1 ((Protocol.readout W P N1 k).tOne 1)) 0 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).z1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    rw [hR.tOne, hR.zeta _ ⟨le_rfl, ht1tb⟩, Stage1Controls.zeta_eq_unitAt hp SR.M_init,
        (Mat2.unitAt_coord _).1]
    exact hz1.symm
  have hchi1R : ‖(Protocol.readout W P N1 k).zeta 1 ((Protocol.readout W P N1 k).tOne 1)‖ =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).chi1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th := by
    rw [hR.tOne, hR.zeta _ ⟨le_rfl, ht1tb⟩, Stage1Controls.zeta_eq_unitAt hp SR.M_init,
        Stage1Basics.norm_unitAt]
    exact hchi.symm
  have RZ : ∀ t : ℝ, (Protocol.readout W P N1 k).Zsteer P N1 k 1 t =
      StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)) t := by
    intro t
    unfold SkeletonReadout.Zsteer
    rw [Stage1Readout.lam_one]
    exact Stage1Readout.ZsteerAt_one_eq W P N1 k (Protocol.readout W P N1 k) _ t hγ.ne' hR.tOne
        hR.sigma hz1R hchi1R
  obtain ⟨hZsmooth, hZb, hZle⟩ := firstLandingAngle_Zsteer h hS hP hC hbox
  obtain ⟨δ1, hδ1, hZhand⟩ :=
    Zsteer_zero_after_handoff h.profiles h.eta_one hΓ0 hΛ0
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
  obtain ⟨δ2, hδ2, hZend⟩ :=
    Zsteer_zero_near_end (pr := (Protocol.protocolData W.CS P N1 k).pr) h.eta_one
        hS.eta2_support hΓ0 hΛ0
    ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
  have hhand :
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).t1 +
      1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Gam =
      (Protocol.readout W P N1 k).tOne 1 + ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹ := by
    rw [hclG, ht1R, hΓR, one_div]
    rfl
  have hend :
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)).t1 +
      (1 + 1 / (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Lam) /
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock.Gam =
      (Protocol.readout W P N1 k).tB 1 := by
    rfl
  rw [hhand] at hZhand
  rw [hend] at hZend
  have hψ0 : ∀ t : ℝ, t < (Protocol.readout W P N1 k).tIn 1 → (Protocol.readout W P N1 k).psi t =
      0 := fun t ht ↦
    StageAux.Bridge.readout_psi_eq_of_lt W P N1 k (by rw [Stage1Readout.tIn_one_eq] at ht; exact ht)
  have hψ1 : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tOne 1),
      (Protocol.readout W P N1 k).psi t = 0 := by
    intro t ht
    have hi :=
      hidx t ⟨ht.1, ht.2.trans_lt
          ((le_add_of_nonneg_right (inv_nonneg.mpr (by rw [hΓR]; exact hγ.le))).trans_lt hA3)⟩
    rw [Stage1Readout.psi_eq W P N1 k ht.1 hi,
        Stage1RowsA.traj_eq_run h t ⟨by rw [htin] at ht; exact ht.1,
      by rw [ht1R] at ht; exact ht.2⟩]
    rfl
  have hψ2 : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne 1) ((Protocol.readout W P N1 k).tB 1),
      (Protocol.readout W P N1 k).psi t =
        P.sStar - Real.arcsin (StageField.Zsteer (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).clock
          ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).frozenAt
            (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
            ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).lam
              (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
          t) := by
    intro t ht
    rw [ht1R, htBR] at ht
    rw [hR.psi t ht, (SR.follow t ht).2.2.1]
  have hformula := psi_formula_of_pieces h.sStar_pos h.sStar_le (hA1.trans hA2.le)
    (by rw [ht1R, htBR]; exact ht1tb) hδ2 hψ0 hψ1 hψ2
    (fun t ht ↦ hZle t (by rw [← ht1R]; exact ht)) hZend hhold
  have hsmooth : ContDiffOn ℝ ∞ (Protocol.readout W P N1 k).psi
      (Icc 0 ((Protocol.readout W P N1 k).tOne 2)) :=
    (contDiff_const_sub_arcsin hZsmooth hZb (hS.zPlus_le.trans_lt (by norm_num))).contDiffOn.congr
      hformula
  refine ⟨fun t ht ↦ by rw [RZ]; exact hformula t ht, hsmooth,
    fun n ↦ Analysis.exists_bound_iteratedDerivWithin hT hsmooth n, fun n hn ↦
      iteratedDerivWithin_zero_of_flat (s := P.sStar) hn hT hsmooth hpos0 hA1 hA2
        (lt_add_of_pos_right _ (inv_pos.mpr (hΓR ▸ hγ))) hA3 h12 hδ1 hψ1 ?_ hhold⟩
  intro t ht
  have htB : t < (Protocol.readout W P N1 k).tB 1 := ht.2.trans_le (min_le_right _ _)
  have hinv : 0 ≤ ((Protocol.readout W P N1 k).Gam P N1 k 1)⁻¹ :=
    inv_nonneg.mpr (by rw [hΓR]; exact hγ.le)
  rw [hψ2 t ⟨by linarith [ht.1], htB.le⟩,
      hZhand t ⟨ht.1.le, (ht.2.trans_le (min_le_left _ _)).le⟩,
    Real.arcsin_zero, sub_zero]

/-- During the second growth up to `tOne 2`, the readout angle `psi` keeps its value at `tB 1`. -/
private theorem hold_of_stage2 {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    (h : Stage1RowsA.GrowthHyps W P N1 k) {u γ : ℝ}
    (hE : Stage2GrowthExists.ExistsData (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1) u γ)
    (H : Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1))
    (hidxB : Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
      (Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) 0) = 1)
    (hidx1 : ∀ t ∈ Ioc ((Protocol.readout W P N1 k).tB 1) ((Protocol.readout W P N1 k).tOne 2),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 1) :
    ∀ t ∈ Ioc ((Protocol.readout W P N1 k).tB 1) ((Protocol.readout W P N1 k).tOne 2),
      (Protocol.readout W P N1 k).psi t =
      (Protocol.readout W P N1 k).psi ((Protocol.readout W P N1 k).tB 1) := by
  intro t ht
  have htB : (Protocol.readout W P N1 k).tB 1 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    Stage1Readout.tB_one W P N1 k
  have ht2 : (Protocol.readout W P N1 k).tOne 2 =
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).t1
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    StageAux.Bridge.readout_tOne_succ W P N1 k 1
  obtain ⟨h01, h1a⟩ := Stage1RowsA.tin_le_ta_le_t1 h
  have htb : (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th :=
    h01.trans (h1a.trans (Stage1RowsA.t1_le_tb h))
  have ht0 : (Protocol.protocolData W.CS P N1 k).H0.tin ≤ t := by
    change (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tin ≤ t
    exact htb.trans (by rw [← htB]; exact ht.1.le)
  have ht' : t ∈ Icc (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :=
    ⟨by change (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0).tb
         (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
         t; rw [← htB]; exact ht.1.le, by rw [← ht2]; exact ht.2⟩
  obtain ⟨hψb, -, -, -, -⟩ := Stage1Readout.at_tB_one W P N1 k hidxB htb
  rw [StageAux.Bridge.readout_psi_eq W P N1 k ht0 (hidx1 t ht), htB, hψb]
  change ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1).traj
      (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th t).psi = _
  rw [Stage2GrowthExists.traj_eq hE H t ht', Stage2GrowthExists.quietCurve_psi,
      Protocol.stageSetup_succ_x0]
  rfl

/-- Proposition 4.12 (d) in closed form from the conclusions slot and the facts of the second
stage. -/
theorem firstLandingAngleStatement_of_slots (hC : Stage1Closed.ConclusionsSlot)
    (hE : ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams)
      (ε εs N1 : ℝ) (k : ℕ → ℕ),
      Stage1Closed.Standing W L P ε εs N1 k →
      (∃ u γ : ℝ, Stage2GrowthExists.ExistsData (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.protocolData W.CS P N1 k).th
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1) u γ) ∧
        Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.protocolData W.CS P N1 k).th
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 1) ∧
        (Protocol.readout W P N1 k).tB 1 < (Protocol.readout W P N1 k).tOne 2 ∧
        (Protocol.readout W P N1 k).tOne 2 < (Protocol.readout W P N1 k).tIn 3) :
    StageAnalysis.FirstLandingAngleStatement := by
  intro W L P ε εs N1 k hW hL hD hP hPW hε hε' hεs hSE hk _hND hSF
  have s : Stage1Closed.Standing W L P ε εs N1 k :=
    ⟨hW, hL, hD, hP, hPW, hε, hε', hεs, hSE, hk, hSF⟩
  obtain ⟨⟨D, hCD⟩, hbox, -⟩ := hC W L P ε εs N1 k s
  obtain ⟨⟨u, γ, hED⟩, H, h12, h23⟩ := hE W L P ε εs N1 k s
  have hG := s.growthHyps
  have hBeq : (Protocol.readout W P N1 k).tB 1 =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 1 := by
    rfl
  have h3 : (Protocol.readout W P N1 k).tIn 3 =
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) 2 :=
    StageAux.Bridge.readout_tIn_succ W P N1 k 2
  have hidxB :=
    Stage1Closed.hidxB_of_local hG
        (by rw [← StageAux.Bridge.readout_tB_eq_tIn_succ W P N1 k 0]; exact h12.trans h23)
  have hidx1 : ∀ t ∈ Ioc ((Protocol.readout W P N1 k).tB 1) ((Protocol.readout W P N1 k).tOne 2),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = 1 := by
    intro t ht
    refine Stage1Closed.stageIndexChain _ 1 t (Stage1Closed.chain_one hG) ?_ ?_
    · rw [← hBeq]; exact ht.1.le
    · rw [← h3]; exact ht.2.trans_lt h23
  exact firstLandingAngle_of_conclusions hG s.steerHyps hP hCD hbox
      (Stage1Closed.hidx0_of_local W P N1 k) hidxB h12
    (hold_of_stage2 hG hED H hidxB hidx1)

end Stage1PsiSmooth
end StageAux
end Skeleton
end AffineCore
