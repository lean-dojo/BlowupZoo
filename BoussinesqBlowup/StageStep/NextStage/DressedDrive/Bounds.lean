/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.StageStep.Landing.PreCrossing
import BoussinesqBlowup.StageStep.StepRecords.RunFacts.History
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.StageStep.NextStage.DriveWindow
import BoussinesqBlowup.StageStep.NextStage.ManoeuvreBudget
import CAS.CEGA
public import BoussinesqBlowup.Evolution.StageLaws.Laws.Regularity
public import BoussinesqBlowup.StageStep.Landing.PreCrossing.DressedPrefix

/-!
# Bounds along the dressed manoeuvre

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `chain_drive_man_dressed_aux_boxNum`: A dressing in the realised Big box at `k = 1` or Small box
  for `k ≥ 2` has `|ε_i| ≤ 0.0015`, `|Λ| ≤ 0.00032` and `|η_add| ≤ 0.002`.
* `DressedRun.prefixEnv`: Before the crossing a dressed run has `0 ≤ Φ ≤ 1.0015 s` and `C` within
  `0.01 s` of `psi0 entryX + [0, 1.0015 s^2 / 2]`.
* `DressedRun.coast`: A dressed run keeps `C ≤ 3/5` up to slow time `1`.
* `DressedRun.cross21`: A dressed run that has not crossed by `U` has used at most slow time `2.1`.
* `DressedRun.childC_floor_abs_le`: After the crossing a dressed run keeps `C ≥ psi0 / tan psi0` and
  `Φ ≥ 1`, and during the manoeuvre `|C| ≤ 6.3` and `C ≥ -1`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- A dressing in the realised Big box at `k = 1` or Small box for `k ≥ 2` has `|ε_i| ≤ 0.0015`,
`|Λ| ≤ 0.00032` and `|η_add| ≤ 0.002`. -/
theorem chain_drive_man_dressed_aux_boxNum (k : ℕ) (hk : 1 ≤ k) (d : ReducedSystem.Dressing)
    (hbig : k = 1 → d.InRealizedBigBox) (hsmall : 2 ≤ k → d.InRealizedSmallBox) :
    (∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015) ∧ (∀ s, |d.Λ s| ≤ 0.00032) ∧
    (∀ s, |d.ηadd s| ≤ 0.002) := by
  rcases Nat.lt_or_ge k 2 with h | h
  · have h1 : k = 1 := by omega
    have hb := hbig h1
    refine ⟨fun s ↦ ⟨hb.eps1 s, hb.eps2 s, hb.eps3 s⟩, fun s ↦ hb.lam s, fun s ↦
        (hb.eta s).trans (by norm_num)⟩
  · have hb := hsmall h
    refine ⟨fun s ↦ ⟨(hb.eps1 s).trans (by norm_num), (hb.eps2 s).trans (by norm_num),
        (hb.eps3 s).trans (by norm_num)⟩,
      fun s ↦ (hb.lam s).trans (by norm_num), fun s ↦ (hb.eta s).trans (by norm_num)⟩

/-- Before the crossing a dressed run has `0 ≤ Φ ≤ 1.0015 s` and `C` within `0.01 s` of
`psi0 entryX + [0, 1.0015 s^2 / 2]`. -/
theorem DressedRun.prefixEnv {κ : ℝ} {Pr : Profiles} {T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {t₁ : ℝ}
    {S : ℕ → ℝ → ℝ} (hR : DressedRun T' k c t₁ S) (hk : 1 ≤ k)
    (hϖ : 0 < T'.varpiS k) (hψ₀ : 0 < T'.psi0 (k + 1)) (hψ1 : T'.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
        (T'.childC k (T'.ofSlow k s)) < 1) →
      overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) t₁) (hU0 : 0 < T'.slow k U) (hU4 : T'.slow k U ≤ 4)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k U)) :
    ∃ sv : ℝ, 0 < sv ∧
      (sv ≤ T'.slow k U → 1 ≤ sv ∧
        (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
          (T'.childC k (T'.ofSlow k s)) < 1) ∧
        overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1) ∧
      (∀ s ∈ Ico 0 (min (T'.slow k U) sv),
        overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.zOf k s).C < 1) ∧
      MonotoneOn (fun s ↦ (T'.zOf k s).Φ) (Icc 0 (min (T'.slow k U) sv)) ∧
      ∀ s ∈ Icc 0 (min (T'.slow k U) sv), 0 ≤ (T'.zOf k s).Φ ∧ (T'.zOf k s).Φ ≤ 1.0015 * s ∧
        T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) - 0.01 * s ≤ (T'.zOf k s).C ∧
        (T'.zOf k s).C ≤ T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) +
          1.0015 * s ^ 2 / 2 + 0.01 * s := by
  obtain ⟨sv, σv, hpos, -, hinit, -, hsolF, hbef, hX, -⟩ := hR.preCrossing
    hϖ hψ₀ hΘ₀ hsvc (by linarith) U hU d hd1 hsol
  obtain ⟨heps, hΛ, hη⟩ := chain_drive_man_dressed_aux_boxNum k hk d hbig hsmall
  have hX01 : 0 ≤ T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ∧
      T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ≤ 1 / 100 := by
    unfold TowerData.entryXOf; split_ifs
    · simp
    · rw [mul_one]; exact ⟨hψ₀.le, hψ1⟩
  have hT0 : 0 < min (T'.slow k U) sv := lt_min hU0 hpos
  have hT4 : min (T'.slow k U) sv ≤ 4 := (min_le_left _ _).trans hU4
  have hΘne : T'.growth (k + 1) (T'.manStart (k + 1)) ≠ 0 := hΘ₀.ne'
  have hinit' : T'.zOf k 0 =
      rsInit (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
      (T'.growth (k + 1) (T'.manStart (k + 1)))
      (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
        T'.growth (k + 1) (T'.manStart (k + 1)) *
        T'.growth (k + 1) (T'.manStart (k + 1))) := by grind
  obtain ⟨hmono, -, -, henv⟩ :=
    ReducedSystem.flat_preCrossingRun_exists_dressed_core_aux hψ₀ hψ1 hX01 heps hΛ hη hT0 hT4 hinit'
    hsolF.1 hsolF.2
  refine ⟨sv, hpos, fun h ↦ ?_, hbef, hmono, henv⟩
  obtain ⟨h1, h2, -, h4, -⟩ := hX h
  exact ⟨h4, h1, h2⟩

/-- A dressed run keeps `C ≤ 3/5` up to slow time `1`. -/
theorem DressedRun.coast {κ : ℝ} {Pr : Profiles} {T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {t₁ : ℝ}
    {S : ℕ → ℝ → ℝ} (hR : DressedRun T' k c t₁ S) (hk : 1 ≤ k)
    (hϖ : 0 < T'.varpiS k) (hψ₀ : 0 < T'.psi0 (k + 1)) (hψ1 : T'.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
        (T'.childC k (T'.ofSlow k s)) < 1) →
      overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) t₁) (hU4 : T'.slow k U ≤ 4)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k U)) :
    ∀ u ∈ Icc (T'.manStart (k + 1)) U, T'.slow k u ≤ 1 → T'.childC k u ≤ 3 / 5 := by
  intro u hu hsl
  have hslow : ∀ t', T'.slow k t' = T'.varpiS k * (t' - T'.manStart (k + 1)) := fun _ ↦ rfl
  have hsof : ∀ t', T'.ofSlow k (T'.slow k t') = t' := fun t' ↦ by
    rw [hslow]; unfold TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hCu : T'.childC k u = (T'.zOf k (T'.slow k u)).C := by
    change T'.childC k u = T'.childC k (T'.ofSlow k (T'.slow k u)); rw [hsof]
  have hsu0 : 0 ≤ T'.slow k u := by rw [hslow]; exact mul_nonneg hϖ.le (by linarith [hu.1])
  have hsuU : T'.slow k u ≤ T'.slow k U := by cas
  rcases eq_or_lt_of_le hsu0 with h0 | h0
  · have : u = T'.manStart (k + 1) := by grind
    rw [this, hR.childC_man (hu.1.trans (hu.2.trans hU.2))]
    have hX : TowerData.entryXOf (k + 1) ≤ 1 := by unfold TowerData.entryXOf; split_ifs <;> norm_num
    nlinarith
  · have hU0 : 0 < T'.slow k U := h0.trans_le hsuU
    obtain ⟨sv, _, hcr, -, -, henv⟩ := hR.prefixEnv hk hϖ
      hψ₀ hψ1 hΘ₀ hsvc U hU hU0 hU4 d hd1 hbig hsmall hsol
    have hssv : T'.slow k u ≤ sv := by grind
    have hmem : T'.slow k u ∈ Icc 0 (min (T'.slow k U) sv) := ⟨hsu0, le_min hsuU hssv⟩
    obtain ⟨-, -, -, hC⟩ := henv _ hmem
    have hX : T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ≤ 1 / 100 := by
      unfold TowerData.entryXOf; split_ifs
      · simp
      · rw [mul_one]; exact hψ1
    rw [hCu]
    nlinarith [hsl, hsu0]

/-- A dressed run that has not crossed by `U` has used at most slow time `2.1`. -/
theorem DressedRun.cross21 {κ : ℝ} {Pr : Profiles} {T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {t₁ : ℝ}
    {S : ℕ → ℝ → ℝ} (hR : DressedRun T' k c t₁ S) (hk : 1 ≤ k)
    (hϖ : 0 < T'.varpiS k) (hψ₀ : 0 < T'.psi0 (k + 1)) (hψ1 : T'.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
        (T'.childC k (T'.ofSlow k s)) < 1) →
      overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) t₁)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k U))
    (hunc : ∀ s' ∈ Icc 0 (T'.slow k U),
      overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) < 1) :
    T'.slow k U ≤ 2.1 := by
  obtain ⟨sv, σv, _, -, hinit, -, hsolF, hbef, hX, -⟩ :=
    hR.preCrossing hϖ hψ₀ hΘ₀ hsvc (by linarith) U hU d hd1 hsol
  obtain ⟨heps, hΛ, hη⟩ := chain_drive_man_dressed_aux_boxNum k hk d hbig hsmall
  have hsv : T'.slow k U < sv := by grind
  have hmin : min (T'.slow k U) sv = T'.slow k U := min_eq_left hsv.le
  rw [hmin] at hsolF
  have hX01 : 0 ≤ T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ∧
      T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ≤ 1 / 100 := by
    unfold TowerData.entryXOf; split_ifs
    · simp
    · rw [mul_one]; exact ⟨hψ₀.le, hψ1⟩
  have hΘne : T'.growth (k + 1) (T'.manStart (k + 1)) ≠ 0 := hΘ₀.ne'
  have hinit' : T'.zOf k 0 =
      rsInit (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
      (T'.growth (k + 1) (T'.manStart (k + 1)))
      (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
        T'.growth (k + 1) (T'.manStart (k + 1)) *
        T'.growth (k + 1) (T'.manStart (k + 1))) := by grind
  have hzC : ∀ s, (T'.zOf k s).C = T'.childC k (T'.ofSlow k s) := fun s ↦ by
    simp [TowerData.zOf, St.C]
  exact dressed_prefix_cross21 hψ₀ hψ1 hX01 hd1 heps hΛ hη hinit' hsolF.1 hsolF.2
    (fun s hs ↦ by rw [hzC]; exact hunc s hs)

/-- `sin x / x ≥ 0.9999` for `0 < x ≤ 1/100`. -/
private theorem chain_drive_man_dressed_aux_floorCap_aux_sinc {x : ℝ} (hx : 0 < x)
    (hx1 : x ≤ 1 / 100) :
    0.9999 ≤ Real.sin x / x := by
  rw [le_div_iff₀ hx]
  have hsg := Real.sin_gt_sub_cube hx
  have hx01 : x ≤ 0.01 := by norm_num at hx1 ⊢; linarith
  have h3 : x ^ 3 ≤ 1 / 10000 * x := by
    have h2 := mul_le_mul hx01 hx01 hx.le (by norm_num : (0 : ℝ) ≤ 0.01)
    nlinarith [h2, hx]
  linarith [hsg, h3]

/-- After the crossing a dressed run keeps `C ≥ psi0 / tan psi0` and `Φ ≥ 1`, and during the
manoeuvre `|C| ≤ 6.3` and `C ≥ -1`. -/
theorem DressedRun.childC_floor_abs_le {κ : ℝ} {Pr : Profiles} {T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {t₁ : ℝ}
    {S : ℕ → ℝ → ℝ} (hR : DressedRun T' k c t₁ S) (hk : 1 ≤ k)
    (hϖ : 0 < T'.varpiS k) (hψ₀ : 0 < T'.psi0 (k + 1)) (hψ1 : T'.psi0 (k + 1) ≤ 1 / 100)
    (hΘ₀ : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
        (T'.childC k (T'.ofSlow k s)) < 1) →
      overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1 →
      T'.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) t₁) (hU4 : T'.slow k U ≤ 4)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (hsol : ReducedSystem.SolvesDressedRs (T'.psi0 (k + 1)) d (fun s ↦
      T'.tauTilt k (T'.ofSlow k s) / T'.psi0 (k + 1))
      (T'.zOf k) 0 (T'.slow k U))
    (hlw : LandingWindowsW)
    (hbox : IsBoxPoint (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
      (T'.growth (k + 1) (T'.manStart (k + 1)))
      (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
        T'.growth (k + 1) (T'.manStart (k + 1))))
    (hcapU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, |T'.childC k u| ≤ 7)
    (hlenU : ∀ sv : ℝ, Evolution.Tower.Crossed T' k sv → 1.8990 ≤ sv → T'.slow k U - sv ≤ 1.921) :
    (∀ u ∈ Icc (T'.manStart (k + 1)) U,
      (∃ s' ∈ Icc 0 (T'.slow k u),
        overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) = 1) →
      T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) ≤ T'.childC k u ∧
      1 ≤ (T'.zOf k (T'.slow k u)).Φ) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) U, |T'.childC k u| ≤ 63 / 10) ∧
    (∀ u ∈ Icc (T'.manStart (k + 1)) U, -1 ≤ T'.childC k u) := by
  have hslow : ∀ t', T'.slow k t' = T'.varpiS k * (t' - T'.manStart (k + 1)) := fun _ ↦ rfl
  have hsof : ∀ t', T'.ofSlow k (T'.slow k t') = t' := fun t' ↦ by
    rw [hslow]; unfold TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hCu : ∀ u, T'.childC k u = (T'.zOf k (T'.slow k u)).C := fun u ↦ by
    change T'.childC k u = T'.childC k (T'.ofSlow k (T'.slow k u)); rw [hsof]
  have hsu : ∀ u ∈ Icc (T'.manStart (k + 1)) U, T'.slow k u ∈ Icc 0 (T'.slow k U) := fun u hu ↦
    ⟨by rw [hslow]; exact mul_nonneg hϖ.le (by linarith [hu.1]),
     by rw [hslow, hslow]; exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hϖ.le⟩
  have hψhalf : T'.psi0 (k + 1) ≤ 1 / 2 := by linarith
  have hψ01 : T'.psi0 (k + 1) ≤ 0.01 := by norm_num at hψ1 ⊢; linarith
  obtain ⟨heps, hΛ, hη⟩ := chain_drive_man_dressed_aux_boxNum k hk d hbig hsmall
  have hD : 0 < c.D ∧ c.D ≤ 1.60 := by
    have h1 := c.lo; have h2 := c.le
    rw [flatScheme.u0_eq] at h1; rw [flatScheme.Dhi_eq] at h2
    exact ⟨by linarith, h2⟩
  obtain ⟨sv, σv, hpos, hreal, hinit, hflat, hsolF, hbef, hX, hunc⟩ :=
    hR.preCrossing hϖ hψ₀ hΘ₀ hsvc hψhalf U hU d hd1 hsol
  have hX01 : 0 ≤ T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ∧
      T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ≤ 1 / 100 := by
    unfold TowerData.entryXOf; split_ifs
    · simp
    · rw [mul_one]; exact ⟨hψ₀.le, hψ1⟩
  have hΘne : T'.growth (k + 1) (T'.manStart (k + 1)) ≠ 0 := hΘ₀.ne'
  have hinit' : T'.zOf k 0 =
      rsInit (T'.psi0 (k + 1)) (TowerData.entryXOf (k + 1))
      (T'.growth (k + 1) (T'.manStart (k + 1)))
      (T'.levelScale k * T'.whatD (k + 1) (T'.manStart (k + 1)) /
        T'.growth (k + 1) (T'.manStart (k + 1)) *
        T'.growth (k + 1) (T'.manStart (k + 1))) := by grind
  obtain ⟨htanpos, htan1, htan2⟩ := excursion_le_aux_tan (T'.psi0 (k + 1)) hψ₀ hψ01
  have hm1 : T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) ≤ 1 := (div_le_one htanpos).2 htan1
  have hm0 : 0.9999 ≤ T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) := by
    rw [le_div_iff₀ htanpos]; linarith [htan2]
  have hmpos : 0 < T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) := div_pos hψ₀ htanpos
  have hslU0 : 0 ≤ T'.slow k U := (hsu U ⟨hU.1, le_rfl⟩).1
  rcases eq_or_lt_of_le hslU0 with hU0 | hU0
  · have honly : ∀ u ∈ Icc (T'.manStart (k + 1)) U, T'.slow k u = 0 ∧
        T'.childC k u = TowerData.entryXOf (k + 1) * T'.psi0 (k + 1) := by
      intro u hu
      have hs0 : T'.slow k u = 0 := le_antisymm (hU0 ▸ (hsu u hu).2) (hsu u hu).1
      have hu' : u = T'.manStart (k + 1) := by grind
      exact ⟨hs0, by rw [hu']; exact hR.childC_man (hU.1.trans hU.2)⟩
    have hX1 : 0 ≤ TowerData.entryXOf (k + 1) ∧ TowerData.entryXOf (k + 1) ≤ 1 := by
      unfold TowerData.entryXOf; split_ifs <;> norm_num
    refine ⟨fun u hu hex ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · exfalso
      obtain ⟨s', hs', hβ⟩ := hex
      rw [(honly u hu).1] at hs'
      have : s' = 0 := le_antisymm hs'.2 hs'.1
      rw [this] at hβ
      unfold overTilt flatControl at hβ
      rw [ReducedSystem.flatStep_of_nonpos 0 le_rfl, mul_zero,
          Real.tan_zero, mul_zero, zero_div] at hβ
      exact zero_ne_one hβ
    · have hXψ : 0 ≤ TowerData.entryXOf (k + 1) * T'.psi0 (k + 1) ∧
          TowerData.entryXOf (k + 1) * T'.psi0 (k + 1) ≤ 1 :=
        ⟨mul_nonneg hX1.1 hψ₀.le, (mul_le_of_le_one_left hψ₀.le hX1.2).trans (by linarith)⟩
      rw [(honly u hu).2, abs_le]; constructor <;> linarith [hXψ.1, hXψ.2]
    · have hXψ : 0 ≤ TowerData.entryXOf (k + 1) * T'.psi0 (k + 1) := mul_nonneg hX1.1 hψ₀.le
      rw [(honly u hu).2]; linarith [hXψ]
  have hT0 : 0 < min (T'.slow k U) sv := lt_min hU0 hpos
  have hT4 : min (T'.slow k U) sv ≤ 4 := (min_le_left _ _).trans hU4
  obtain ⟨-, -, -, henv⟩ :=
    ReducedSystem.flat_preCrossingRun_exists_dressed_core_aux hψ₀ hψ1 hX01 heps hΛ hη hT0 hT4 hinit'
    hsolF.1 hsolF.2
  have hzC : ∀ s, (T'.zOf k s).C = T'.childC k (T'.ofSlow k s) := fun s ↦ rfl
  have hX1 : T'.psi0 (k + 1) * TowerData.entryXOf (k + 1) ≤ 1 / 100 := hX01.2
  have hβC : ∀ s, 1 ≤ s → overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) <
      1 → T'.childC k (T'.ofSlow k s) < 1 := by
    intro s hs1 hβ
    unfold overTilt flatControl at hβ
    rw [ReducedSystem.flatStep_of_one_le s hs1, mul_one, div_lt_one hψ₀] at hβ
    by_contra hge
    have : T'.psi0 (k + 1) ≤ T'.childC k (T'.ofSlow k s) * Real.tan (T'.psi0 (k + 1)) := by
      calc T'.psi0 (k + 1) ≤ Real.tan (T'.psi0 (k + 1)) := htan1
        _ = 1 * Real.tan (T'.psi0 (k + 1)) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_gt hge) htanpos.le
    linarith
  rcases lt_or_ge (T'.slow k U) sv with hUsv | hsvU
  · have huncA := hunc hUsv
    have hm : min (T'.slow k U) sv = T'.slow k U := min_eq_left hUsv.le
    rw [hm] at henv
    have hbounds : ∀ u ∈ Icc (T'.manStart (k + 1)) U, -0.04 ≤ T'.childC k u ∧
        T'.childC k u ≤ 1 := by
      intro u hu
      obtain ⟨-, -, hlo, hhi⟩ := henv _ (hsu u hu)
      rw [hCu u]
      refine ⟨by linarith [hlo, (hsu u hu).1, (hsu u hu).2, hU4, hX01.1], ?_⟩
      rcases le_or_gt (T'.slow k u) 1 with h1 | h1
      · have ht2 : T'.slow k u ^ 2 ≤ 1 := pow_le_one₀ (hsu u hu).1 h1
        linarith [hhi, ht2, hX1, h1, (hsu u hu).1]
      · rw [hzC, hsof]
        have := hβC (T'.slow k u) h1.le (huncA _ (hsu u hu))
        rw [hsof] at this; exact this.le
    refine ⟨fun u hu hex ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · exfalso
      obtain ⟨s', hs', hβ⟩ := hex
      have := huncA s' ⟨hs'.1, hs'.2.trans (hsu u hu).2⟩
      linarith
    · obtain ⟨h1, h2⟩ := hbounds u hu; rw [abs_le]; constructor <;> linarith
    · linarith [(hbounds u hu).1]
  · obtain ⟨hb1, hb2, -, hsv1, hσeq, ⟨R, hRx, hRsv⟩, -, -⟩ := hX hsvU
    have hm : min (T'.slow k U) sv = sv := min_eq_right hsvU
    rw [hm] at henv hsolF
    have hCsv : (T'.zOf k sv).C = T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) := by
      have h := hb2
      unfold overTilt flatControl at h
      rw [ReducedSystem.flatStep_of_one_le sv hsv1, mul_one] at h
      rw [hzC, eq_div_iff htanpos.ne']
      field_simp at h; linarith
    have hsv139 : 1.39 ≤ sv := by
      obtain ⟨-, -, -, hhi⟩ := henv sv ⟨hpos.le, le_rfl⟩
      rw [hCsv] at hhi
      by_contra hlt
      have hlt' : sv < 1.39 := lt_of_not_ge hlt
      have hsq : sv ^ 2 ≤ 1.39 ^ 2 := pow_le_pow_left₀ hpos.le hlt'.le 2
      linarith [hm0, hX1, hpos, hhi, hsq]
    obtain ⟨-, _, -, hcore, -, hcoast⟩ :=
      ReducedSystem.flat_preCrossingRun_exists_dressed_env_aux hψ₀ hψ1 hX01 heps hΛ hη hsv1
      (hsvU.trans hU4) hinit' hsolF.1 hsolF.2
    have hsinc : 0.9999 ≤ Real.sin (T'.psi0 (k + 1)) / T'.psi0 (k + 1) :=
      chain_drive_man_dressed_aux_floorCap_aux_sinc hψ₀ hψ1
    have hΦ1 : 0 ≤ (T'.zOf k 1).Φ := (hcore 1 ⟨zero_le_one, hsv1⟩).1
    have hΦsv_lo : 0.38 ≤ (T'.zOf k sv).Φ := by
      have h := (hcoast sv ⟨hsv1, le_rfl⟩).1
      generalize hA : Real.sin (T'.psi0 (k + 1)) / T'.psi0 (k + 1) = A at h hsinc
      rw [mul_assoc] at h
      have hprod : 0.9985 * (0.9999 * 0.39) ≤ 0.9985 * (A * (sv - 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsinc (show (0.39 : ℝ) ≤ sv - 1 by linarith [hsv139]) (by norm_num)
          (by linarith [hsinc])) (by norm_num : (0 : ℝ) ≤ 0.9985)
      linarith [hprod, hΦ1, h]
    have hηsv : |d.η sv (T'.zOf k sv).C| ≤ 0.00232 := by
      unfold ReducedSystem.Dressing.η
      rw [hCsv]
      have h1 : |d.Λ sv * (T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)))| ≤ 0.00032 * 1 := by
        rw [abs_mul, abs_of_pos hmpos]; exact mul_le_mul (hΛ sv) hm1 hmpos.le
            (by norm_num : (0 : ℝ) ≤ 0.00032)
      exact (abs_add_le _ _).trans (by linarith [hη sv])
    have hΦsv_pos : 0 < (R.x R.sv).Φ + d.η R.sv (R.x R.sv).C := by
      rw [hRx, hRsv]; have := neg_abs_le (d.η sv (T'.zOf k sv).C); linarith
    obtain ⟨hsvI, hσI⟩ := dressed_cert hlw k hk hbox d hd1 hbig hsmall R hΦsv_pos
    rw [hRsv] at hsvI; rw [hRx, hRsv, ← hσeq] at hσI
    have hΦsv : 1.39 ≤ (T'.zOf k sv).Φ ∧ (T'.zOf k sv).Φ ≤ 1.42 := by
      have hdef : σv = ((T'.zOf k sv).Φ + d.η sv (T'.zOf k sv).C) * Real.tan (T'.psi0 (k + 1)) /
          T'.psi0 (k + 1) := by
        cas
      have hq : ((T'.zOf k sv).Φ + d.η sv (T'.zOf k sv).C) =
          σv * (T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1))) := by
        rw [hdef]; field_simp
      have hab := abs_le.mp hηsv
      generalize hM : T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) = m at hq hm0 hm1
      generalize hE : d.η sv (T'.zOf k sv).C = e at hq hab
      have hlo : 1.3965 * 0.9999 ≤ σv * m :=
        mul_le_mul hσI.1 hm0 (by norm_num) (by linarith [hσI.1])
      have hhi : σv * m ≤ 1.4112 * 1 := mul_le_mul hσI.2 hm1 (by linarith) (by norm_num)
      constructor <;> linarith [hlo, hhi, hab.1, hab.2, hq]
    have hσ0 : 0 ≤ σv := by linarith [hσI.1]
    have hpost : ∀ s ∈ Icc sv (T'.slow k U), (T'.zOf k sv).C ≤ (T'.zOf k s).C ∧
        (T'.zOf k sv).Φ ≤ (T'.zOf k s).Φ ∧
        (T'.zOf k s).C ≤ (T'.zOf k sv).C + ((T'.zOf k sv).Φ + 0.0043) * (s - sv) +
          0.6765 * (s - sv) ^ 2 := by
      rcases eq_or_lt_of_le hsvU with heq | hlt
      · intro s hs
        have : s = sv := le_antisymm (heq ▸ hs.2) hs.1
        subst this
        refine ⟨le_rfl, le_rfl, ?_⟩
        simp only [sub_self, mul_zero, zero_pow two_ne_zero, add_zero, le_refl]
      · have hyc : ContinuousOn (T'.zOf k) (Icc sv (T'.slow k U)) := hsol.1.mono
            (Icc_subset_Icc_left hpos.le)
        have hyd : ∀ s ∈ Ioo sv (T'.slow k U), HasDerivAt (T'.zOf k)
            (ReducedSystem.dressedRsField (T'.psi0 (k + 1)) d s
              (ReducedSystem.flatRealizedControl (T'.psi0 (k + 1)) σv c.D sv (fun s' ↦
                T'.childC k (T'.ofSlow k s')) s)
              (T'.zOf k s)) s := by
          intro s hs
          have h := hsol.2 s ⟨hpos.trans hs.1, hs.2⟩
          have e := hreal s ⟨(hpos.trans hs.1).le, hs.2.le⟩
          simp only at h
          rwa [e] at h
        have hmon := dressed_post_monotone (T'.psi0 (k + 1)) σv c.D sv (T'.slow k U) hψ₀ hψhalf
            hσ0 d heps hΛ hη
          (T'.zOf k sv) (by rw [hCsv]; exact hmpos) (by rw [hCsv]; exact hm1) (by linarith [hΦsv.1])
            (T'.zOf k) rfl hyc
          (fun s' ↦ T'.childC k (T'.ofSlow k s')) (fun _ _ ↦ rfl) hyd
        have hfloor : ∀ s ∈ Icc sv (T'.slow k U), T'.psi0 (k + 1) / Real.tan (T'.psi0 (k + 1)) ≤
            (T'.zOf k s).C :=
          fun s hs ↦ hCsv ▸ (hmon s hs).1
        have hcap7 : ∀ s ∈ Icc sv (T'.slow k U), |(T'.zOf k s).C| ≤ 7 := by
          intro s hs
          have hu : T'.ofSlow k s ∈ Icc (T'.manStart (k + 1)) U := by
            constructor
            · unfold TowerData.ofSlow; exact le_add_of_nonneg_right
                  (div_nonneg (hpos.le.trans hs.1) hϖ.le)
            · have := hsof U
              calc T'.ofSlow k s ≤ T'.ofSlow k (T'.slow k U) := by
                    unfold TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hs.2 hϖ.le]
                _ = U := this
          have := hcapU _ hu
          rwa [hCu, show T'.slow k (T'.ofSlow k s) = s from by
            rw [hslow]; unfold TowerData.ofSlow; field_simp [hϖ.ne']; ring] at this
        have hcapL := dressed_post_cap (T'.psi0 (k + 1)) σv c.D sv (T'.slow k U) hψ₀ hψ01
            ⟨hσ0, hσI.2⟩ hD hpos hlt d
          heps hΛ hη (T'.zOf k) hyc (fun s' ↦ T'.childC k (T'.ofSlow k s')) (fun _ _ ↦ rfl)
            hyd hfloor hcap7
        exact fun s hs ↦ ⟨(hmon s hs).1, (hmon s hs).2, (hcapL s hs).2⟩
    have hlen : T'.slow k U - sv ≤ 1.921 := hlenU sv ⟨hpos, hb1, hb2⟩ hsvI.1
    refine ⟨fun u hu hex ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · obtain ⟨s', hs', hβ⟩ := hex
      have hs'sv : sv ≤ s' := by
        by_contra hlt
        have := hb1 s' ⟨hs'.1, lt_of_not_ge hlt⟩
        linarith
      have hsvs : sv ≤ T'.slow k u := hs'sv.trans hs'.2
      obtain ⟨h1, h2, -⟩ := hpost _ ⟨hsvs, (hsu u hu).2⟩
      rw [hCu u]
      exact ⟨hCsv ▸ h1, by linarith [h2, hΦsv.1]⟩
    · rw [hCu u]
      rcases le_or_gt (T'.slow k u) sv with hle | hgt
      · obtain ⟨-, -, hlo, hhi⟩ := henv _ ⟨(hsu u hu).1, hle⟩
        rw [abs_le]
        have ht2 : T'.slow k u ^ 2 ≤ 1.9087 ^ 2 :=
          pow_le_pow_left₀ (hsu u hu).1 (hle.trans hsvI.2) 2
        constructor <;> linarith [(hsu u hu).1, hle, hsvI.2, hX01.1, hX1, hlo, hhi, ht2]
      · obtain ⟨h1, -, h3⟩ := hpost _ ⟨hgt.le, (hsu u hu).2⟩
        have hd0 : 0 ≤ T'.slow k u - sv := by linarith
        have hd1 : T'.slow k u - sv ≤ 1.921 := by linarith [(hsu u hu).2]
        rw [hCsv] at h1 h3
        rw [abs_le]
        constructor
        · linarith [hmpos]
        · have hp1 : ((T'.zOf k sv).Φ + 0.0043) * (T'.slow k u - sv) ≤ 1.4243 * 1.921 :=
            mul_le_mul (by linarith [hΦsv.2]) hd1 hd0 (by norm_num)
          have hp2 : (T'.slow k u - sv) ^ 2 ≤ 1.921 ^ 2 := pow_le_pow_left₀ hd0 hd1 2
          linarith [hm1, hp1, hp2, h3]
    · rw [hCu u]
      rcases le_or_gt (T'.slow k u) sv with hle | hgt
      · obtain ⟨-, -, hlo, -⟩ := henv _ ⟨(hsu u hu).1, hle⟩
        linarith [(hsu u hu).1, hle, hsvI.2, hX01.1, hlo]
      · obtain ⟨h1, -, -⟩ := hpost _ ⟨hgt.le, (hsu u hu).2⟩
        rw [hCsv] at h1; linarith [hmpos]

end Tower
end BoussinesqBlowup
