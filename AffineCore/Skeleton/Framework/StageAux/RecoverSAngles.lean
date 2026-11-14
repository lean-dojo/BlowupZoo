/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Flow
import AffineCore.Framework.ODE.Hitting
import AffineCore.Skeleton.Framework.StageAux.Angles
import AffineCore.Skeleton.Framework.StageAux.RecoverS

import AffineCore.Skeleton.Framework.StageAux.WedgePlanting
public import AffineCore.Skeleton.Framework.StageAux.SteerBoxesState
import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.InstanceFacts
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore

/-!
# Recovering the angle boxes of the steer

Recovery of the tilt boxes of the steer of a later stage. The horizontal component of the newest
covector is prescribed by `Zsteer`, so it is at most `|z1| + lam chi1 H2`, and the tilt of the
newest layer stays below `arcsin ((Φ₁ + l H2) / q)` while its covector is longer than `q chi1`
(`abs_tiltTop_le_steer`). The wedge product of the two newest covectors is conserved during the
steer (`wedge_steer_eq_planting`), which pins the relative tilt `vartheta` between two arcsines
(`vartheta_steer_window`). The tilt of the layer below follows as the difference
(`phiPrev_lower_recoverS_of`, `phiPrev_upper_recoverS_of`), and `phiTop_recoverS_of`,
`varthetaTop_recoverS_of` give the recovered bands from the protocol inputs.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverSAngles

open Readings BoxesGeneric SteerAlong Protocol Protocol.StageSetup

/-- For `eta ∈ [0, 1]` and `|eta2| ≤ H2`, the prescribed horizontal covector satisfies
`|Zsteer| ≤ |z1| + lam chi1 H2`. -/
private theorem abs_Zsteer_le {pr : SteerProfiles} {H2 : ℝ} (hη0 : ∀ y : ℝ, 0 ≤ pr.eta y)
    (hη1 : ∀ y : ℝ, pr.eta y ≤ 1) (hη2 : ∀ y : ℝ, |pr.eta2 y| ≤ H2) (c : StageClock)
    {F : StageFrozen} (hl : 0 ≤ F.lam) (hχ : 0 ≤ F.chi1) (t : ℝ) :
    |StageField.Zsteer pr c F t| ≤ |F.z1| + F.lam * F.chi1 * H2 := by
  unfold StageField.Zsteer
  set a := pr.eta (c.Gam * (t - F.t1))
  set b := pr.eta2 (c.Lam * (c.Gam * (t - F.t1) - 1))
  have ha0 : 0 ≤ 1 - a := by linarith [hη1 (c.Gam * (t - F.t1))]
  have ha1 : 1 - a ≤ 1 := by linarith [hη0 (c.Gam * (t - F.t1))]
  have h1 : |F.z1 * (1 - a)| ≤ |F.z1| := by
    rw [abs_mul, abs_of_nonneg ha0]
    exact mul_le_of_le_one_right (abs_nonneg _) ha1
  have h2 : |F.lam * F.chi1 * b| ≤ F.lam * F.chi1 * H2 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hl hχ)]
    exact mul_le_mul_of_nonneg_left (hη2 _) (mul_nonneg hl hχ)
  calc |F.z1 * (1 - a) - F.lam * F.chi1 * b|
      ≤ |F.z1 * (1 - a)| + |F.lam * F.chi1 * b| := abs_sub _ _
    _ ≤ |F.z1| + F.lam * F.chi1 * H2 := add_le_add h1 h2

/-- The tilt of the newest layer in the angle chart is `tiltTop`. -/
private theorem tiltIdx_last_eq {m : ℕ} (P : Planting (m + 1)) (y : StageState (m + 1)) :
    tiltIdx P y (Fin.last m) = tiltTop P y := rfl

/-- The tilt of the layer below the newest in the angle chart is `tiltPrev`. -/
private theorem tiltIdx_prev_eq {m : ℕ} (hm : 1 ≤ m) (P : Planting (m + 1))
    (y : StageState (m + 1)) :
    tiltIdx P y (prevIdx m) = tiltPrev hm P y := rfl

/-- The tilt of the layer below the newest is the newest tilt minus the relative tilt. -/
private theorem tiltIdx_prev_eq_sub {m : ℕ} (hm : 1 ≤ m) (P : Planting (m + 1))
    (y : StageState (m + 1)) :
    tiltIdx P y (prevIdx m) = tiltIdx P y (Fin.last m) - varthetaIdx P y (Fin.last m) := by
  rw [SteerBoxesState.varthetaIdx_last_eq hm, tiltIdx_last_eq, tiltIdx_prev_eq hm]
  unfold relTiltTop
  ring

/-- If the newest covector is longer than `χlo` and its horizontal component at most `Zb`, its tilt
is at most `arcsin (Zb / χlo)`. -/
private theorem abs_tiltTop_le_arcsin {m : ℕ} (P : Planting (m + 1)) (y : StageState (m + 1))
    {Zb χlo : ℝ} (hχlo : 0 < χlo) (hχ : χlo ≤ ‖zeta P y (Fin.last m)‖)
    (hZ : |zeta P y (Fin.last m) 0| ≤ Zb) :
    |tiltTop P y| ≤ Real.arcsin (Zb / χlo) := by
  have hsin : Real.sin (tiltTop P y) = zeta P y (Fin.last m) 0 / ‖zeta P y (Fin.last m)‖ :=
    WedgePlanting.sin_tilt_eq P y (Fin.last m)
  have h1 := RecoverS.abs_sin_le_of_design hsin hZ hχlo hχ
  exact RecoverS.abs_le_arcsin_of_abs_sin_le
    ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩ h1

/-- From the wedge value `w = ‖ζ_top‖ sin vartheta ‖ζ_prev‖`,
`sin vartheta = w / (‖ζ_top‖ ‖ζ_prev‖)`. -/
theorem sin_relTiltTop_eq_of_wedge {m : ℕ} (hm : 1 ≤ m) (P : Planting (m + 1))
    (y : StageState (m + 1)) {w : ℝ}
    (hχ : 0 < ‖zeta P y (Fin.last m)‖) (hp : 0 < ‖zeta P y ⟨m - 1, by omega⟩‖)
    (hw : ‖zeta P y (Fin.last m)‖ * Real.sin (relTiltTop hm P y) *
      ‖zeta P y ⟨m - 1, by omega⟩‖ = w) :
    Real.sin (relTiltTop hm P y) =
      w / (‖zeta P y (Fin.last m)‖ * ‖zeta P y ⟨m - 1, by omega⟩‖) := by
  rw [← hw]
  field_simp

/-- Along a steer run with kick `l`, if the newest covector stays longer than `q chi1`, its tilt
stays below `arcsin ((Φ₁ + l H2) / q)`. -/
private theorem abs_tiltTop_le_steer {m : ℕ} {pr : SteerProfiles} {th : StageField.Thresholds}
    {S : Protocol.StageSetup m} (hpr : Regularity.ProfileFacts pr)
    (hη0 : ∀ y : ℝ, 0 ≤ pr.eta y) (hη1 : ∀ y : ℝ, pr.eta y ≤ 1)
    (hηone : ∀ y : ℝ, 1 ≤ y → pr.eta y = 1) {H2 : ℝ} (hη2 : ∀ y : ℝ, |pr.eta2 y| ≤ H2)
    (hΓ : 0 < S.inp.Gam) (hΛ : 0 ≤ S.inp.Lam) (hz2 : 0 ≤ th.z2Lo) (hbl : S.inp.blendLen = 1)
    {l c : ℝ} (hl : 0 ≤ l) {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) (S.t1 pr th) c x)
    (h0 : x (S.t1 pr th) = S.preSteer pr th (S.t1 pr th))
    {Φ₁ q : ℝ} (hq : 0 < q) (hχ₁ : 0 < S.chi1 pr th)
    (hΦ₁ : |tiltTop S.P (S.preSteer pr th (S.t1 pr th))| ≤ Φ₁)
    (hχ : ∀ t ∈ Icc (S.t1 pr th) c, q * S.chi1 pr th ≤ ‖zeta S.P (x t) (Fin.last m)‖) :
    ∀ t ∈ Icc (S.t1 pr th) c, |tiltTop S.P (x t)| ≤ Real.arcsin ((Φ₁ + l * H2) / q) := by
  have hω : ∀ t ∈ Ioo (S.t1 pr th) c, StageField.omega1 pr S.clock (S.frozenAt pr th l) t = 0 := by
    intro t ht
    refine omega1_eq_zero_steer hηone (c := S.clock) hΓ ?_
    change S.ta pr th + 1 / S.inp.Gam ≤ t
    have h1 : S.t1 pr th = S.ta pr th + S.inp.blendLen / S.inp.Gam := rfl
    rw [hbl] at h1
    linarith [ht.1]
  have hZ := zeta1_eq_Zsteer hpr hΓ.le hΛ hz2 hx h0 hω
  have hz1 : |S.z1 pr th| ≤ S.chi1 pr th * Φ₁ := by
    have h := Angles.abs_zeta_one_le_norm_mul_abs_tilt S.P (S.preSteer pr th (S.t1 pr th))
      (Fin.last m)
    exact h.trans (mul_le_mul_of_nonneg_left hΦ₁ (norm_nonneg _))
  intro t ht
  have hZt : |zeta S.P (x t) (Fin.last m) 0| ≤ S.chi1 pr th * (Φ₁ + l * H2) := by
    rw [hZ t ht]
    have h := abs_Zsteer_le hη0 hη1 hη2 S.clock (F := S.frozenAt pr th l) hl hχ₁.le t
    have e1 : (S.frozenAt pr th l).z1 = S.z1 pr th := rfl
    have e2 : (S.frozenAt pr th l).lam = l := rfl
    have e3 : (S.frozenAt pr th l).chi1 = S.chi1 pr th := rfl
    rw [e1, e2, e3] at h
    nlinarith [h, hz1]
  have h := abs_tiltTop_le_arcsin S.P (x t) (mul_pos hq hχ₁) (hχ t ht) hZt
  have e : S.chi1 pr th * (Φ₁ + l * H2) / (q * S.chi1 pr th) = (Φ₁ + l * H2) / q := by grind
  rwa [e] at h

/-- During the steer the wedge `‖ζ_top‖ sin vartheta ‖ζ_prev‖` keeps its value at the planting,
`sin sAngle ‖ζ_prev (x0)‖`. -/
private theorem wedge_steer_eq_planting {m : ℕ} (hm : 1 ≤ m) {pr : SteerProfiles}
    {th : StageField.Thresholds} {S : Protocol.StageSetup m}
    (hdet : 0 ≤ th.detLo) (hz2 : 0 ≤ th.z2Lo) (htin : S.tin ≤ S.t1 pr th)
    (hpre : ODE.SolvesOn (S.preField pr th) (S.U th) S.tin (S.t1 pr th) (S.preSteer pr th))
    {l c : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) (S.t1 pr th) c x)
    (h0 : x (S.t1 pr th) = S.preSteer pr th (S.t1 pr th))
    (hz1 : zeta S.P S.x0 ⟨m - 1, by omega⟩ 0 = 0)
    (hζtop : zeta S.P S.x0 (Fin.last m) = Mat2.unitAt S.inp.sAngle) :
    ∀ t ∈ Icc (S.t1 pr th) c,
      ‖zeta S.P (x t) (Fin.last m)‖ * Real.sin (relTiltTop hm S.P (x t)) *
          ‖zeta S.P (x t) ⟨m - 1, by omega⟩‖ =
        Real.sin S.inp.sAngle * ‖zeta S.P S.x0 ⟨m - 1, by omega⟩‖ := by
  have hUfacts : ∀ y ∈ S.U th, ∀ i : Fin (m + 1), m - 1 ≤ i.val →
      Mat2.det (y.M i) ≠ 0 ∧ 0 < zeta S.P y i 1 := by
    intro y hy i hi
    obtain ⟨h1, -, h3⟩ := hy i
    exact ⟨(hdet.trans_lt h1).ne', hz2.trans_lt (h3 (by omega))⟩
  have hlast : m - 1 ≤ (Fin.last m).val := by simp
  have hpre' : ODE.SolvesOn (StageField.fieldWith pr.eta S.P
      (StageField.control pr S.P S.clock (S.frozenWith pr th 0 0 0))) (S.U th) S.tin (S.t1 pr th)
      (S.preSteer pr th) := hpre
  have hx0' : S.preSteer pr th S.tin = S.x0 := ODE.flow_self
  have h1 := WedgePlanting.wedge_eq_planting_of_solvesOn hpre' ⟨m - 1, by omega⟩ (Fin.last m)
    (by simp; omega)
    (fun t ht ↦ (hUfacts _ (hpre.mem t ht) _ le_rfl).1)
    (fun t ht ↦ (hUfacts _ (hpre.mem t ht) _ hlast).1)
    (fun t ht ↦ (hUfacts _ (hpre.mem t ht) _ le_rfl).2)
    (fun t ht ↦ (hUfacts _ (hpre.mem t ht) _ hlast).2)
    (by rw [hx0']; exact hz1) (by rw [hx0']; exact hζtop)
  have hx' : ODE.SolvesOn (StageField.fieldWith pr.eta S.P
      (StageField.control pr S.P S.clock (S.frozenAt pr th l))) (S.U th) (S.t1 pr th) c x := hx
  have h2 := WedgePlanting.kappa_mul_norm_const hx' ⟨m - 1, by omega⟩ (Fin.last m)
    (by simp; omega)
    (fun t ht ↦ (hUfacts _ (hx.mem t ht) _ le_rfl).1)
    (fun t ht ↦ (hUfacts _ (hx.mem t ht) _ hlast).1)
    (fun t ht ↦ (hUfacts _ (hx.mem t ht) _ le_rfl).2)
    (fun t ht ↦ (hUfacts _ (hx.mem t ht) _ hlast).2)
  intro t ht
  have h1' := h1 (S.t1 pr th) ⟨htin, le_rfl⟩
  rw [hx0'] at h1'
  have h2' := h2 t ht
  rw [h0] at h2'
  change ‖zeta S.P (x t) (Fin.last m)‖ *
      Real.sin (Real.arcsin (ehat S.P (x t) (Fin.last m) 0) -
        Real.arcsin (ehat S.P (x t) ⟨m - 1, by omega⟩ 0)) *
      ‖zeta S.P (x t) ⟨m - 1, by omega⟩‖ = _
  rw [h2', h1']

/-- During the steer, `sin vartheta = sin sAngle e^{-(Δ rho_prev)} / ‖ζ_top‖`. -/
private theorem sin_vartheta_steer_eq {m : ℕ} (hm : 1 ≤ m) {pr : SteerProfiles}
    {th : StageField.Thresholds} {S : Protocol.StageSetup m}
    (hdet : 0 ≤ th.detLo) (hlen : 0 ≤ th.lenLo) (hz2 : 0 ≤ th.z2Lo) (htin : S.tin ≤ S.t1 pr th)
    (hpre : ODE.SolvesOn (S.preField pr th) (S.U th) S.tin (S.t1 pr th) (S.preSteer pr th))
    {l c : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) (S.t1 pr th) c x)
    (h0 : x (S.t1 pr th) = S.preSteer pr th (S.t1 pr th))
    (hz1 : zeta S.P S.x0 ⟨m - 1, by omega⟩ 0 = 0)
    (hζtop : zeta S.P S.x0 (Fin.last m) = Mat2.unitAt S.inp.sAngle)
    (hp0 : 0 < ‖zeta S.P S.x0 ⟨m - 1, by omega⟩‖) :
    ∀ t ∈ Icc (S.t1 pr th) c,
      Real.sin (relTiltTop hm S.P (x t)) =
        Real.sin S.inp.sAngle *
            Real.exp (-(rho S.P (x t) ⟨m - 1, by omega⟩ - rho S.P S.x0 ⟨m - 1, by omega⟩)) /
          ‖zeta S.P (x t) (Fin.last m)‖ := by
  intro t ht
  have hw := wedge_steer_eq_planting hm hdet hz2 htin hpre hx h0 hz1 hζtop t ht
  have hlenpos : ∀ i : Fin (m + 1), 0 < ‖zeta S.P (x t) i‖ := fun i ↦
    hlen.trans_lt ((hx.mem t ht) i).2.1
  have hχ := hlenpos (Fin.last m)
  have hp := hlenpos ⟨m - 1, by omega⟩
  rw [sin_relTiltTop_eq_of_wedge hm S.P (x t) hχ hp hw]
  unfold rho
  rw [neg_sub, Real.exp_sub, Real.exp_log hp0, Real.exp_log hp]
  field_simp

/-- During the steer, with `|Δ rho_prev| ≤ A` and `χlo ≤ ‖ζ_top‖ ≤ χhi`, the relative tilt lies
between `arcsin (sin sAngle e^{-A} / χhi)` and `arcsin (sin sAngle e^A / χlo)`. -/
private theorem vartheta_steer_window {m : ℕ} (hm : 1 ≤ m) {pr : SteerProfiles}
    {th : StageField.Thresholds} {S : Protocol.StageSetup m}
    (hdet : 0 ≤ th.detLo) (hlen : 0 ≤ th.lenLo) (hz2 : 0 ≤ th.z2Lo) (htin : S.tin ≤ S.t1 pr th)
    (hpre : ODE.SolvesOn (S.preField pr th) (S.U th) S.tin (S.t1 pr th) (S.preSteer pr th))
    {l c : ℝ} {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) (S.t1 pr th) c x)
    (h0 : x (S.t1 pr th) = S.preSteer pr th (S.t1 pr th))
    (hz1 : zeta S.P S.x0 ⟨m - 1, by omega⟩ 0 = 0)
    (hζtop : zeta S.P S.x0 (Fin.last m) = Mat2.unitAt S.inp.sAngle)
    (hp0 : 0 < ‖zeta S.P S.x0 ⟨m - 1, by omega⟩‖) (hsin : 0 ≤ Real.sin S.inp.sAngle)
    {A χlo χhi : ℝ} (hχlo : 0 < χlo)
    (hdrift : ∀ t ∈ Icc (S.t1 pr th) c,
      -A ≤ rho S.P (x t) ⟨m - 1, by omega⟩ - rho S.P S.x0 ⟨m - 1, by omega⟩ ∧
        rho S.P (x t) ⟨m - 1, by omega⟩ - rho S.P S.x0 ⟨m - 1, by omega⟩ ≤ A)
    (hχ : ∀ t ∈ Icc (S.t1 pr th) c,
      χlo ≤ ‖zeta S.P (x t) (Fin.last m)‖ ∧ ‖zeta S.P (x t) (Fin.last m)‖ ≤ χhi)
    (hrange : ∀ t ∈ Icc (S.t1 pr th) c,
      relTiltTop hm S.P (x t) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    ∀ t ∈ Icc (S.t1 pr th) c,
      Real.arcsin (Real.sin S.inp.sAngle * Real.exp (-A) / χhi) ≤ relTiltTop hm S.P (x t) ∧
        relTiltTop hm S.P (x t) ≤ Real.arcsin (Real.sin S.inp.sAngle * Real.exp A / χlo) := by
  intro t ht
  have hs := sin_vartheta_steer_eq hm hdet hlen hz2 htin hpre hx h0 hz1 hζtop hp0 t ht
  obtain ⟨hdlo, hdhi⟩ := hdrift t ht
  obtain ⟨hclo, hchi⟩ := hχ t ht
  have hχpos : 0 < ‖zeta S.P (x t) (Fin.last m)‖ := hχlo.trans_le hclo
  have hχhi : 0 < χhi := hχpos.trans_le hchi
  have hback : Real.arcsin (Real.sin (relTiltTop hm S.P (x t))) = relTiltTop hm S.P (x t) :=
    Real.arcsin_sin (hrange t ht).1 (hrange t ht).2
  constructor
  · rw [← hback]
    apply Real.arcsin_le_arcsin
    rw [hs]
    have h1 : Real.exp (-A) ≤
        Real.exp (-(rho S.P (x t) ⟨m - 1, by omega⟩ - rho S.P S.x0 ⟨m - 1, by omega⟩)) :=
      Real.exp_le_exp.2 (by linarith)
    calc Real.sin S.inp.sAngle * Real.exp (-A) / χhi
        ≤ Real.sin S.inp.sAngle *
            Real.exp (-(rho S.P (x t) ⟨m - 1, by omega⟩ - rho S.P S.x0 ⟨m - 1, by omega⟩)) /
            χhi :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hsin) hχhi.le
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hsin (Real.exp_pos _).le) hχpos hchi
  · rw [← hback]
    apply Real.arcsin_le_arcsin
    rw [hs]
    have h1 : Real.exp (-(rho S.P (x t) ⟨m - 1, by omega⟩ - rho S.P S.x0 ⟨m - 1, by omega⟩)) ≤
        Real.exp A := Real.exp_le_exp.2 (by linarith)
    calc Real.sin S.inp.sAngle *
          Real.exp (-(rho S.P (x t) ⟨m - 1, by omega⟩ - rho S.P S.x0 ⟨m - 1, by omega⟩)) /
          ‖zeta S.P (x t) (Fin.last m)‖
        ≤ Real.sin S.inp.sAngle * Real.exp A / ‖zeta S.P (x t) (Fin.last m)‖ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hsin) hχpos.le
      _ ≤ Real.sin S.inp.sAngle * Real.exp A / χlo :=
          div_le_div_of_nonneg_left (mul_nonneg hsin (Real.exp_pos _).le) hχlo hclo

/-- In the assumed steer boxes, the newest covector length over `chi1` lies in
`[chiSharpLoA, chiSharpHiA]`. -/
private theorem chiSharp_box {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (hIn : (steerBoxes c pd j).InAssumed y) :
    c.chiSharpLoA ≤ ‖zeta (setupAt pd j).P y (Fin.last j)‖ / steerChi1 pd j ∧
      ‖zeta (setupAt pd j).P y (Fin.last j)‖ / steerChi1 pd j ≤ c.chiSharpHiA :=
  bound_of_inAssumed_steer hIn (spec_chiRatioSharp_mem c pd j)

/-- In the assumed steer boxes, the newest covector length lies in `chi1` times
`[chiSharpLoA, chiSharpHiA]`. -/
private theorem chi_window_of_sharp {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (hIn : (steerBoxes c pd j).InAssumed y) (hχ₁ : 0 < steerChi1 pd j) :
    c.chiSharpLoA * steerChi1 pd j ≤ ‖zeta (setupAt pd j).P y (Fin.last j)‖ ∧
      ‖zeta (setupAt pd j).P y (Fin.last j)‖ ≤ c.chiSharpHiA * steerChi1 pd j := by
  obtain ⟨h1, h2⟩ := chiSharp_box hIn
  exact ⟨(le_div_iff₀ hχ₁).1 h1, (div_le_iff₀ hχ₁).1 h2⟩

/-- At the end of a recovered blend, the newest tilt is at most
`max (-phiTopLoR) phiTopHiR · tiltScale`. -/
private theorem phiTop_blendRecovered_abs_le {c : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)}
    (hRec : (Boxes.ofList (blendList c pd j) (blendC c pd j)).InRecovered y)
    (hs : 0 ≤ tiltScaleAt pd j) :
    |tiltIdx (setupAt pd j).P y (Fin.last j)| ≤
      max (-c.phiTopLoR) c.phiTopHiR * tiltScaleAt pd j := by
  have h := ((Boxes.ofList_inRecovered _ _ _).1 hRec).2 _ (spec_phiTopB_mem c pd j)
  change c.phiTopLoR * tiltScaleAt pd j ≤ tiltIdx (setupAt pd j).P y (Fin.last j) ∧
    tiltIdx (setupAt pd j).P y (Fin.last j) ≤ c.phiTopHiR * tiltScaleAt pd j at h
  rw [abs_le]
  constructor
  · have : -c.phiTopLoR * tiltScaleAt pd j ≤ max (-c.phiTopLoR) c.phiTopHiR * tiltScaleAt pd j :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hs
    linarith [h.1]
  · have : c.phiTopHiR * tiltScaleAt pd j ≤ max (-c.phiTopLoR) c.phiTopHiR * tiltScaleAt pd j :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hs
    linarith [h.2]

/-- After recovered growth and blend, the newest covector length `chi1` at `t1` lies in
`[chiLoR e^{-rhoTopDriftR}, chiHiR e^{rhoTopDriftR}]`. -/
private theorem chi1_window {cG : BoxesGrowth.GrowthBoxConsts} {cB : BlendBoxConsts}
    {pd : ProtocolData} {j : ℕ} (htin : (setupAt pd j).tin ≤ (setupAt pd j).thor)
    (hG : ∀ t ∈ Icc (setupAt pd j).tin (setupAt pd j).thor,
      (Boxes.ofList (BoxesGrowth.growthList cG pd j) (BoxesGrowth.growthC cG pd j)).InRecovered
        ((setupAt pd j).virtualGrowth pd.pr pd.th t))
    (hB1 : (Boxes.ofList (blendList cB pd j) (blendC cB pd j)).InRecovered
      ((setupAt pd j).preSteer pd.pr pd.th ((setupAt pd j).t1 pd.pr pd.th)))
    (hlo : 0 < cG.box.chiLoR) (hχ₁ : 0 < steerChi1 pd j) :
    cG.box.chiLoR * Real.exp (-cB.rhoTopDriftR) ≤ steerChi1 pd j ∧
      steerChi1 pd j ≤ cG.box.chiHiR * Real.exp cB.rhoTopDriftR := by
  have hta : (setupAt pd j).ta pd.pr pd.th ∈ Icc (setupAt pd j).tin (setupAt pd j).thor :=
    ODE.hitTime_mem htin
  have hrec := (BoxesGrowth.inRecovered_iff cG.box (setupAt pd j).P
    (BoxesGrowth.Frozen.ofStage cG.cap pd j) _).1 (hG _ hta)
  obtain ⟨-, -, -, -, -, hchi, -⟩ := hrec
  have hdr := ((Boxes.ofList_inRecovered _ _ _).1 hB1).2 _ (spec_rhoDriftTopB_mem cB pd j)
  change -cB.rhoTopDriftR ≤ rho (setupAt pd j).P ((setupAt pd j).preSteer pd.pr pd.th
      ((setupAt pd j).t1 pd.pr pd.th)) (Fin.last j) - rho (setupAt pd j).P (blendStart pd j)
      (Fin.last j) ∧
    rho (setupAt pd j).P ((setupAt pd j).preSteer pd.pr pd.th ((setupAt pd j).t1 pd.pr pd.th))
      (Fin.last j) - rho (setupAt pd j).P (blendStart pd j) (Fin.last j) ≤ cB.rhoTopDriftR at hdr
  change cG.box.chiLoR ≤ ‖zeta (setupAt pd j).P (blendStart pd j) (Fin.last j)‖ ∧
    ‖zeta (setupAt pd j).P (blendStart pd j) (Fin.last j)‖ ≤ cG.box.chiHiR at hchi
  have hχa_pos : 0 < ‖zeta (setupAt pd j).P (blendStart pd j) (Fin.last j)‖ :=
    hlo.trans_le hchi.1
  have hexp : Real.exp (rho (setupAt pd j).P ((setupAt pd j).preSteer pd.pr pd.th
      ((setupAt pd j).t1 pd.pr pd.th)) (Fin.last j) - rho (setupAt pd j).P (blendStart pd j)
      (Fin.last j)) = steerChi1 pd j / ‖zeta (setupAt pd j).P (blendStart pd j) (Fin.last j)‖ := by
    have hχ₁' : 0 < ‖zeta (setupAt pd j).P ((setupAt pd j).preSteer pd.pr pd.th
        ((setupAt pd j).t1 pd.pr pd.th)) (Fin.last j)‖ := hχ₁
    unfold rho
    rw [Real.exp_sub, Real.exp_log hχ₁', Real.exp_log hχa_pos]
    rfl
  have heq : steerChi1 pd j = ‖zeta (setupAt pd j).P (blendStart pd j) (Fin.last j)‖ *
      Real.exp (rho (setupAt pd j).P ((setupAt pd j).preSteer pd.pr pd.th
        ((setupAt pd j).t1 pd.pr pd.th)) (Fin.last j) -
        rho (setupAt pd j).P (blendStart pd j) (Fin.last j)) := by grind
  rw [heq]
  constructor
  · exact mul_le_mul hchi.1 (Real.exp_le_exp.2 hdr.1) (Real.exp_pos _).le hχa_pos.le
  · exact mul_le_mul hchi.2 (Real.exp_le_exp.2 hdr.2) (Real.exp_pos _).le
      (hχa_pos.le.trans hchi.2)

/-- For a later stage, the steering rate is the log gain of the next layer. -/
theorem inputs_Lam_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {j : ℕ}
    (hj : 1 ≤ j) :
    (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.Lam =
      logGain P N1 k (j + 1) := by
  change (Readout.inputs (Protocol.protocolData W.CS P N1 k) j).Lam = _
  rw [ReadoutDict.inputs_eq_scheduleOf]
  change steerRate P (j + 1) (logGain P N1 k (j + 1)) = _
  unfold steerRate
  rw [ite_eq_right (by omega)]

/-- For a later stage, `lamMax = cLam · logGain · sin tiltScale`. -/
private theorem inputs_lamMax_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {j : ℕ}
    (hj : 1 ≤ j) :
    (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.lamMax =
      P.cLam * logGain P N1 k (j + 1) *
        Real.sin (tiltScaleAt (Protocol.protocolData W.CS P N1 k) j) := by
  change (Readout.inputs (Protocol.protocolData W.CS P N1 k) j).lamMax =
    P.cLam * logGain P N1 k (j + 1) *
      Real.sin (Readout.inputs (Protocol.protocolData W.CS P N1 k) j).sAngle
  rw [ReadoutDict.inputs_eq_scheduleOf]
  change steerRange P (j + 1) (logGain P N1 k (j + 1)) ((Protocol.readout W P N1 k).sigma (j - 1))
      ((Protocol.readout W P N1 k).sigma j) =
    P.cLam * logGain P N1 k (j + 1) *
      Real.sin (stageTilt P (j + 1) (logGain P N1 k (j + 1))
        ((Protocol.readout W P N1 k).sigma (j - 1)) ((Protocol.readout W P N1 k).sigma j))
  unfold steerRange
  rw [ite_eq_right (by omega)]

/-- For a later stage, `varpi = logGain · tiltScale`. -/
theorem varpiAt_eq (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) {j : ℕ}
    (hj : 1 ≤ j) :
    varpiAt (Protocol.protocolData W.CS P N1 k) j =
      logGain P N1 k (j + 1) * tiltScaleAt (Protocol.protocolData W.CS P N1 k) j := by
  unfold varpiAt tiltScaleAt
  rw [inputs_Lam_eq W P N1 k hj]

/-- For a later stage, `lamMax H2 ≤ cLam H2 varpi`. -/
private theorem lamMax_mul_H2_le (W : LemmaSWindows) {P : DesignParams} (hP : P.Admissible) (N1 : ℝ)
    (k : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j) (hL : 0 ≤ logGain P N1 k (j + 1))
    (hs : 0 ≤ tiltScaleAt (Protocol.protocolData W.CS P N1 k) j) :
    (Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.lamMax * P.H2 ≤
      P.cLam * P.H2 * varpiAt (Protocol.protocolData W.CS P N1 k) j := by
  rw [inputs_lamMax_eq W P N1 k hj, varpiAt_eq W P N1 k hj]
  have hsin := Real.sin_le hs
  have hc : 0 ≤ P.cLam := hP.cLam_pos.le
  have hH : 0 ≤ P.H2 := zero_le_one.trans hP.one_le_H2
  calc P.cLam * logGain P N1 k (j + 1) *
          Real.sin (tiltScaleAt (Protocol.protocolData W.CS P N1 k) j) * P.H2
        = P.cLam * P.H2 * logGain P N1 k (j + 1) *
          Real.sin (tiltScaleAt (Protocol.protocolData W.CS P N1 k) j) := by ring
    _ ≤ P.cLam * P.H2 * logGain P N1 k (j + 1) *
          tiltScaleAt (Protocol.protocolData W.CS P N1 k) j :=
        mul_le_mul_of_nonneg_left hsin (by positivity)
    _ = _ := by ring

/-- A lower bound on the tilt of the layer below the newest from bounds on the newest tilt and on
the relative tilt. -/
theorem phiPrev_lower_recoverS_of {j : ℕ} (hj : 1 ≤ j) (P : Planting (j + 1))
    (y : StageState (j + 1)) {T Vhi Blo : ℝ} (hTlo : -T ≤ tiltIdx P y (Fin.last j))
    (hVhi : varthetaIdx P y (Fin.last j) ≤ Vhi) (hlo : Blo ≤ -T - Vhi) :
    Blo ≤ tiltIdx P y (prevIdx j) := by
  rw [tiltIdx_prev_eq_sub hj]
  linarith

/-- An upper bound on the tilt of the layer below the newest from bounds on the newest tilt and on
the relative tilt. -/
theorem phiPrev_upper_recoverS_of {j : ℕ} (hj : 1 ≤ j) (P : Planting (j + 1))
    (y : StageState (j + 1)) {T Vlo Bhi : ℝ} (hThi : tiltIdx P y (Fin.last j) ≤ T)
    (hVlo : Vlo ≤ varthetaIdx P y (Fin.last j)) (hhi : T - Vlo ≤ Bhi) :
    tiltIdx P y (prevIdx j) ≤ Bhi := by
  rw [tiltIdx_prev_eq_sub hj]
  linarith

/-- Recovery of the newest tilt box during the steer, from the protocol inputs and the blend
boxes. -/
theorem phiTop_recoverS_of (W : LemmaSWindows) {P : DesignParams} (hP : P.Admissible) (N1 : ℝ)
    (k : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (B : ℝ) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := setupAt pd j
    0 < Sset.inp.Gam → 0 ≤ logGain P N1 k (j + 1) → 0 < tiltScaleAt pd j → 0 < cS.chiSharpLoA →
    Real.arcsin ((max (-cB.phiTopLoR) cB.phiTopHiR * tiltScaleAt pd j +
        P.cLam * P.H2 * varpiAt pd j) / cS.chiSharpLoA) ≤ B →
    Sset.tin ≤ Sset.thor →
    ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) Sset.tin (Sset.t1 pd.pr pd.th)
      (Sset.preSteer pd.pr pd.th) →
    (Boxes.ofList (blendList cB pd j) (blendC cB pd j)).InRecovered
      (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th)) →
    ∀ l ∈ Icc 0 Sset.inp.lamMax, ∀ c : ℝ, ∀ x : ℝ → StageState (j + 1),
      ODE.SolvesOn (Sset.fieldAt pd.pr pd.th l) (Sset.U pd.th) (Sset.t1 pd.pr pd.th) c x →
      x (Sset.t1 pd.pr pd.th) = Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.t1 pd.pr pd.th) c, (steerBoxes cS pd j).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.t1 pd.pr pd.th) c, |tiltIdx Sset.P (x t) (Fin.last j)| ≤ B := by
  intro pd Sset hΓ hL hs hq hbud htin hpre hB1 l hl c x hx h0 hA t ht
  have hth : pd.th.Nonneg := Protocol.thresholdsOfRecord_nonneg
  have hlenLo := hth.len
  have hz2 := hth.z2
  have hbl : Sset.inp.blendLen = 1 := ReadoutDict.inputs_blendLen W P N1 k j
  have ht1 : Sset.tin ≤ Sset.t1 pd.pr pd.th := by
    have hta : Sset.ta pd.pr pd.th ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htin
    have h1 : Sset.t1 pd.pr pd.th = Sset.ta pd.pr pd.th + Sset.inp.blendLen / Sset.inp.Gam := rfl
    rw [h1, hbl]
    have : 0 ≤ 1 / Sset.inp.Gam := by positivity
    linarith [hta.1]
  have hχ₁ : 0 < steerChi1 pd j :=
    hlenLo.trans_lt ((hpre.mem _ ⟨ht1, le_rfl⟩) (Fin.last j)).2.1
  have hΛ : 0 ≤ Sset.inp.Lam := by
    have : Sset.inp.Lam = logGain P N1 k (j + 1) := inputs_Lam_eq W P N1 k hj
    rw [this]; exact hL
  have hpr : Regularity.ProfileFacts pd.pr := Protocol.profileFacts_of_admissible hP
  have hχ : ∀ s ∈ Icc (Sset.t1 pd.pr pd.th) c,
      cS.chiSharpLoA * Sset.chi1 pd.pr pd.th ≤ ‖zeta Sset.P (x s) (Fin.last j)‖ :=
    fun s hs ↦ (chi_window_of_sharp (hA s hs) hχ₁).1
  have hΦ₁ := phiTop_blendRecovered_abs_le hB1 hs.le
  have hmain := abs_tiltTop_le_steer (S := Sset) hpr (fun y ↦
      (RecoverGParentCore.eta_mem_unit hP y).1)
    (fun y ↦ (RecoverGParentCore.eta_mem_unit hP y).2) hP.eta_one (H2 := P.H2) hP.eta2_bound hΓ hΛ
      hz2 hbl hl.1 hx
    h0 hq hχ₁ hΦ₁ hχ t ht
  rw [tiltIdx_last_eq]
  refine hmain.trans ((Real.arcsin_le_arcsin ?_).trans hbud)
  have hlam : l * P.H2 ≤ P.cLam * P.H2 * varpiAt pd j :=
    (mul_le_mul_of_nonneg_right hl.2 (zero_le_one.trans hP.one_le_H2)).trans
      (lamMax_mul_H2_le W hP N1 k hj hL hs.le)
  exact div_le_div_of_nonneg_right (by linarith) hq.le

/-- Recovery of the relative tilt box of the newest layer during the steer, from the conserved
wedge. -/
theorem varthetaTop_recoverS_of (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {j : ℕ} (hj : 1 ≤ j) (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (cS : SteerBoxConsts) (Blo Bhi : ℝ) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := setupAt pd j
    0 < Sset.inp.Gam → 0 < tiltScaleAt pd j → tiltScaleAt pd j ≤ Real.pi → 0 < cS.chiSharpLoA →
    0 < cG.box.chiLoR →
    -(Real.pi / 2) ≤ cS.vthTopLoA * tiltScaleAt pd j →
    cS.vthTopHiA * tiltScaleAt pd j ≤ Real.pi / 2 →
    Blo ≤ Real.arcsin (Real.sin (tiltScaleAt pd j) * Real.exp (-cS.carried.rhoDriftPrevA) /
      (cS.chiSharpHiA * (cG.box.chiHiR * Real.exp cB.rhoTopDriftR))) →
    Real.arcsin (Real.sin (tiltScaleAt pd j) * Real.exp cS.carried.rhoDriftPrevA /
      (cS.chiSharpLoA * (cG.box.chiLoR * Real.exp (-cB.rhoTopDriftR)))) ≤ Bhi →
    zeta Sset.P Sset.x0 (prevIdx j) 0 = 0 →
    zeta Sset.P Sset.x0 (Fin.last j) = Mat2.unitAt Sset.inp.sAngle →
    0 < ‖zeta Sset.P Sset.x0 (prevIdx j)‖ →
    Sset.tin ≤ Sset.thor →
    (∀ t ∈ Icc Sset.tin Sset.thor,
      (Boxes.ofList (BoxesGrowth.growthList cG pd j) (BoxesGrowth.growthC cG pd j)).InRecovered
        (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) Sset.tin (Sset.t1 pd.pr pd.th)
      (Sset.preSteer pd.pr pd.th) →
    (Boxes.ofList (blendList cB pd j) (blendC cB pd j)).InRecovered
      (Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th)) →
    ∀ l c : ℝ, ∀ x : ℝ → StageState (j + 1),
      ODE.SolvesOn (Sset.fieldAt pd.pr pd.th l) (Sset.U pd.th) (Sset.t1 pd.pr pd.th) c x →
      x (Sset.t1 pd.pr pd.th) = Sset.preSteer pd.pr pd.th (Sset.t1 pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.t1 pd.pr pd.th) c, (steerBoxes cS pd j).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.t1 pd.pr pd.th) c,
        Blo ≤ varthetaIdx Sset.P (x t) (Fin.last j) ∧
          varthetaIdx Sset.P (x t) (Fin.last j) ≤ Bhi := by
  intro pd Sset hΓ hs hsπ hq hlo hvlo hvhi hBlo hBhi hz1 hζtop hp0 htin hG hpre hB1 l c x hx h0 hA
    t ht
  have hth : pd.th.Nonneg := Protocol.thresholdsOfRecord_nonneg
  have hdetLo := hth.det
  have hlenLo := hth.len
  have hz2 := hth.z2
  have hbl : Sset.inp.blendLen = 1 := ReadoutDict.inputs_blendLen W P N1 k j
  have ht1 : Sset.tin ≤ Sset.t1 pd.pr pd.th := by
    have hta : Sset.ta pd.pr pd.th ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htin
    have h1 : Sset.t1 pd.pr pd.th = Sset.ta pd.pr pd.th + Sset.inp.blendLen / Sset.inp.Gam := rfl
    rw [h1, hbl]
    have : 0 ≤ 1 / Sset.inp.Gam := by positivity
    linarith [hta.1]
  have hχ₁ : 0 < steerChi1 pd j :=
    hlenLo.trans_lt ((hpre.mem _ ⟨ht1, le_rfl⟩) (Fin.last j)).2.1
  obtain ⟨hχ₁lo, hχ₁hi⟩ := chi1_window htin hG hB1 hlo hχ₁
  have hsin : 0 ≤ Real.sin Sset.inp.sAngle := Real.sin_nonneg_of_nonneg_of_le_pi hs.le hsπ
  have hχlo_pos : 0 < cS.chiSharpLoA * (cG.box.chiLoR * Real.exp (-cB.rhoTopDriftR)) := by
    positivity
  have hχ : ∀ s ∈ Icc (Sset.t1 pd.pr pd.th) c,
      cS.chiSharpLoA * (cG.box.chiLoR * Real.exp (-cB.rhoTopDriftR)) ≤
          ‖zeta Sset.P (x s) (Fin.last j)‖ ∧
        ‖zeta Sset.P (x s) (Fin.last j)‖ ≤
          cS.chiSharpHiA * (cG.box.chiHiR * Real.exp cB.rhoTopDriftR) := by
    intro s hs'
    obtain ⟨h1, h2⟩ := chi_window_of_sharp (hA s hs') hχ₁
    have hpos : 0 < ‖zeta Sset.P (x s) (Fin.last j)‖ := (mul_pos hq hχ₁).trans_le h1
    have hqhi : 0 ≤ cS.chiSharpHiA := by
      by_contra hneg
      rw [not_le] at hneg
      have : cS.chiSharpHiA * steerChi1 pd j < 0 := mul_neg_of_neg_of_pos hneg hχ₁
      linarith
    exact ⟨(mul_le_mul_of_nonneg_left hχ₁lo hq.le).trans h1,
      h2.trans (mul_le_mul_of_nonneg_left hχ₁hi hqhi)⟩
  have hdrift : ∀ s ∈ Icc (Sset.t1 pd.pr pd.th) c,
      -cS.carried.rhoDriftPrevA ≤
          rho Sset.P (x s) ⟨j - 1, by omega⟩ - rho Sset.P Sset.x0 ⟨j - 1, by omega⟩ ∧
        rho Sset.P (x s) ⟨j - 1, by omega⟩ - rho Sset.P Sset.x0 ⟨j - 1, by omega⟩ ≤
          cS.carried.rhoDriftPrevA :=
    fun s hs' ↦ SteerBoxesState.rhoDrift_box (hA s hs')
  have hrange : ∀ s ∈ Icc (Sset.t1 pd.pr pd.th) c,
      relTiltTop hj Sset.P (x s) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro s hs'
    obtain ⟨h1, h2⟩ := SteerBoxesState.vartheta_box hj (hA s hs')
    exact ⟨hvlo.trans h1, h2.trans hvhi⟩
  have hw := vartheta_steer_window hj hdetLo hlenLo hz2 ht1 hpre hx h0 hz1 hζtop hp0 hsin hχlo_pos
    hdrift hχ hrange t ht
  rw [SteerBoxesState.varthetaIdx_last_eq hj]
  exact ⟨hBlo.trans hw.1, hw.2.trans hBhi⟩

end RecoverSAngles
end StageAux
end Skeleton
end AffineCore
