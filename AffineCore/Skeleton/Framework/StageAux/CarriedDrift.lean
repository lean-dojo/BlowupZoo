/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict

import AffineCore.Framework.ODE.Along
import AffineCore.Framework.ODE.HittingWindow
import AffineCore.Skeleton.Framework.StageAux.RecoverG
public import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import AffineCore.Skeleton.Framework.StageAux.OldStrainState
import AffineCore.Skeleton.Framework.StageAux.OldStrainBlend
public import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import AffineCore.Skeleton.Framework.StageAux.RecoverBPampBoxes

/-!
# Drift of the carried quantities of the older layers

Tools for the carried boxes, the boxes of the layers below the newest two, which only drift during a
stage. The angle `thetaIdx p i` between two consecutive layers changes at a logarithmic rate given
by the difference of their strain sums `SigmaIdx` (`c3_SigmaIdx_sub_window`), so it stays within
exponential factors of its starting value (`c3_thetaIdx_window_of_solvesOn`,
`c3_vthOld_window_gen`), and it is antitone when the vorticities below are nonnegative
(`c3_vartheta_antitone`). The relative tilt of the lowest layer is constant. The vorticity of a
layer drifts at most `Acap φcap` per unit time (`c3_Omega_drift`) and the gradient ratio moves with
`ρ` and `log Pamp` (`c3_ampRatio_window`).
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore.Skeleton.StageAux.CarriedDrift

open RecoverG RecoverG.Scalar BoxesGeneric BoxesGrowth OldStrainState OldStrainBlend Protocol
    Protocol.StageSetup

/-- Exponential window from a bound on a logarithmic derivative: if `log ϑ` has derivative in
`[-r, r']` on `(a, b)`, then `ϑ a e^{-r (t - a)} ≤ ϑ t ≤ ϑ a e^{r' (t - a)}` on `[a, b]`. -/
private theorem c3_exp_window {ϑ ℓ : ℝ → ℝ} {a b r r' : ℝ} (hϑ : ContinuousOn ϑ (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < ϑ t)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ Real.log (ϑ s)) (ℓ t) t)
    (hrate : ∀ t ∈ Ioo a b, -r ≤ ℓ t ∧ ℓ t ≤ r') {t : ℝ} (ht : t ∈ Icc a b) :
    ϑ a * Real.exp (-r * (t - a)) ≤ ϑ t ∧ ϑ t ≤ ϑ a * Real.exp (r' * (t - a)) :=
  ⟨ODE.mul_exp_le_of_le_deriv_log hϑ hpos hd (fun s hs ↦ (hrate s hs).1) ht,
    ODE.le_mul_exp_of_deriv_log_le hϑ hpos hd (fun s hs ↦ (hrate s hs).2) ht⟩

/-- Two-sided bound on `SigmaIdx i - SigmaIdx p` for consecutive layers `p`, `i = p + 1`, from
bounds `B` on the vorticities and `Θi`, `Θp` on the angles of the layers below: it lies between
`-(Σ B (Θi + Θp)) |θ_{p,i}|` and that bound plus `B p θ_{p,i}²`. -/
private theorem c3_SigmaIdx_sub_window {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (x : StageState m) {p i : Fin m} (hpi : i.val = p.val + 1) {B Θi Θp : Fin m → ℝ}
    (hp : 0 < Readings.zeta P x p 1) (hi : 0 < Readings.zeta P x i 1)
    (hchart : ∀ k : Fin m, k < p → 0 < Readings.zeta P x k 1)
    (hw : ∀ k : Fin m, k < i → 0 ≤ Readings.ramp eta P t k ∧ Readings.ramp eta P t k ≤ 1)
    (hΩ : ∀ k : Fin m, k < i → 0 ≤ x.Omega k ∧ x.Omega k ≤ B k)
    (hθi : ∀ k : Fin m, k < p → |thetaIdx P x k i| ≤ Θi k)
    (hθp : ∀ k : Fin m, k < p → |thetaIdx P x k p| ≤ Θp k) :
    -((∑ k : Fin m, if k < p then B k * (Θi k + Θp k) else 0) * |thetaIdx P x p i|) ≤
        Readings.SigmaIdx eta P t x i - Readings.SigmaIdx eta P t x p ∧
      Readings.SigmaIdx eta P t x i - Readings.SigmaIdx eta P t x p ≤
        (∑ k : Fin m, if k < p then B k * (Θi k + Θp k) else 0) * |thetaIdx P x p i| +
          B p * thetaIdx P x p i ^ 2 := by
  have hlt : p < i := Fin.lt_def.2 (by omega)
  rw [SigmaIdx_sub_eq_strainE1 eta P t x hlt, SigmaBetween_succ eta P t x hpi]
  have hE := abs_strainE1_le eta P t x (Wb := fun _ ↦ 1) (B := B) (Θi := Θi) (Θp := Θp) hp hi hchart
    (fun k hk ↦ by rw [abs_of_nonneg (hw k (hk.trans hlt)).1]; exact (hw k (hk.trans hlt)).2)
    (fun k hk ↦ by rw [abs_of_nonneg (hΩ k (hk.trans hlt)).1]; exact (hΩ k (hk.trans hlt)).2)
    hθi hθp
  have hsum : (∑ k : Fin m, if k < p then (1 : ℝ) * B k * (Θi k + Θp k) else 0) =
      ∑ k : Fin m, if k < p then B k * (Θi k + Θp k) else 0 := by norm_num
  rw [hsum, mul_comm] at hE
  obtain ⟨hE1, hE2⟩ := abs_le.1 hE
  have hterm0 : 0 ≤ Readings.ramp eta P t p * x.Omega p *
      inner ℝ (Mat2.perp (Readings.ehat P x p)) (Readings.ehat P x i) ^ 2 :=
    mul_nonneg (mul_nonneg (hw p hlt).1 (hΩ p hlt).1) (sq_nonneg _)
  have hterm : Readings.ramp eta P t p * x.Omega p *
      inner ℝ (Mat2.perp (Readings.ehat P x p)) (Readings.ehat P x i) ^ 2 ≤
        B p * thetaIdx P x p i ^ 2 := by
    rw [inner_perp_ehat_ehat P x p i hp hi, neg_sq]
    have hs : Real.sin (thetaIdx P x p i) ^ 2 ≤ thetaIdx P x p i ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs (thetaIdx P x p i)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    calc Readings.ramp eta P t p * x.Omega p * Real.sin (thetaIdx P x p i) ^ 2
        ≤ 1 * B p * thetaIdx P x p i ^ 2 :=
          mul_le_mul (mul_le_mul (hw p hlt).2 (hΩ p hlt).2 (hΩ p hlt).1 zero_le_one) hs
            (sq_nonneg _) (mul_nonneg zero_le_one ((hΩ p hlt).1.trans (hΩ p hlt).2))
      _ = B p * thetaIdx P x p i ^ 2 := by ring
  constructor <;> linarith

/-- Along a solution of the stage field, a positive angle `θ_{p,i}` between consecutive layers stays
between `θ(a) e^{-(K + Bp vmax)(t - a)}` and `θ(a) e^{K (t - a)}`, where `K` and `Bp` bound the
strain terms and `vmax` the angle. -/
private theorem c3_thetaIdx_window_of_solvesOn {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (p i : Fin m)
    (hpi : i.val = p.val + 1) {B Θi Θp : Fin m → ℝ} {K Bp vmax : ℝ}
    (hchart : ∀ t ∈ Icc a b, ∀ k : Fin m, k ≤ i → 0 < Readings.zeta P (x t) k 1)
    (hw : ∀ t ∈ Ioo a b, ∀ k : Fin m, k < i →
      0 ≤ Readings.ramp eta P t k ∧ Readings.ramp eta P t k ≤ 1)
    (hΩ : ∀ t ∈ Ioo a b, ∀ k : Fin m, k < i → 0 ≤ (x t).Omega k ∧ (x t).Omega k ≤ B k)
    (hθi : ∀ t ∈ Ioo a b, ∀ k : Fin m, k < p → |thetaIdx P (x t) k i| ≤ Θi k)
    (hθp : ∀ t ∈ Ioo a b, ∀ k : Fin m, k < p → |thetaIdx P (x t) k p| ≤ Θp k)
    (hK : (∑ k : Fin m, if k < p then B k * (Θi k + Θp k) else 0) ≤ K) (hBp : B p ≤ Bp)
    (hBp0 : 0 ≤ Bp) (hpos : ∀ t ∈ Icc a b, 0 < thetaIdx P (x t) p i)
    (hvmax : ∀ t ∈ Ioo a b, thetaIdx P (x t) p i ≤ vmax) {t : ℝ} (ht : t ∈ Icc a b) :
    thetaIdx P (x a) p i * Real.exp (-(K + Bp * vmax) * (t - a)) ≤ thetaIdx P (x t) p i ∧
      thetaIdx P (x t) p i ≤ thetaIdx P (x a) p i * Real.exp (K * (t - a)) := by
  have hlt : p < i := Fin.lt_def.2 (by omega)
  have hne : ∀ (v : R2), 0 < v 1 → v ≠ 0 := fun v hv h ↦ by
    rw [h] at hv; exact lt_irrefl (0 : ℝ) hv
  have hζi : ∀ s ∈ Icc a b, Readings.zeta P (x s) i ≠ 0 := fun s hs ↦
    hne _ (hchart s hs i le_rfl)
  have hζp : ∀ s ∈ Icc a b, Readings.zeta P (x s) p ≠ 0 := fun s hs ↦
    hne _ (hchart s hs p hlt.le)
  have hcont : ContinuousOn (fun s ↦ thetaIdx P (x s) p i) (Icc a b) := by
    change ContinuousOn (fun s ↦ Real.arcsin (Readings.ehat P (x s) i 0) -
      Real.arcsin (Readings.ehat P (x s) p 0)) (Icc a b)
    exact (Along.continuousOn_tilt hx i hζi).sub (Along.continuousOn_tilt hx p hζp)
  have hder : ∀ s ∈ Ioo a b, HasDerivAt (fun s ↦ thetaIdx P (x s) p i)
      (Readings.SigmaIdx eta P s (x s) p - Readings.SigmaIdx eta P s (x s) i) s := fun s hs ↦
    Along.hasDerivAt_tilt_sub hx hs p i (hchart s (Ioo_subset_Icc_self hs) p hlt.le)
      (hchart s (Ioo_subset_Icc_self hs) i le_rfl)
  have hlog : ∀ s ∈ Ioo a b, HasDerivAt (fun s ↦ Real.log (thetaIdx P (x s) p i))
      ((Readings.SigmaIdx eta P s (x s) p - Readings.SigmaIdx eta P s (x s) i) /
        thetaIdx P (x s) p i) s := fun s hs ↦
    (hder s hs).log (hpos s (Ioo_subset_Icc_self hs)).ne'
  have hrate : ∀ s ∈ Ioo a b,
      -(K + Bp * vmax) ≤ (Readings.SigmaIdx eta P s (x s) p - Readings.SigmaIdx eta P s (x s) i) /
          thetaIdx P (x s) p i ∧
        (Readings.SigmaIdx eta P s (x s) p - Readings.SigmaIdx eta P s (x s) i) /
          thetaIdx P (x s) p i ≤ K := by
    intro s hs
    have hsI := Ioo_subset_Icc_self hs
    have hϑ := hpos s hsI
    obtain ⟨h1, h2⟩ := c3_SigmaIdx_sub_window eta P s (x s) hpi (B := B) (Θi := Θi) (Θp := Θp)
      (hchart s hsI p hlt.le) (hchart s hsI i le_rfl) (fun k hk ↦ hchart s hsI k (hk.trans hlt).le)
      (hw s hs) (hΩ s hs) (hθi s hs) (hθp s hs)
    rw [abs_of_pos hϑ] at h1 h2
    constructor
    · rw [le_div_iff₀ hϑ]
      have hv := hvmax s hs
      have : B p * thetaIdx P (x s) p i ^ 2 ≤ Bp * vmax * thetaIdx P (x s) p i := by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hBp hv hϑ.le hBp0) hϑ.le
      nlinarith
    · rw [div_le_iff₀ hϑ]
      nlinarith
  exact c3_exp_window hcont hpos hlog hrate ht

/-- For a layer above the lowest one, the relative tilt is the angle from the layer below it. -/
theorem c3_varthetaIdx_eq_thetaIdx {m : ℕ} (P : Planting (m + 1)) (x : StageState (m + 1))
    (i : Fin (m + 1)) (hi : 0 < i.val) :
    varthetaIdx P x i = thetaIdx P x ⟨i.val - 1, by omega⟩ i := by
  unfold varthetaIdx thetaIdx
  rw [dite_eq_right (by omega)]
  rfl

/-- The strain sum `SigmaIdx` of the lowest layer is zero, since no layer lies below it. -/
private theorem c3_SigmaIdx_first {m : ℕ} (eta : ℝ → ℝ) (P : Planting (m + 1)) (t : ℝ)
    (x : StageState (m + 1)) : Readings.SigmaIdx eta P t x ⟨0, Nat.succ_pos m⟩ = 0 := by
  unfold Readings.SigmaIdx
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [ite_eq_right (fun h ↦ absurd (Fin.lt_def.1 h) (Nat.not_lt_zero _))]

/-- Along a solution of the stage field with the lowest covector pointing upwards, the relative tilt
of the lowest layer is constant. -/
theorem c3_varthetaIdx_first_const {m : ℕ} {eta : ℝ → ℝ} {P : Planting (m + 1)}
    {u : ℝ → StageState (m + 1) → ℝ} {U : Set (StageState (m + 1))} {a b : ℝ}
    {x : ℝ → StageState (m + 1)} (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x)
    (hchart : ∀ t ∈ Icc a b, 0 < Readings.zeta P (x t) ⟨0, Nat.succ_pos m⟩ 1)
    {t : ℝ} (ht : t ∈ Icc a b) :
    varthetaIdx P (x t) ⟨0, Nat.succ_pos m⟩ = varthetaIdx P (x a) ⟨0, Nat.succ_pos m⟩ := by
  have hform : ∀ s, varthetaIdx P (x s) ⟨0, Nat.succ_pos m⟩ =
      Real.arcsin (Readings.ehat P (x s) ⟨0, Nat.succ_pos m⟩ 0) + (x s).psi := fun s ↦ by
    unfold varthetaIdx; rw [dite_eq_left rfl]; change tiltChart P (x s) _ - -(x s).psi = _
    unfold tiltChart; ring
  simp only [hform]
  have hne : ∀ s ∈ Icc a b, Readings.zeta P (x s) ⟨0, Nat.succ_pos m⟩ ≠ 0 := fun s hs h ↦ by
    have := hchart s hs; rw [h] at this; exact lt_irrefl (0 : ℝ) this
  have hcont : ContinuousOn (fun s ↦ Real.arcsin (Readings.ehat P (x s) ⟨0, Nat.succ_pos m⟩ 0) +
      (x s).psi) (Icc a b) :=
    (Along.continuousOn_tilt hx _ hne).add (StageState.continuous_psi.comp_continuousOn hx.cont)
  have hder : ∀ s ∈ Ioo a b, HasDerivAt (fun s ↦ Real.arcsin (Readings.ehat P (x s)
      ⟨0, Nat.succ_pos m⟩ 0) + (x s).psi) 0 s := fun s hs ↦ by
    have h := (Along.hasDerivAt_tilt hx hs _ (hchart s (Ioo_subset_Icc_self hs))).add
      (Along.hasDerivAt_psi hx hs)
    rw [c3_SigmaIdx_first] at h
    refine h.congr_deriv ?_
    ring
  exact ODE.eq_of_hasDerivAt_zero hcont hder t ht

/-- The sum of the caps `vhi s_l` over the layers `l` with `k < l ≤ q`, a bound on the angle between
layers `k` and `q`. -/
@[expose] def c3TiltSum (vhi : ℝ) (pd : ProtocolData) (j : ℕ) (k q : Fin (j + 1)) : ℝ :=
  ∑ l : Fin (j + 1), if k < l ∧ l ≤ q then vhi * tiltScaleAt pd l else 0

/-- The strain rate bound for the relative tilt of layer `i` coming from the layers below
`i - 1`. -/
@[expose] def c3VthK (ohi vhi : ℝ) (pd : ProtocolData) (j : ℕ) (i : Fin j) : ℝ :=
  ∑ k : Fin (j + 1), if k.val + 1 < i.val then
    ohi * sigAt pd k * (c3TiltSum vhi pd j k i.castSucc +
        c3TiltSum vhi pd j k ⟨i.val - 1, by omega⟩) else 0

/-- The full rate bound for the relative tilt of layer `i`: `c3VthK` plus the term of layer
`i - 1`. -/
@[expose] def c3VthRate (ohi vhi : ℝ) (pd : ProtocolData) (j : ℕ) (i : Fin j) : ℝ :=
  c3VthK ohi vhi pd j i + ohi * sigAt pd (i.val - 1) * (vhi * tiltScaleAt pd i)

/-- Along a solution of the stage field with the relative tilts and the old vorticities in their
bands, the relative tilt of an old layer `i` stays in `[lo' s_i, hi' s_i]` once the starting value
`c₀`, `c₁` times the exponential drift over the length `ell` fits there. -/
theorem c3_vthOld_window_gen {pd : ProtocolData} {j : ℕ}
    {eta : ℝ → ℝ} {u : ℝ → StageState (j + 1) → ℝ} {U : Set (StageState (j + 1))} {a b : ℝ}
    {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith eta (setupAt pd j).P u) U a b x)
    {vlo vhi olo ohi : ℝ}
    (hvth : ∀ s ∈ Icc a b, ∀ l : Fin (j + 1), 0 < l.val → l.val < j →
      vlo * tiltScaleAt pd l ≤ relTilt (setupAt pd j).P (x s) l ∧
        relTilt (setupAt pd j).P (x s) l ≤ vhi * tiltScaleAt pd l)
    (hom : ∀ s ∈ Icc a b, ∀ k : Fin (j + 1), k.val + 1 < j →
      olo * sigAt pd k ≤ (x s).Omega k ∧ (x s).Omega k ≤ ohi * sigAt pd k)
    (hramp : ∀ t (k : Fin (j + 1)), 0 ≤ Readings.ramp eta (setupAt pd j).P t k ∧
      Readings.ramp eta (setupAt pd j).P t k ≤ 1)
    (hvlo : 0 < vlo) (holo : 0 ≤ olo)
    (hscale : ∀ l : ℕ, l < j → 0 < tiltScaleAt pd l) (hσ : ∀ l : ℕ, l + 1 ≤ j → 0 ≤ sigAt pd l)
    (i : Fin j) (hi : 0 < i.val)
    (hchart : ∀ t ∈ Icc a b, ∀ k : Fin (j + 1), k ≤ i.castSucc →
      0 < Readings.zeta (setupAt pd j).P (x t) k 1)
    {ell c₀ c₁ lo' hi' : ℝ} (hlen : b - a ≤ ell)
    (h0 : c₀ * tiltScaleAt pd i ≤ varthetaIdx (setupAt pd j).P (x a) i.castSucc ∧
      varthetaIdx (setupAt pd j).P (x a) i.castSucc ≤ c₁ * tiltScaleAt pd i) (hc₀ : 0 ≤ c₀)
    (hnum_lo : lo' ≤ c₀ * Real.exp (-(c3VthRate ohi vhi pd j i) * ell))
    (hnum_hi : c₁ * Real.exp (c3VthK ohi vhi pd j i * ell) ≤ hi')
    {t : ℝ} (ht : t ∈ Icc a b) :
    lo' * tiltScaleAt pd i ≤ varthetaIdx (setupAt pd j).P (x t) i.castSucc ∧
      varthetaIdx (setupAt pd j).P (x t) i.castSucc ≤ hi' * tiltScaleAt pd i := by
  set P := (setupAt pd j).P
  set ic : Fin (j + 1) := i.castSucc with hic
  set ip : Fin (j + 1) := ⟨i.val - 1, by omega⟩ with hip
  have hipc : ic.val = ip.val + 1 := by simp [hic, hip]; omega
  have hread : ∀ y : StageState (j + 1), varthetaIdx P y ic = thetaIdx P y ip ic := fun y ↦
    c3_varthetaIdx_eq_thetaIdx P y ic (by simp [hic]; omega)
  simp only [hread] at h0 ⊢
  have hab : a ≤ b := ht.1.trans ht.2
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hself : ∀ s ∈ Icc a b, vlo * tiltScaleAt pd i ≤ thetaIdx P (x s) ip ic ∧
      thetaIdx P (x s) ip ic ≤ vhi * tiltScaleAt pd i := fun s hs ↦ by
    rw [← hread, RecoverBPampBoxes.varthetaIdx_eq_relTilt P (x s) ic]
    exact hvth s hs ic (by simp [hic]; omega) (by simp [hic])
  have hsi : 0 < tiltScaleAt pd i := hscale i i.isLt
  have hpos : ∀ s ∈ Icc a b, 0 < thetaIdx P (x s) ip ic := fun s hs ↦
    lt_of_lt_of_le (mul_pos hvlo hsi) (hself s hs).1
  have hBnn : ∀ k : Fin (j + 1), k.val + 1 < j → 0 ≤ ohi * sigAt pd k := fun k hk ↦
    le_trans (mul_nonneg holo (hσ k (by omega))) ((hom a haI k hk).1.trans (hom a haI k hk).2)
  have hVnn : ∀ l : Fin (j + 1), 0 < l.val → l.val < j → 0 ≤ vhi * tiltScaleAt pd l :=
    fun l hl0 hlj ↦ le_trans (mul_nonneg hvlo.le (hscale l hlj).le)
      ((hvth a haI l hl0 hlj).1.trans (hvth a haI l hl0 hlj).2)
  have htiltSum_nn : ∀ k q : Fin (j + 1), q.val < j → 0 ≤ c3TiltSum vhi pd j k q := fun k q hq ↦
    Finset.sum_nonneg fun l _ ↦ by grind
  have hθ : ∀ s ∈ Icc a b, ∀ (q : Fin (j + 1)), q.val < j → ∀ k : Fin (j + 1), k ≤ q →
      |thetaIdx P (x s) k q| ≤ c3TiltSum vhi pd j k q := by
    intro s hs q hq k hkq
    exact (abs_thetaIdx_le P (x s) k q hkq (hi := fun l ↦ vhi * tiltScaleAt pd l)
      (fun l hkl hlq ↦ by
        have hl0 : 0 < l.val := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.1 hkl)
        have hlj : l.val < j := lt_of_le_of_lt (Fin.le_def.1 hlq) hq
        exact ⟨le_trans (mul_nonneg hvlo.le (hscale l hlj).le) (hvth s hs l hl0 hlj).1,
          (hvth s hs l hl0 hlj).2⟩)).2
  have hicj : ic.val < j := by simp [hic]
  have hipj : ip.val < j := by simp [hip]; omega
  have hK : (∑ k : Fin (j + 1), if k < ip then ohi * sigAt pd k *
      (c3TiltSum vhi pd j k ic + c3TiltSum vhi pd j k ip) else 0) ≤ c3VthK ohi vhi pd j i := by
    unfold c3VthK
    refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    by_cases hk : k.val + 1 < i.val
    · rw [ite_eq_left (Fin.lt_def.2 (by simp only [hip]; omega)), ite_eq_left hk]
    · rw [ite_eq_right (fun h ↦ hk (by have := Fin.lt_def.1 h; simp only [hip] at this; omega)),
          ite_eq_right hk]
  have hwin := c3_thetaIdx_window_of_solvesOn hx ip ic hipc
    (B := fun k ↦ ohi * sigAt pd k)
    (Θi := fun k ↦ c3TiltSum vhi pd j k ic) (Θp := fun k ↦ c3TiltSum vhi pd j k ip)
    (K := c3VthK ohi vhi pd j i) (Bp := ohi * sigAt pd (i.val - 1))
    (vmax := vhi * tiltScaleAt pd i)
    (fun s hs k hk ↦ hchart s hs k hk) (fun s _ k _ ↦ hramp s k)
    (fun s hs k hk ↦ by
      have hkj : k.val + 1 < j := by have := Fin.lt_def.1 hk; simp [hic] at this; omega
      exact ⟨le_trans (mul_nonneg holo (hσ k (by omega))) (hom s (Ioo_subset_Icc_self hs) k hkj).1,
        (hom s (Ioo_subset_Icc_self hs) k hkj).2⟩)
    (fun s hs k hk ↦ hθ s (Ioo_subset_Icc_self hs) ic hicj k ((Fin.le_def.2 (by omega))))
    (fun s hs k hk ↦ hθ s (Ioo_subset_Icc_self hs) ip hipj k hk.le)
    hK (le_of_eq (by simp [hip])) (hBnn ip (by simp [hip]; omega)) hpos
    (fun s hs ↦ (hself s (Ioo_subset_Icc_self hs)).2) ht
  have hrate_eq : c3VthK ohi vhi pd j i + ohi * sigAt pd (i.val - 1) * (vhi * tiltScaleAt pd i) =
      c3VthRate ohi vhi pd j i := rfl
  rw [hrate_eq] at hwin
  obtain ⟨h1, h2⟩ := hwin
  have hKnn : 0 ≤ c3VthK ohi vhi pd j i := by
    unfold c3VthK
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs with hk
    · exact mul_nonneg (hBnn k (by omega))
          (add_nonneg (htiltSum_nn k ic hicj) (htiltSum_nn k ip hipj))
    · exact le_rfl
  have hRnn : 0 ≤ c3VthRate ohi vhi pd j i := by
    unfold c3VthRate
    exact add_nonneg hKnn (mul_nonneg (hBnn ip (by simp [hip]; omega))
        (hVnn ic (by simp [hic]; omega) hicj))
  have hta : t - a ≤ ell := by linarith [ht.2]
  have hexp1 : Real.exp (-(c3VthRate ohi vhi pd j i) * ell) ≤
      Real.exp (-(c3VthRate ohi vhi pd j i) * (t - a)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hexp2 : Real.exp (c3VthK ohi vhi pd j i * (t - a)) ≤
      Real.exp (c3VthK ohi vhi pd j i * ell) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hθa : 0 ≤ thetaIdx P (x a) ip ic := (hpos a haI).le
  constructor
  · calc lo' * tiltScaleAt pd i ≤ c₀ * Real.exp (-(c3VthRate ohi vhi pd j i) * ell) *
          tiltScaleAt pd i :=
          mul_le_mul_of_nonneg_right hnum_lo hsi.le
      _ ≤ c₀ * Real.exp (-(c3VthRate ohi vhi pd j i) * (t - a)) * tiltScaleAt pd i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hc₀) hsi.le
      _ = (c₀ * tiltScaleAt pd i) * Real.exp (-(c3VthRate ohi vhi pd j i) * (t - a)) := by ring
      _ ≤ thetaIdx P (x a) ip ic * Real.exp (-(c3VthRate ohi vhi pd j i) * (t - a)) :=
          mul_le_mul_of_nonneg_right h0.1 (Real.exp_pos _).le
      _ ≤ thetaIdx P (x t) ip ic := h1
  · calc thetaIdx P (x t) ip ic ≤
          thetaIdx P (x a) ip ic * Real.exp (c3VthK ohi vhi pd j i * (t - a)) := h2
      _ ≤ (c₁ * tiltScaleAt pd i) * Real.exp (c3VthK ohi vhi pd j i * ell) :=
          mul_le_mul h0.2 hexp2 (Real.exp_pos _).le (hθa.trans h0.2)
      _ = c₁ * Real.exp (c3VthK ohi vhi pd j i * ell) * tiltScaleAt pd i := by ring
      _ ≤ hi' * tiltScaleAt pd i := mul_le_mul_of_nonneg_right hnum_hi hsi.le

/-- For a ramp profile with values in `[0, 1]`, every layer ramp has absolute value at most one. -/
theorem c3_abs_ramp_le_one {m : ℕ} {eta : ℝ → ℝ} (hramp : ∀ y, 0 ≤ eta y ∧ eta y ≤ 1)
    (P : Planting m) (t : ℝ) (k : Fin m) : |Readings.ramp eta P t k| ≤ 1 := by
  unfold Readings.ramp
  obtain ⟨h0, h1⟩ := hramp (P.Gam k * (t - P.tin k))
  rw [abs_le]
  constructor <;> linarith

/-- For two covectors pointing upwards, `⟨ζ_i^⊥, ζ_k⟩ = -|ζ_i| |ζ_k| sin θ_{i,k}`. -/
private theorem c3_inner_perp_zeta_zeta {m : ℕ} (P : Planting m) (x : StageState m) (i k : Fin m)
    (hi : 0 < Readings.zeta P x i 1) (hk : 0 < Readings.zeta P x k 1) :
    inner ℝ (Mat2.perp (Readings.zeta P x i)) (Readings.zeta P x k) =
      -(‖Readings.zeta P x i‖ * ‖Readings.zeta P x k‖ * Real.sin (thetaIdx P x i k)) := by
  have key : inner ℝ (Mat2.perp (‖Readings.zeta P x i‖ • Readings.ehat P x i))
      (‖Readings.zeta P x k‖ • Readings.ehat P x k) =
      ‖Readings.zeta P x i‖ * ‖Readings.zeta P x k‖ *
        inner ℝ (Mat2.perp (Readings.ehat P x i)) (Readings.ehat P x k) := by
    rw [Mat2.perp_smul, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have ei : ‖Readings.zeta P x i‖ • Readings.ehat P x i = Readings.zeta P x i :=
    ReadoutDict.norm_smul_unitVec _
  have ek : ‖Readings.zeta P x k‖ • Readings.ehat P x k = Readings.zeta P x k :=
    ReadoutDict.norm_smul_unitVec _
  rw [ei, ek] at key
  rw [key, inner_perp_ehat_ehat P x i k hi hk]
  ring

/-- For two covectors pointing upwards, `|⟨ζ_i^⊥, ζ_k⟩| ≤ |ζ_i| |ζ_k| |θ_{k,i}|`. -/
theorem c3_abs_inner_perp_zeta_zeta_le {m : ℕ} (P : Planting m) (x : StageState m) (i k : Fin m)
    (hi : 0 < Readings.zeta P x i 1) (hk : 0 < Readings.zeta P x k 1) :
    |inner ℝ (Mat2.perp (Readings.zeta P x i)) (Readings.zeta P x k)| ≤
      ‖Readings.zeta P x i‖ * ‖Readings.zeta P x k‖ * |thetaIdx P x k i| := by
  rw [c3_inner_perp_zeta_zeta P x i k hi hk, abs_neg, abs_mul, abs_of_nonneg (by positivity),
    thetaIdx_antisymm P x k i, Real.sin_neg, abs_neg]
  exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)

/-- `⟨ζ_i^⊥, Gbelow⟩` expanded into the base term and one term per layer below `i`. -/
theorem c3_inner_perp_zeta_Gbelow {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m)
    (i : Fin m) :
    inner ℝ (Mat2.perp (Readings.zeta P x i)) (Readings.Gbelow eta P t x (i.val + 1)) =
      -(P.A0 * inner ℝ (Mat2.perp (Readings.zeta P x i)) (Readings.baseDir x)) +
        ∑ k : Fin m, if k < i then Readings.ramp eta P t k * x.Theta k * P.Nlay k *
          inner ℝ (Mat2.perp (Readings.zeta P x i)) (Readings.zeta P x k) else 0 := by
  unfold Readings.Gbelow
  rw [inner_add_right, inner_neg_right, inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hguard : (k.val + 1 < i.val + 1) = (k < i) := by norm_num
  simp only [hguard]
  split_ifs
  · rw [inner_smul_right]
  · rw [inner_zero_right]

/-- The base direction is a unit vector. -/
theorem c3_norm_baseDir {m : ℕ} (x : StageState m) : ‖Readings.baseDir x‖ = 1 := by
  rw [Readings.baseDir_eq]
  have h : ‖Mat2.unitAt (-x.psi)‖ ^ 2 = 1 := by
    obtain ⟨h0, h1⟩ := Mat2.unitAt_coord (-x.psi)
    rw [normSq_coord, h0, h1, Real.sin_sq_add_cos_sq]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- A positive gradient size `Aamp` with positive frequency forces `Θ ≤ 0`. -/
theorem c3_Theta_nonpos_of_Aamp_pos {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m)
    (hN : 0 < P.Nlay i) (hA : 0 < Readings.Aamp P x i) : x.Theta i ≤ 0 := by
  unfold Readings.Aamp Readings.Pamp at hA
  have h1 : 0 ≤ P.Nlay i * ‖Readings.zeta P x i‖ := mul_nonneg hN.le (norm_nonneg _)
  by_contra hle
  have hle' : -(x.Theta i) ≤ 0 := by linarith
  have := mul_nonpos_iff.2 (Or.inl ⟨h1, hle'⟩)
  linarith

/-- The tilt of layer `k` is at most the tilt bound `T` of a higher layer `p` plus the sum of the
caps on the relative tilts in between. -/
theorem c3_abs_tiltChart_le {m : ℕ} (P : Planting m) (x : StageState m) (k p : Fin m) (hkp : k ≤ p)
    {hi : Fin m → ℝ} (hwin : ∀ l : Fin m, k < l → l ≤ p → 0 ≤ relTilt P x l ∧ relTilt P x l ≤ hi l)
    {T : ℝ} (hT : |tiltChart P x p| ≤ T) :
    |tiltChart P x k| ≤ T + ∑ l : Fin m, if k < l ∧ l ≤ p then hi l else 0 := by
  have h := (abs_thetaIdx_le P x k p hkp hwin).2
  have hid : tiltChart P x k = tiltChart P x p - thetaIdx P x k p := by
    unfold thetaIdx
    ring
  rw [hid]
  exact (abs_sub _ _).trans (add_le_add hT h)

/-- With nonnegative ramps and vorticities, upward covectors and the angles to `i - 1` below those
to `i` (all at most `π/2`), `SigmaIdx (i - 1) ≤ SigmaIdx i`. -/
private theorem c3_SigmaIdx_prev_le {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (x : StageState m) (ip i : Fin m) (hip : ip.val + 1 = i.val)
    (hw : ∀ k : Fin m, k < i → 0 ≤ Readings.ramp eta P t k)
    (hΩ : ∀ k : Fin m, k < i → 0 ≤ x.Omega k)
    (hchart : ∀ k : Fin m, k ≤ i → 0 < Readings.zeta P x k 1)
    (hθ : ∀ k : Fin m, k < ip → 0 ≤ thetaIdx P x k ip ∧ thetaIdx P x k ip ≤ thetaIdx P x k i ∧
      thetaIdx P x k i ≤ Real.pi / 2) :
    Readings.SigmaIdx eta P t x ip ≤ Readings.SigmaIdx eta P t x i := by
  unfold Readings.SigmaIdx
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hipi : ip < i := Fin.lt_def.2 (by omega)
  by_cases hk : k < ip
  · have hki : k < i := lt_trans hk hipi
    rw [ite_eq_left hk, ite_eq_left hki]
    obtain ⟨h0, h1, h2⟩ := hθ k hk
    rw [inner_perp_ehat_ehat P x k ip (hchart k hki.le) (hchart ip hipi.le),
      inner_perp_ehat_ehat P x k i (hchart k hki.le) (hchart i le_rfl), neg_sq, neg_sq]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw k hki) (hΩ k hki))
    have hs0 : 0 ≤ Real.sin (thetaIdx P x k ip) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
    have hs1 : Real.sin (thetaIdx P x k ip) ≤ Real.sin (thetaIdx P x k i) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 h1
    exact pow_le_pow_left₀ hs0 hs1 2
  · rw [ite_eq_right hk]
    split_ifs with hki
    · exact mul_nonneg (mul_nonneg (hw k hki) (hΩ k hki)) (sq_nonneg _)
    · exact le_rfl

/-- Along a solution of the stage field with nonnegative old vorticities and nested angles, the
relative tilt of layer `i` is antitone in time. -/
theorem c3_vartheta_antitone {m : ℕ} {eta : ℝ → ℝ} {P : Planting (m + 1)}
    {u : ℝ → StageState (m + 1) → ℝ} {U : Set (StageState (m + 1))} {a c : ℝ}
    {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x) (i : Fin (m + 1)) (hi : 0 < i.val)
    (hramp : ∀ y, 0 ≤ eta y ∧ eta y ≤ 1)
    (hΩ : ∀ t ∈ Ioo a c, ∀ k : Fin (m + 1), k < i → 0 ≤ (x t).Omega k)
    (hζ : ∀ t ∈ Icc a c, ∀ k : Fin (m + 1), k ≤ i → Readings.zeta P (x t) k ≠ 0)
    (hchart : ∀ t ∈ Ioo a c, ∀ k : Fin (m + 1), k ≤ i → 0 < Readings.zeta P (x t) k 1)
    (hθ : ∀ t ∈ Ioo a c, ∀ k : Fin (m + 1), k.val + 1 < i.val →
      0 ≤ thetaIdx P (x t) k ⟨i.val - 1, by omega⟩ ∧
        thetaIdx P (x t) k ⟨i.val - 1, by omega⟩ ≤ thetaIdx P (x t) k i ∧
        thetaIdx P (x t) k i ≤ Real.pi / 2) :
    AntitoneOn (fun s ↦ BoxesGeneric.varthetaIdx P (x s) i) (Icc a c) := by
  have hip1 : i.val - 1 < m + 1 := by omega
  set ip : Fin (m + 1) := ⟨i.val - 1, hip1⟩ with hipdef
  have hipi : ip ≤ i := Fin.le_def.2 (by simp [hipdef])
  have hne : i.val ≠ 0 := by omega
  have hf : ∀ s, BoxesGeneric.varthetaIdx P (x s) i =
      Real.arcsin (Readings.ehat P (x s) i 0) - Real.arcsin (Readings.ehat P (x s) ip 0) := by
    intro s
    unfold BoxesGeneric.varthetaIdx BoxesGeneric.tiltIdx
    rw [dite_eq_right hne]
    rfl
  have hcont : ContinuousOn (fun s ↦ BoxesGeneric.varthetaIdx P (x s) i) (Icc a c) := by
    simp only [hf]
    exact (Along.continuousOn_tilt hx i (fun s hs ↦ hζ s hs i le_rfl)).sub
      (Along.continuousOn_tilt hx ip (fun s hs ↦ hζ s hs ip hipi))
  have hder : ∀ t ∈ Ioo a c, HasDerivAt (fun s ↦ BoxesGeneric.varthetaIdx P (x s) i)
      (Readings.SigmaIdx eta P t (x t) ip - Readings.SigmaIdx eta P t (x t) i) t := by
    intro t ht
    simp only [hf]
    exact Along.hasDerivAt_tilt_sub hx ht ip i (hchart t ht ip hipi) (hchart t ht i le_rfl)
  refine ReducedSystem.antitoneOn_of_hasDerivAt_nonpos hcont hder fun t ht ↦ ?_
  have h := c3_SigmaIdx_prev_le eta P t (x t) ip i (by simp [hipdef]; omega)
    (fun k _ ↦ by
      unfold Readings.ramp
      exact (hramp _).1)
    (fun k hk ↦ hΩ t ht k hk) (fun k hk ↦ hchart t ht k hk)
    (fun k hk ↦ hθ t ht k (by have := Fin.lt_def.1 hk; simp [hipdef] at this; omega))
  linarith

/-- Along a solution of the stage field, `|Ω_k(t) - Ω_k(a)| ≤ Acap φcap (t - a)` when
`|Aamp_k| ≤ Acap` and the tilt is at most `φcap`. -/
theorem c3_Omega_drift {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a c : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x) (k : Fin m) {Acap φcap : ℝ}
    (hζ : ∀ t ∈ Ioo a c, Readings.zeta P (x t) k ≠ 0)
    (hA : ∀ t ∈ Ioo a c, |Readings.Aamp P (x t) k| ≤ Acap)
    (hφ : ∀ t ∈ Ioo a c, |tiltChart P (x t) k| ≤ φcap) :
    ∀ t ∈ Icc a c, |(x t).Omega k - (x a).Omega k| ≤ Acap * φcap * (t - a) := by
  have hcont : ContinuousOn (fun s ↦ (x s).Omega k) (Icc a c) :=
    (StageState.continuous_Omega k).comp_continuousOn hx.cont
  have hderiv : ∀ t ∈ Ioo a c,
      HasDerivAt (fun s ↦ (x s).Omega k) (Readings.bcoef P (x t) k * (x t).Theta k) t := by
    intro t ht
    have h := StageState.hasDerivAt_Omega (hx.derivAt t ht) k
    rw [StageField.fieldWith_Omega] at h
    exact h
  refine RecoverG.Scalar.abs_sub_le_mul_of_abs_deriv_le hcont hderiv fun t ht ↦ ?_
  have hz := RecoverG.Readings.zeta_one_eq_norm_mul_sin P (x t) k (hζ t ht)
  have hid : Readings.bcoef P (x t) k * (x t).Theta k =
      -(Readings.Aamp P (x t) k * Real.sin (tiltChart P (x t) k)) := by
    unfold Readings.bcoef Readings.Aamp Readings.Pamp tiltChart
    rw [hz]; ring
  rw [hid, abs_neg, abs_mul]
  calc |Readings.Aamp P (x t) k| * |Real.sin (tiltChart P (x t) k)|
      ≤ |Readings.Aamp P (x t) k| * φcap :=
        mul_le_mul_of_nonneg_left ((Real.abs_sin_le_abs).trans (hφ t ht)) (abs_nonneg _)
    _ ≤ Acap * φcap := mul_le_mul_of_nonneg_right (hA t ht) ((abs_nonneg _).trans (hφ t ht))

/-- The gradient ratio at `y` is that at `x` times `e^{ρ(y) - ρ(x)}` times `Pamp(y) / Pamp(x)`. -/
theorem c3_ampRatio_eq {m : ℕ} (P : Planting m) (sig : Fin m → ℝ) (x y : StageState m) (i : Fin m)
    (hx : Readings.zeta P x i ≠ 0) (hy : Readings.zeta P y i ≠ 0) (hP : Readings.Pamp x i ≠ 0) :
    ampRatio P sig y i = ampRatio P sig x i * Real.exp (Readings.rho P y i - Readings.rho P x i) *
      (Readings.Pamp y i / Readings.Pamp x i) := by
  unfold ampRatio Readings.Aamp
  rw [Readings.norm_zeta_eq_exp_rho P x i hx, Readings.norm_zeta_eq_exp_rho P y i hy,
    Real.exp_sub]
  have hex : Real.exp (Readings.rho P x i) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- If the gradient ratio at `x` lies in `[alo, ahi]` and `ρ` and `log Pamp` move by at most `dρ`
and `p`, then at `y` it lies in `[alo e^{-(dρ + p)}, ahi e^{dρ + p}]`. -/
theorem c3_ampRatio_window {m : ℕ} (P : Planting m) (sig : Fin m → ℝ) (x y : StageState m)
    (i : Fin m) {alo ahi dρ p : ℝ} (hx : Readings.zeta P x i ≠ 0) (hy : Readings.zeta P y i ≠ 0)
    (hPx : 0 < Readings.Pamp x i) (hPy : 0 < Readings.Pamp y i)
    (hanch : alo ≤ ampRatio P sig x i ∧ ampRatio P sig x i ≤ ahi) (halo : 0 ≤ alo)
    (hρ : |Readings.rho P y i - Readings.rho P x i| ≤ dρ)
    (hp : |Real.log (Readings.Pamp y i / Readings.Pamp x i)| ≤ p) :
    alo * Real.exp (-(dρ + p)) ≤ ampRatio P sig y i ∧ ampRatio P sig y i ≤
      ahi * Real.exp (dρ + p) := by
  rw [c3_ampRatio_eq P sig x y i hx hy hPx.ne']
  obtain ⟨hq1, hq2⟩ := RecoverG.OldStrain.ratio_window_of_abs_log_le hPy hPx hp
  obtain ⟨hr1, hr2⟩ := abs_le.1 hρ
  have h0 : 0 ≤ ampRatio P sig x i := halo.trans hanch.1
  have hlo : Real.exp (-(dρ + p)) ≤ Real.exp (Readings.rho P y i - Readings.rho P x i) *
      (Readings.Pamp y i / Readings.Pamp x i) := by
    rw [show -(dρ + p) = -dρ + -p by ring, Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.2 hr1) hq1 (Real.exp_pos _).le (Real.exp_pos _).le
  have hhi : Real.exp (Readings.rho P y i - Readings.rho P x i) *
      (Readings.Pamp y i / Readings.Pamp x i) ≤ Real.exp (dρ + p) := by
    rw [Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.2 hr2) hq2 (div_pos hPy hPx).le (Real.exp_pos _).le
  constructor
  · calc alo * Real.exp (-(dρ + p)) ≤ ampRatio P sig x i * (Real.exp (Readings.rho P y i -
          Readings.rho P x i) * (Readings.Pamp y i / Readings.Pamp x i)) :=
        mul_le_mul hanch.1 hlo (Real.exp_pos _).le h0
      _ = _ := by ring
  · calc ampRatio P sig x i * Real.exp (Readings.rho P y i - Readings.rho P x i) *
          (Readings.Pamp y i / Readings.Pamp x i)
        = ampRatio P sig x i * (Real.exp (Readings.rho P y i - Readings.rho P x i) *
            (Readings.Pamp y i / Readings.Pamp x i)) := by ring
      _ ≤ ahi * Real.exp (dρ + p) :=
        mul_le_mul hanch.2 hhi (mul_nonneg (Real.exp_pos _).le (div_pos hPy hPx).le)
          (h0.trans hanch.2)

/-- A gradient ratio at least `1 - a > 0` forces a positive amplitude `Pamp`. -/
theorem c3_Pamp_pos {m : ℕ} (P : Planting m) (sig : Fin m → ℝ) (x : StageState m) (i : Fin m)
    {a : ℝ} (ha : a < 1) (hσ : 0 < sig i) (hN : 0 < P.Nlay i)
    (hlo : 1 - a ≤ ampRatio P sig x i) : 0 < Readings.Pamp x i := by
  unfold ampRatio Readings.Aamp at hlo
  have hσ2 : 0 < sig i ^ 2 := by positivity
  rw [le_div_iff₀ hσ2] at hlo
  have hpos : 0 < P.Nlay i * ‖Readings.zeta P x i‖ * Readings.Pamp x i := by nlinarith
  rcases le_or_gt (Readings.Pamp x i) 0 with h | h
  · have : P.Nlay i * ‖Readings.zeta P x i‖ * Readings.Pamp x i ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hN.le (norm_nonneg _)) h
    linarith
  · exact h

/-- A guarded sum over `Fin m` below `I` is the sum over `range I`. -/
theorem c3_sum_guard_eq_range {m : ℕ} (I : Fin m) (f : ℕ → ℝ) :
    (∑ k : Fin m, if k < I then f k.val else 0) = ∑ k ∈ Finset.range I.val, f k := by
  have h1 : (∑ k : Fin m, if k < I then f k.val else 0) =
      ∑ k : Fin m, (fun n : ℕ ↦ if n < I.val then f n else 0) k.val :=
    Finset.sum_congr rfl fun k _ ↦ by simp only [Fin.lt_def]
  rw [h1, Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ if n < I.val then f n else 0)
      m, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨lt_trans h I.isLt, h⟩

/-- The drift rate cap for the vorticity of an old layer `k` in the growth phase: its gradient cap
times the bound on its tilt. -/
@[expose]
def c3_omOldRate (c : GrowthBoxConsts) (pd : ProtocolData) (j : ℕ) (k : Fin (j + 1)) : ℝ :=
  (1 + c.box.aOldA) * (Frozen.ofStage c.cap pd j).sig k ^ 2 *
    (c.box.phiPrevA * (Frozen.ofStage c.cap pd j).varpi + GrowthRates.oldTiltSum c pd j k)

end AffineCore.Skeleton.StageAux.CarriedDrift

end
