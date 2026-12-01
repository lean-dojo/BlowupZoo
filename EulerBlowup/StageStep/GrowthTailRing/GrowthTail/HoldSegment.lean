/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.StageStep.GrowthTailRing.DipFloor
import EulerBlowup.StageStep.OverTiltTail
import EulerBlowup.StageStep.NextStage.RunDressed.Manoeuvre
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.StageStep.GrowthTailRing.GrowthTail.FlatManoeuvre

/-!
# The hold segment and the main propagator bound

We read the dressed reduced field and the values of the hold control
(`growing_H1R_along_s_asm_6_aux_holdVals`) and prove the facts along a hold segment: the drive `V`
is constant, the ratio `Θ / V` keeps a floor and the dips of `Θ` glue across segments. With the
over-tilt torque and the landing ratio this gives the main propagator bound of the growing layer
along the run (`growing_H1R_along_s_bh_1_aux_mainR`).
-/

public section

noncomputable section
open Real Set
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring
variable {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}

/-- The four components of the dressed reduced field: `Φ + Λ C + η`, `(1 + ε₁) sin(ψ₀ p)/ψ₀`,
`(1 + ε₂) V / feedDen`, `(1 + ε₃) torque · Θ`. -/
private theorem growing_H1R_along_s_asm_6_aux_fieldAt (ψ₀ : ℝ) (d : ReducedSystem.Dressing)
    (s p : ℝ) (x : St) :
    ReducedSystem.dressedRsField ψ₀ d s p x 0 = x.Φ + (d.Λ s * x.C + d.ηadd s) ∧
    ReducedSystem.dressedRsField ψ₀ d s p x 1 = (1 + d.ε₁ s) * (Real.sin (ψ₀ * p) / ψ₀) ∧
    ReducedSystem.dressedRsField ψ₀ d s p x 2 = (1 + d.ε₂ s) * (x.V / feedDen ψ₀ x.C) ∧
    ReducedSystem.dressedRsField ψ₀ d s p x 3 =
      (1 + d.ε₃ s) * (BoussinesqBlowup.torque ψ₀ p x.C * x.Θ) := by
  simp [ReducedSystem.dressedRsField, ReducedSystem.Dressing.η]

/-- Values of the hold control: `ψ₀ p = arctan(ψ₀/C)`, the over-tilt factor is 1, the torque
vanishes, and the angle is between 0 and `ψ₀/C`. -/
private theorem growing_H1R_along_s_asm_6_aux_holdVals {ψ₀ C : ℝ} (hψ : 0 < ψ₀) (hC : 0 < C) :
    ψ₀ * holdControl ψ₀ C = Real.arctan (ψ₀ / C) ∧
    BoussinesqBlowup.overTilt ψ₀ (holdControl ψ₀ C) C = 1 ∧
    BoussinesqBlowup.torque ψ₀ (holdControl ψ₀ C) C = 0 ∧
    0 ≤ ψ₀ * holdControl ψ₀ C ∧ ψ₀ * holdControl ψ₀ C ≤ ψ₀ / C := by
  have hψ0 : ψ₀ ≠ 0 := hψ.ne'
  have hC0 : C ≠ 0 := hC.ne'
  have h1 : ψ₀ * holdControl ψ₀ C = Real.arctan (ψ₀ / C) := by unfold holdControl; field_simp
  have hx0 : 0 ≤ ψ₀ / C := by positivity
  have harctan_le : ∀ x : ℝ, 0 ≤ x → Real.arctan x ≤ x := fun x hx ↦ by
    rcases eq_or_lt_of_le (Real.arctan_nonneg.2 hx) with h | h
    · rw [← h]; exact hx
    · have := Real.lt_tan h (Real.arctan_lt_pi_div_two x)
      rw [Real.tan_arctan] at this; exact this.le
  refine ⟨h1, ?_, ?_, by rw [h1]; exact Real.arctan_nonneg.2 hx0,
      by rw [h1]; exact harctan_le _ hx0⟩
  · unfold BoussinesqBlowup.overTilt; rw [h1, Real.tan_arctan]; field_simp
  · unfold BoussinesqBlowup.torque; rw [h1, Real.cos_arctan, Real.sin_arctan]
    field_simp
    ring

/-- Facts along a hold segment after `SD`: the drive `V` is constant,
`|Θ(s) - Θ(SD)| ≤ 1.002 |V| (s - SD)`, `Θ` is monotone in the direction of `V`, the over-tilt factor
is 1 and the torque 0, `Φ` increases, and `Θ` keeps the floor `(1 - 1.002 r (s - SD)) Θ(SD)` when
`V ≥ -r Θ(SD)`. -/
theorem growing_H1R_along_s_asm_6_aux_holdFacts (ψ₀ : ℝ) (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1 / 100)
    (d : ReducedSystem.Dressing)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (p : ℝ → ℝ) (z : ℝ → St) (SD S : ℝ) (hSDS : SD ≤ S)
    (hsol : ReducedSystem.SolvesDressedRs ψ₀ d p z SD S)
    (hp : ∀ s ∈ Ioo SD S, p s = holdControl ψ₀ (z s).C)
    (hC : ∀ s ∈ Icc SD S, 0.9999 ≤ (z s).C) :
    (∀ s ∈ Icc SD S, (z s).V = (z SD).V) ∧
    (∀ s ∈ Icc SD S, |(z s).Θ - (z SD).Θ| ≤ 1.002 * |(z SD).V| * (s - SD)) ∧
    (0 ≤ (z SD).V → MonotoneOn (fun s ↦ (z s).Θ) (Icc SD S)) ∧
    ((z SD).V ≤ 0 → AntitoneOn (fun s ↦ (z s).Θ) (Icc SD S)) ∧
    (∀ s ∈ Ioo SD S, BoussinesqBlowup.overTilt ψ₀ (p s) (z s).C = 1 ∧
      BoussinesqBlowup.torque ψ₀ (p s) (z s).C = 0 ∧
      0 ≤ ψ₀ * p s ∧ ψ₀ * p s ≤ 1 / 2) ∧
    MonotoneOn (fun s ↦ (z s).Φ) (Icc SD S) ∧
    (∀ r : ℝ, 0 ≤ r → 0 ≤ (z SD).Θ → -(r * (z SD).Θ) ≤ (z SD).V →
      ∀ s ∈ Icc SD S, (1 - 1.002 * r * (s - SD)) * (z SD).Θ ≤ (z s).Θ) := by
  obtain ⟨hzc, hzd⟩ := hsol
  have hCpos : ∀ s ∈ Icc SD S, 0 < (z s).C := fun s hs ↦ lt_of_lt_of_le (by norm_num) (hC s hs)
  have hint : interior (Icc SD S) = Ioo SD S := interior_Icc
  have hIo : ∀ t ∈ Ioo SD S, t ∈ Icc SD S := fun t ht ↦ ⟨ht.1.le, ht.2.le⟩
  have hhold : ∀ t ∈ Ioo SD S, BoussinesqBlowup.overTilt ψ₀ (p t) (z t).C = 1 ∧
      BoussinesqBlowup.torque ψ₀ (p t) (z t).C = 0 ∧
      0 ≤ ψ₀ * p t ∧ ψ₀ * p t ≤ 1 / 2 := by
    intro t ht
    obtain ⟨_, hβ, hq, h0, hle⟩ := growing_H1R_along_s_asm_6_aux_holdVals hψ (hCpos t (hIo t ht))
    rw [hp t ht]
    refine ⟨hβ, hq, h0, hle.trans ?_⟩
    rw [div_le_iff₀ (hCpos t (hIo t ht))]
    nlinarith [hC t (hIo t ht)]
  have hΘd : ∀ t ∈ Ioo SD S,
      HasDerivAt (fun s ↦ (z s).Θ) ((1 + d.ε₂ t) * ((z t).V / feedDen ψ₀ (z t).C)) t :=
    fun t ht ↦ ((hasDerivAt_pi.1 (hzd t ht)) 2).congr_deriv
      (growing_H1R_along_s_asm_6_aux_fieldAt ψ₀ d t (p t) (z t)).2.2.1
  have hVd : ∀ t ∈ Ioo SD S, HasDerivAt (fun s ↦ (z s).V) 0 t := fun t ht ↦ by
    have h := ((hasDerivAt_pi.1 (hzd t ht)) 3).congr_deriv
        (growing_H1R_along_s_asm_6_aux_fieldAt ψ₀ d t (p t) (z t)).2.2.2
    rw [(hhold t ht).2.1, zero_mul, mul_zero] at h
    exact h
  have hΦd : ∀ t ∈ Ioo SD S,
      HasDerivAt (fun s ↦ (z s).Φ) ((1 + d.ε₁ t) * (Real.sin (ψ₀ * p t) / ψ₀)) t :=
    fun t ht ↦ ((hasDerivAt_pi.1 (hzd t ht)) 1).congr_deriv
      (growing_H1R_along_s_asm_6_aux_fieldAt ψ₀ d t (p t) (z t)).2.1
  have hΘc : ContinuousOn (fun s ↦ (z s).Θ) (Icc SD S) := (continuous_apply 2).comp_continuousOn hzc
  have hVc : ContinuousOn (fun s ↦ (z s).V) (Icc SD S) := (continuous_apply 3).comp_continuousOn hzc
  have hΦc : ContinuousOn (fun s ↦ (z s).Φ) (Icc SD S) := (continuous_apply 1).comp_continuousOn hzc
  have hΘdiff : DifferentiableOn ℝ (fun s ↦ (z s).Θ) (interior (Icc SD S)) := by
    rw [hint]; exact fun t ht ↦ (hΘd t ht).differentiableAt.differentiableWithinAt
  have hVdiff : DifferentiableOn ℝ (fun s ↦ (z s).V) (interior (Icc SD S)) := by
    rw [hint]; exact fun t ht ↦ (hVd t ht).differentiableAt.differentiableWithinAt
  have hΦdiff : DifferentiableOn ℝ (fun s ↦ (z s).Φ) (interior (Icc SD S)) := by
    rw [hint]; exact fun t ht ↦ (hΦd t ht).differentiableAt.differentiableWithinAt
  have hVconst : ∀ s ∈ Icc SD S, (z s).V = (z SD).V := by
    intro s hs
    have h1 := (convex_Icc SD S).image_sub_le_mul_sub_of_deriv_le hVc hVdiff (C := 0)
      (by rw [hint]; exact fun t ht ↦ (hVd t ht).deriv.le) SD ⟨le_rfl, hSDS⟩ s hs hs.1
    have h2 := (convex_Icc SD S).mul_sub_le_image_sub_of_le_deriv hVc hVdiff (C := 0)
      (by rw [hint]; exact fun t ht ↦ (hVd t ht).deriv.ge) SD ⟨le_rfl, hSDS⟩ s hs hs.1
    rw [zero_mul] at h1 h2
    linarith
  have hfd : ∀ t ∈ Icc SD S, 0.9998 ≤ feedDen ψ₀ (z t).C := fun t ht ↦ by
    unfold feedDen; nlinarith [hC t ht, sq_nonneg ψ₀]
  have hrate : ∀ t ∈ Ioo SD S, |(1 + d.ε₂ t) * ((z t).V / feedDen ψ₀ (z t).C)| ≤
      1.002 * |(z SD).V| := by
    intro t ht
    have hm := hfd t (hIo t ht)
    have hm0 : 0 < feedDen ψ₀ (z t).C := by linarith
    rw [hVconst t (hIo t ht), abs_mul, abs_div, abs_of_pos hm0]
    have h1 : |1 + d.ε₂ t| ≤ 1.0015 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]
      linarith only [(heps t).2.1]
    calc |1 + d.ε₂ t| * (|(z SD).V| / feedDen ψ₀ (z t).C) ≤ 1.0015 * (|(z SD).V| / 0.9998) :=
          mul_le_mul h1 (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hm)
            (by positivity) (by norm_num)
      _ = (1.0015 / 0.9998) * |(z SD).V| := by ring
      _ ≤ 1.002 * |(z SD).V| := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  have hderivΘ : ∀ t ∈ interior (Icc SD S), deriv (fun s ↦ (z s).Θ) t =
      (1 + d.ε₂ t) * ((z t).V / feedDen ψ₀ (z t).C) := by
    rw [hint]; exact fun t ht ↦ (hΘd t ht).deriv
  have hdrift : ∀ s ∈ Icc SD S, |(z s).Θ - (z SD).Θ| ≤ 1.002 * |(z SD).V| * (s - SD) := by
    intro s hs
    have hup : ∀ t ∈ interior (Icc SD S), deriv (fun s ↦ (z s).Θ) t ≤ 1.002 * |(z SD).V| :=
      fun t ht ↦ by
      rw [hderivΘ t ht]; rw [hint] at ht; exact (abs_le.1 (hrate t ht)).2
    have hlo : ∀ t ∈ interior (Icc SD S), -(1.002 * |(z SD).V|) ≤ deriv (fun s ↦ (z s).Θ) t :=
      fun t ht ↦ by
      rw [hderivΘ t ht]; rw [hint] at ht; exact (abs_le.1 (hrate t ht)).1
    have h1 := (convex_Icc SD S).image_sub_le_mul_sub_of_deriv_le hΘc hΘdiff hup SD
        ⟨le_rfl, hSDS⟩ s hs hs.1
    have h2 := (convex_Icc SD S).mul_sub_le_image_sub_of_le_deriv hΘc hΘdiff hlo SD
        ⟨le_rfl, hSDS⟩ s hs hs.1
    rw [abs_le]; constructor <;> linarith
  have hε2 : ∀ t, 0 ≤ 1 + d.ε₂ t := fun t ↦ by linarith [neg_abs_le (d.ε₂ t), (heps t).2.1]
  have hmono : 0 ≤ (z SD).V → MonotoneOn (fun s ↦ (z s).Θ) (Icc SD S) := fun hV0 ↦ by
    apply monotoneOn_of_deriv_nonneg (convex_Icc SD S) hΘc hΘdiff
    intro t ht
    rw [hderivΘ t ht]; rw [hint] at ht
    rw [hVconst t (hIo t ht)]
    have hm0 : 0 < feedDen ψ₀ (z t).C := by linarith [hfd t (hIo t ht)]
    exact mul_nonneg (hε2 t) (div_nonneg hV0 hm0.le)
  have hanti : (z SD).V ≤ 0 → AntitoneOn (fun s ↦ (z s).Θ) (Icc SD S) := fun hV0 ↦ by
    apply antitoneOn_of_deriv_nonpos (convex_Icc SD S) hΘc hΘdiff
    intro t ht
    rw [hderivΘ t ht]; rw [hint] at ht
    rw [hVconst t (hIo t ht)]
    have hm0 : 0 < feedDen ψ₀ (z t).C := by linarith [hfd t (hIo t ht)]
    exact mul_nonpos_of_nonneg_of_nonpos (hε2 t) (div_nonpos_of_nonpos_of_nonneg hV0 hm0.le)
  have hΦmono : MonotoneOn (fun s ↦ (z s).Φ) (Icc SD S) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc SD S) hΦc hΦdiff
    rw [hint]; intro t ht
    rw [(hΦd t ht).deriv]
    obtain ⟨-, -, h0, hle⟩ := hhold t ht
    have hε1 : 0 ≤ 1 + d.ε₁ t := by linarith [neg_abs_le (d.ε₁ t), (heps t).1]
    have hsin : 0 ≤ Real.sin (ψ₀ * p t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_gt_three])
    exact mul_nonneg hε1 (div_nonneg hsin hψ.le)
  refine ⟨hVconst, hdrift, hmono, hanti, hhold, hΦmono, ?_⟩
  intro r hr hΘ0 hVr s hs
  have hsSD : 0 ≤ s - SD := by linarith [hs.1]
  rcases le_or_gt 0 ((z SD).V) with hV0 | hV0
  · have h := hmono hV0 ⟨le_rfl, hSDS⟩ hs hs.1
    have : 0 ≤ 1.002 * r * (s - SD) * (z SD).Θ := by positivity
    simp only at h
    nlinarith
  · have hd := (abs_le.1 (hdrift s hs)).1
    have habs : |(z SD).V| ≤ r * (z SD).Θ := by rw [abs_of_neg hV0]; linarith
    have : 1.002 * |(z SD).V| * (s - SD) ≤ 1.002 * (r * (z SD).Θ) * (s - SD) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by norm_num)) hsSD
    nlinarith

/-- For a pair `Θ' = α V`, `V' = q Θ` with `0 ≤ α ≤ P` and `-Q ≤ q ≤ 0` on `[a, b]`, `V` decreases,
`Θ ≤ (1 + P A L) Θ(a)`, and `V` stays above `-Q (1 + P A L) L Θ(a)`, which a dip `δ Θ(a) ≤ Θ(b)`
turns into a floor relative to `Θ(b)`. -/
private theorem growing_H1R_along_s_asm_6_aux_ratioFloor (Θ V α q : ℝ → ℝ)
    (a b P Q A L δ : ℝ) (hab : a ≤ b)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hL : b - a ≤ L) (hδ : 0 < δ)
    (hΘc : ContinuousOn Θ (Icc a b)) (hVc : ContinuousOn V (Icc a b))
    (hΘd : ∀ t ∈ Ioo a b, HasDerivAt Θ (α t * V t) t)
    (hVd : ∀ t ∈ Ioo a b, HasDerivAt V (q t * Θ t) t)
    (hα : ∀ t ∈ Ioo a b, 0 ≤ α t ∧ α t ≤ P) (hq : ∀ t ∈ Ioo a b, -Q ≤ q t ∧ q t ≤ 0)
    (hΘpos : ∀ t ∈ Icc a b, 0 < Θ t) (hVa : 0 ≤ V a) (hVA : V a ≤ A * Θ a) (hdip : δ * Θ a ≤ Θ b) :
    AntitoneOn V (Icc a b) ∧
    (∀ t ∈ Icc a b, Θ t ≤ (1 + P * A * L) * Θ a) ∧
    (∀ t ∈ Icc a b, -(Q * (1 + P * A * L) * L) * Θ a ≤ V t) ∧
    -(Q * (1 + P * A * L) * L / δ) * Θ b ≤ V b := by
  have hΘa : 0 < Θ a := hΘpos a ⟨le_rfl, hab⟩
  have hL0 : 0 ≤ L := by linarith
  have hint : interior (Icc a b) = Ioo a b := interior_Icc
  have hIo : ∀ t ∈ Ioo a b, t ∈ Icc a b := fun t ht ↦ ⟨ht.1.le, ht.2.le⟩
  have hVdiff : DifferentiableOn ℝ V (interior (Icc a b)) := by
    rw [hint]; exact fun t ht ↦ (hVd t ht).differentiableAt.differentiableWithinAt
  have hΘdiff : DifferentiableOn ℝ Θ (interior (Icc a b)) := by
    rw [hint]; exact fun t ht ↦ (hΘd t ht).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn V (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hVc hVdiff
    rw [hint]; intro t ht
    rw [(hVd t ht).deriv]
    nlinarith [(hq t ht).2, (hΘpos t (hIo t ht)).le]
  have hVle : ∀ t ∈ Icc a b, V t ≤ A * Θ a := fun t ht ↦ (hanti ⟨le_rfl, hab⟩ ht ht.1).trans hVA
  have hΘup : ∀ t ∈ Icc a b, Θ t ≤ (1 + P * A * L) * Θ a := by
    intro t ht
    have h := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hΘc hΘdiff (C := P * A * Θ a) ?_ a
        ⟨le_rfl, hab⟩ t ht ht.1
    · have hta : t - a ≤ L := by linarith [ht.2]
      have h2 : P * A * Θ a * (t - a) ≤ P * A * Θ a * L :=
        mul_le_mul_of_nonneg_left hta (by positivity)
      nlinarith
    · rw [hint]; intro s hs
      rw [(hΘd s hs).deriv]
      obtain ⟨hα0, hαP⟩ := hα s hs
      rcases le_or_gt 0 (V s) with hv | hv
      · calc α s * V s ≤ P * (A * Θ a) := mul_le_mul hαP (hVle s (hIo s hs)) hv hP
          _ = P * A * Θ a := by ring
      · have h1 : α s * V s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα0 hv.le
        have h2 : 0 ≤ P * A * Θ a := by positivity
        linarith
  have hVlo : ∀ t ∈ Icc a b, -(Q * (1 + P * A * L) * L) * Θ a ≤ V t := by
    intro t ht
    have h := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hVc hVdiff
        (C := -(Q * (1 + P * A * L) * Θ a)) ?_
      a ⟨le_rfl, hab⟩ t ht ht.1
    · have hta : t - a ≤ L := by linarith [ht.2]
      have hK : 0 ≤ Q * (1 + P * A * L) * Θ a := by positivity
      have h2 := mul_le_mul_of_nonneg_left hta hK
      nlinarith
    · rw [hint]; intro s hs
      rw [(hVd s hs).deriv]
      obtain ⟨hqQ, -⟩ := hq s hs
      have hΘs := hΘup s (hIo s hs)
      have hΘs0 := (hΘpos s (hIo s hs)).le
      have h1 : -Q * Θ s ≤ q s * Θ s := mul_le_mul_of_nonneg_right hqQ hΘs0
      have h2 : -Q * ((1 + P * A * L) * Θ a) ≤ -Q * Θ s :=
        mul_le_mul_of_nonpos_left hΘs (by linarith)
      linarith
  refine ⟨hanti, hΘup, hVlo, ?_⟩
  have hb := hVlo b ⟨hab, le_rfl⟩
  have hΘab : Θ a ≤ Θ b / δ := by rw [le_div_iff₀ hδ, mul_comm]; exact hdip
  have hK : 0 ≤ Q * (1 + P * A * L) * L := by positivity
  calc -(Q * (1 + P * A * L) * L / δ) * Θ b = -(Q * (1 + P * A * L) * L) * (Θ b / δ) := by ring
    _ ≤ -(Q * (1 + P * A * L) * L) * Θ a := mul_le_mul_of_nonpos_left hΘab (by linarith)
    _ ≤ V b := hb

/-- For `0 < ψ ≤ 1/100` the numerical propagator constant of a growing layer lies between 1 and
`1000/ψ²`. -/
theorem growing_H1R_along_s_asm_6_aux_KR31 (ψ : ℝ) (hψ : 0 < ψ) (hψ1 : ψ ≤ 1 / 100) :
    1 ≤ Real.exp 3 * ((Real.sqrt 2 * ((0.34 / ψ) / 0.6)) *
      (Real.exp (max (1.35 * ψ ^ 2 / ψ ^ 2) 0.36 * 1.62) / (ψ * (1 - 0.47)))) ∧
    Real.exp 3 * ((Real.sqrt 2 * ((0.34 / ψ) / 0.6)) *
      (Real.exp (max (1.35 * ψ ^ 2 / ψ ^ 2) 0.36 * 1.62) / (ψ * (1 - 0.47)))) < 1000 / ψ ^ 2 := by
  have hmax : max (1.35 * ψ ^ 2 / ψ ^ 2) 0.36 = 1.35 := by
    rw [mul_div_assoc, div_self (pow_ne_zero 2 hψ.ne'), mul_one]; exact max_eq_left (by norm_num)
  rw [hmax]
  have hden : 0 < ψ * (1 - 0.47) := mul_pos hψ (by norm_num)
  have he3 : Real.exp 3 ≤ 20.1 := by cega
  have he216 : Real.exp (1.35 * 1.62) ≤ 20.1 := (Real.exp_le_exp.2 (by norm_num)).trans he3
  have hs2 : Real.sqrt 2 ≤ 1.5 :=
    calc Real.sqrt 2 ≤ Real.sqrt (1.5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1.5 := Real.sqrt_sq (by norm_num)
  constructor
  · have h1 : 1 ≤ Real.sqrt 2 := by norm_num
    have h2 : 1 ≤ 0.34 / ψ / 0.6 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 0.6), le_div_iff₀ hψ]
      calc 1 * 0.6 * ψ ≤ 1 * 0.6 * (1 / 100) := mul_le_mul_of_nonneg_left hψ1 (by norm_num)
        _ ≤ 0.34 := by norm_num
    have hden1 : ψ * (1 - 0.47) ≤ 1 :=
      calc ψ * (1 - 0.47) ≤ (1 / 100) * 1 := mul_le_mul hψ1 (by norm_num)
            (by norm_num) (by norm_num)
        _ ≤ 1 := by norm_num
    have h3 : 1 ≤ Real.exp (1.35 * 1.62) / (ψ * (1 - 0.47)) := by
      rw [le_div_iff₀ hden, one_mul]; exact hden1.trans (Real.one_le_exp (by norm_num))
    have h4 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
    have h123 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    exact one_le_mul_of_one_le_of_one_le h4 h123
  · calc Real.exp 3 * (Real.sqrt 2 * (0.34 / ψ / 0.6) * (Real.exp (1.35 * 1.62) / (ψ * (1 - 0.47))))
        ≤ 20.1 * (1.5 * (0.34 / ψ / 0.6) * (20.1 / (ψ * (1 - 0.47)))) := by gcongr
      _ = (20.1 * 1.5 * 0.34 * 20.1 / (0.6 * (1 - 0.47))) / ψ ^ 2 := by field_simp
      _ < 1000 / ψ ^ 2 := div_lt_div_of_pos_right (by norm_num) (by positivity)

/-- Gluing two dip bounds: if `Θ` drops by at most `δ` on `[a, b]` and by at most `ρ` on `[b, c]`,
it drops by at most the factor `(1 - δ)(1 - ρ)` on `[a, c]`. -/
private theorem growing_H1R_along_s_asm_6_aux_dipGlue (Θ : ℝ → ℝ) (a b c δ ρ : ℝ) (hbc : b ≤ c)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hpos : ∀ s ∈ Icc a c, 0 ≤ Θ s)
    (hdip : ∀ s₁ s₂ : ℝ, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b → (1 - δ) * Θ s₁ ≤ Θ s₂)
    (hfloor : ∀ s ∈ Icc b c, (1 - ρ) * Θ b ≤ Θ s)
    (hmono : MonotoneOn Θ (Icc b c) ∨ AntitoneOn Θ (Icc b c)) :
    ∀ s₁ s₂ : ℝ, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ c → (1 - δ) * (1 - ρ) * Θ s₁ ≤ Θ s₂ := by
  have h1δ : 0 ≤ 1 - δ := by linarith
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  intro s₁ s₂ h1 h12 h2c
  have hΘ1 : 0 ≤ Θ s₁ := hpos s₁ ⟨h1, h12.trans h2c⟩
  rcases le_or_gt s₂ b with h2b | h2b
  · have h := hdip s₁ s₂ h1 h12 h2b
    have h' : (1 - δ) * (1 - ρ) * Θ s₁ ≤ (1 - δ) * Θ s₁ := by nlinarith [mul_nonneg h1δ hΘ1]
    linarith
  · rcases le_or_gt s₁ b with h1b | h1b
    · have hA := hdip s₁ b h1 h1b le_rfl
      have hB := hfloor s₂ ⟨h2b.le, h2c⟩
      have hA' := mul_le_mul_of_nonneg_left hA h1ρ
      nlinarith
    · have hs1' : s₁ ∈ Icc b c := ⟨h1b.le, h12.trans h2c⟩
      have hs2' : s₂ ∈ Icc b c := ⟨h1b.le.trans h12, h2c⟩
      rcases hmono with hm | hm
      · have h := hm hs1' hs2' h12
        have hfac : (1 - δ) * (1 - ρ) * Θ s₁ ≤ 1 * Θ s₁ := by
          apply mul_le_mul_of_nonneg_right _ hΘ1
          nlinarith
        linarith
      · have hB := hfloor s₂ hs2'
        have hA : Θ s₁ ≤ Θ b := hm ⟨le_rfl, hbc⟩ hs1' h1b.le
        have hA' := mul_le_mul_of_nonneg_left hA h1ρ
        nlinarith [mul_nonneg h1ρ hΘ1]

/-- In the over-tilt with angle in `[0, 1/2]` and over-tilt factor in `[1, 1.33]`, the dressed
torque `(1 + e) torque` lies in `[-0.3305, 0]`. -/
private theorem growing_H1R_along_s_asm_6_aux_otTorque (ψ₀ p C e : ℝ) (hψ : 0 < ψ₀)
    (h0 : 0 ≤ ψ₀ * p)
    (h1 : ψ₀ * p ≤ 1 / 2)
    (hβ1 : 1 ≤ BoussinesqBlowup.overTilt ψ₀ p C) (hβ2 : BoussinesqBlowup.overTilt ψ₀ p C ≤ 1.33)
    (he : |e| ≤ 0.0015) :
    -0.3305 ≤ (1 + e) * BoussinesqBlowup.torque ψ₀ p C ∧
    (1 + e) * BoussinesqBlowup.torque ψ₀ p C ≤ 0 := by
  have hcos : 0 < Real.cos (ψ₀ * p) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hcos1 : Real.cos (ψ₀ * p) ≤ 1 := Real.cos_le_one _
  rw [ReducedSystem.hab_h1_signs_torque_aux _ _ _ hψ.ne' hcos.ne']
  obtain ⟨he1, he2⟩ := abs_le.1 he
  have hA : 0 ≤ 1 + e := by linarith
  have hX : 0 ≤ (1 + e) * Real.cos (ψ₀ * p) := mul_nonneg hA hcos.le
  have hX' : (1 + e) * Real.cos (ψ₀ * p) ≤ 1.0015 :=
    calc (1 + e) * Real.cos (ψ₀ * p) ≤
          1.0015 * 1 := mul_le_mul (by linarith) hcos1 hcos.le (by norm_num)
      _ = 1.0015 := by ring
  have hY : 1 - BoussinesqBlowup.overTilt ψ₀ p C ≤ 0 := by linarith
  have hY' : -(0.33 : ℝ) ≤ 1 - BoussinesqBlowup.overTilt ψ₀ p C := by linarith
  have hassoc : (1 + e) * (Real.cos (ψ₀ * p) * (1 - BoussinesqBlowup.overTilt ψ₀ p C)) =
      ((1 + e) * Real.cos (ψ₀ * p)) * (1 - BoussinesqBlowup.overTilt ψ₀ p C) := by ring
  rw [hassoc]
  constructor
  · have hk := mul_nonneg (sub_nonneg.2 hX') (neg_nonneg.2 hY)
    nlinarith [mul_le_mul_of_nonneg_left hY' hX]
  · exact mul_nonpos_of_nonneg_of_nonpos hX hY

/-- Over a segment of slow length at most `1.558` with over-tilt factor in `[1, 1.33]` and
`0 ≤ V ≤ 0.3015 Θ` at the start, the drive at the end is at least `-1.33 Θ`. -/
theorem growing_H1R_along_s_asm_6_aux_landingRatio (ψ₀ : ℝ) (hψ : 0 < ψ₀)
    (hψ1 : ψ₀ ≤ 1 / 100)
    (d : ReducedSystem.Dressing)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (pf : ℝ → ℝ) (z : ℝ → St) (a b : ℝ) (hab : a ≤ b) (hlen : b - a ≤ 1.558)
    (hsol : ReducedSystem.SolvesDressedRs ψ₀ d pf z a b)
    (hctl : ∀ s ∈ Ioo a b, 0 ≤ ψ₀ * pf s ∧ ψ₀ * pf s ≤ 1 / 2 ∧
      1 ≤ BoussinesqBlowup.overTilt ψ₀ (pf s) (z s).C ∧
      BoussinesqBlowup.overTilt ψ₀ (pf s) (z s).C ≤ 1.33)
    (hC : ∀ s ∈ Icc a b, 0.9999 ≤ (z s).C)
    (hΘ : ∀ s ∈ Icc a b, 0 < (z s).Θ) (hVa : 0 ≤ (z a).V) (hVA : (z a).V ≤ 0.3015 * (z a).Θ)
    (hdip : 0.57 * (z a).Θ ≤ (z b).Θ) :
    -(1.33 * (z b).Θ) ≤ (z b).V := by
  obtain ⟨hzc, hzd⟩ := hsol
  have hΘc : ContinuousOn (fun s ↦ (z s).Θ) (Icc a b) := (continuous_apply 2).comp_continuousOn hzc
  have hVc : ContinuousOn (fun s ↦ (z s).V) (Icc a b) := (continuous_apply 3).comp_continuousOn hzc
  have hΘd : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ (z s).Θ) (((1 + d.ε₂ t) / feedDen ψ₀ (z t).C) * (z t).V) t :=
    fun t ht ↦ (((hasDerivAt_pi.1 (hzd t ht)) 2).congr_deriv
      (growing_H1R_along_s_asm_6_aux_fieldAt ψ₀ d t (pf t) (z t)).2.2.1).congr_deriv (by ring)
  have hVd : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ (z s).V)
      (((1 + d.ε₃ t) * BoussinesqBlowup.torque ψ₀ (pf t) (z t).C) * (z t).Θ) t :=
    fun t ht ↦ (((hasDerivAt_pi.1 (hzd t ht)) 3).congr_deriv
      (growing_H1R_along_s_asm_6_aux_fieldAt ψ₀ d t (pf t) (z t)).2.2.2).congr_deriv (by ring)
  have hα : ∀ t ∈ Ioo a b, 0 ≤ (1 + d.ε₂ t) / feedDen ψ₀ (z t).C ∧
      (1 + d.ε₂ t) / feedDen ψ₀ (z t).C ≤ 1.002 := by
    intro t ht
    have hm : 0.9998 ≤ feedDen ψ₀ (z t).C := by
      unfold feedDen; nlinarith [hC t ⟨ht.1.le, ht.2.le⟩, sq_nonneg ψ₀]
    have hm0 : 0 < feedDen ψ₀ (z t).C := by linarith
    obtain ⟨he1, he2⟩ := abs_le.1 (heps t).2.1
    refine ⟨div_nonneg (by linarith) hm0.le, ?_⟩
    rw [div_le_iff₀ hm0]; nlinarith
  have hq : ∀ t ∈ Ioo a b, -0.3305 ≤ (1 + d.ε₃ t) * BoussinesqBlowup.torque ψ₀ (pf t) (z t).C ∧
      (1 + d.ε₃ t) * BoussinesqBlowup.torque ψ₀ (pf t) (z t).C ≤ 0 := fun t ht ↦ by
    obtain ⟨h0, h1, hb1, hb2⟩ := hctl t ht
    exact growing_H1R_along_s_asm_6_aux_otTorque ψ₀ (pf t) (z t).C (d.ε₃ t) hψ h0 h1 hb1
        hb2 (heps t).2.2
  obtain ⟨-, -, -, hend⟩ :=
    growing_H1R_along_s_asm_6_aux_ratioFloor (fun s ↦ (z s).Θ) (fun s ↦ (z s).V)
    (fun t ↦ (1 + d.ε₂ t) / feedDen ψ₀ (z t).C) (fun t ↦
      (1 + d.ε₃ t) * BoussinesqBlowup.torque ψ₀ (pf t) (z t).C)
    a b 1.002 0.3305 0.3015 1.558 0.57 hab (by norm_num) (by norm_num) (by norm_num)
      hlen (by norm_num)
    hΘc hVc hΘd hVd hα hq hΘ hVa hVA hdip
  have hΘb := hΘ b ⟨hab, le_rfl⟩
  nlinarith

/-- Identification of the recipe coefficient `a_c` of layer `k + 1` with the dressed coefficient
`aOf`, rescaled by the level scale, `ϖ_k`, `ψ₀` and the background rate, given the formula of the
ring recipe for `a_c`. -/
private theorem growing_H1R_along_s_asm_6_aux_acIdent {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : TowerData g κc Pr) (k : ℕ) (s : ℝ)
    (R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s))
    (hKR : T'.IsKinOnRing (k + 1) s R) (d : ReducedSystem.Dressing)
    (hψ : 0 < T'.pl.psi0 (k + 1)) (hlam : 0 < T'.pl.levelScale k) (hϖ : 0 < T'.pl.varpiS k)
    (hσB : 0 < (T'.nbg (k + 1) s).sigma κc)
    (hAfl : (T'.nbg (k + 1) s).Aflat = T'.pl.Aflat4 (k + 1))
    (t : ℝ) (ht : t ∈ Icc (T'.pl.tIn (k + 1)) s)
    (hconj : T'.conjFactor (k + 1) t = Real.exp ((T'.nbg (k + 1) s).imu t))
    (hid : 1 + d.ε₂ (T'.pl.slow k t) =
      Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) * T'.conjFactor (k + 1) t *
        (-(inner ℝ (perp (T'.pl.xiN (k + 1) t)) ((T'.nbg (k + 1) t).G t)) /
          (‖T'.pl.xiN (k + 1) t‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
        feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k t) /
          (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * T'.pl.varpiS k)) :
    R.ac t =
      (T'.pl.levelScale k * T'.pl.varpiS k / (T'.pl.psi0 (k + 1) * (T'.nbg (k + 1) s).sigma κc)) *
      ReducedSystem.aOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
        (T'.pl.manStart (k + 1)) d
        (T'.pl.zOf k) t := by
  have hψ0 : T'.pl.psi0 (k + 1) ≠ 0 := hψ.ne'
  have hϖ0 : T'.pl.varpiS k ≠ 0 := hϖ.ne'
  have hlam0 : T'.pl.levelScale k ≠ 0 := hlam.ne'
  have hσ : (T'.nbg (k + 1) s).sigma κc = Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) := by
    unfold Layer.Background.sigma; rw [hAfl]
  have hsq0 : Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) ≠ 0 := by rw [← hσ]; exact hσB.ne'
  have hTh : (T'.nbg (k + 1) s).Th t = (T'.nbg (k + 1) t).Th t := by
    funext x
    change T'.GamFlat (k + 1) (min t s)
        (T'.nodeRel (k + 1) (max (min t s) (T'.pl.tIn (k + 1))) + x) =
      T'.GamFlat (k + 1) (min t t) (T'.nodeRel (k + 1) (max (min t t) (T'.pl.tIn (k + 1))) + x)
    rw [min_eq_left ht.2, min_self]
  have hG : (T'.nbg (k + 1) s).G t = (T'.nbg (k + 1) t).G t := by
    unfold Layer.Background.G; rw [hTh]
  have hx : Layer.xiN R.Xt t = T'.pl.xiN (k + 1) t := (hKR.xiN_eq t ht).symm
  have h1 : R.ad t = Layer.aCoef (T'.nbg (k + 1) s).toBackground R.Xt t := (hKR.exact t ht).1
  have ha0 : R.ad t = -(inner ℝ (perp (T'.pl.xiN (k + 1) t)) ((T'.nbg (k + 1) t).G t)) /
      (‖T'.pl.xiN (k + 1) t‖ ^ 2 * T'.pl.Aflat4 (k + 1)) := by
    rw [h1]; unfold Layer.aCoef; rw [hx, hG, hAfl]
  have hsl : T'.pl.slow k t = T'.pl.varpiS k * (t - T'.pl.manStart (k + 1)) := rfl
  have e1 : T'.pl.psi0 (k + 1) * (T'.pl.varpiS k / T'.pl.psi0 (k + 1)) = T'.pl.varpiS k := by
    field_simp
  have hslow : ReducedSystem.slowOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
      (T'.pl.manStart (k + 1)) t = T'.pl.slow k t := by
    unfold ReducedSystem.slowOf; rw [e1, hsl]
  have hof : T'.pl.ofSlow k (T'.pl.slow k t) = t := by
    unfold Tower.TowerData.ofSlow; rw [hsl, mul_div_cancel_left₀ _ hϖ0]; ring
  have hzC : (T'.pl.zOf k (T'.pl.slow k t)).C = T'.pl.childC k t := by
    simp [Tower.TowerData.zOf, St.C, hof]
  have hRHS : ReducedSystem.aOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
      (T'.pl.manStart (k + 1)) d (T'.pl.zOf k) t =
      (1 + d.ε₂ (T'.pl.slow k t)) *
        (T'.pl.psi0 (k + 1) ^ 2 / feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k t)) := by
    unfold ReducedSystem.aOf; rw [hslow, hzC]
  have hfd : feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k t) ≠ 0 := by
    have : 0 < feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k t) := by unfold feedDen; positivity
    exact this.ne'
  unfold Layer.NodeRecipeKin.ac
  rw [ha0, ← hconj, hRHS, hid, hσ]
  generalize -(inner ℝ (perp (T'.pl.xiN (k + 1) t)) ((T'.nbg (k + 1) t).G t)) /
      (‖T'.pl.xiN (k + 1) t‖ ^ 2 * T'.pl.Aflat4 (k + 1)) = X
  field_simp

set_option maxHeartbeats 800000 in
-- 307178 heartbeats: 46 `linarith`, 39 `norm_num`; 662-line proof, 67-line statement
/-- Main propagator bound of the growing layer: along the run, for `t_k ≤ s' ≤ u ≤ s`,
`‖R̃(u, s')‖ growth(s') ≤ e³ K growth(u)` with an explicit constant `K` built from `ψ₀`. -/
theorem growing_H1R_along_s_bh_1_aux_mainR {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (hW : LandingWindowsW) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cn : ℝ → ℝ) (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (c : Tower.ControlMember Tower.flatScheme)
    (hcD : c.D ≤ rbD2)
    (βnext Λnext aPrevNext t₁ : ℝ) (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
    (htkms : T.pl.t k ≤ T'.pl.manStart (k + 1))
    (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ8 : T'.pl.psi0 (k + 1) ≤ 1 / 800)
    (hΘ₀ : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
        (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl sv)
        (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 → T'.pl.ofSlow k sv ≤ t₁ → 1 ≤ sv)
    (d : ReducedSystem.Dressing) (hd1 : d.IsC1) (hRB : d.InRealizedBigBox)
    (hsol : T'.pl.manStart (k + 1) ≤ t₁ → ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d
      (fun s ↦ T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1)) (T'.pl.zOf k) 0
        (T'.pl.slow k t₁))
    (hland : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
        (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
      BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl sv)
        (T'.pl.childC k (T'.pl.ofSlow k sv)) = 1 → T'.pl.slow k t₁ ≤ sv + c.D + 1 / 20)
    (hCpost : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) t₁,
      (∃ s' ∈ Icc 0 (T'.pl.slow k u),
        BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s')
        (T'.pl.childC k (T'.pl.ofSlow k s')) = 1) →
      T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) ≤ T'.pl.childC k u)
    (hgrowth : ∀ u ∈ Icc (T.pl.t k) t₁, 0 < T'.pl.growth (k + 1) u)
    (hls : 0.95 ≤ T'.pl.levelScale k ∧ T'.pl.levelScale k ≤ 1.014)
    (hw : 0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
      T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
      T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1)) ≤ 3 / 2)
    (s : ℝ) (hs : s ∈ Icc (T.pl.t k) t₁)
    (hσB : 0.9936 * (T'.pl.varpiS k / T'.pl.psi0 (k + 1)) ≤ (T'.nbg (k + 1) s).sigma κc ∧
      (T'.nbg (k + 1) s).sigma κc ≤ 1.006 * (T'.pl.varpiS k / T'.pl.psi0 (k + 1)))
    (hμ : ContinuousOn (T'.nbg (k + 1) s).mu (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ))
    (hburn : T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc ≤ T'.pl.manStart (k + 1))
    (hwinWG : ∀ u ∈ Icc (T.pl.t k) (min s (T'.pl.manStart (k + 1))),
      T'.pl.whatD (k + 1) u ≤ (0.32 / T'.pl.psi0 (k + 1)) * T'.pl.growth (k + 1) u ∧
      (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc ≤ u → 0.619 * T'.pl.growth (k + 1) u ≤
        T'.pl.whatD (k + 1) u))
    (R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s))
    (hKR : T'.IsKinOnRing (k + 1) s R)
    (hcont : ContinuousOn R.ac (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ) ∧
      ContinuousOn R.bc (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ))
    (hrows : ∀ u ∈ Icc (T.pl.t k) (min s (T'.pl.manStart (k + 1))), 0 < R.ac u ∧ 0 < R.bc u ∧
      (u ≤ T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc → R.ac u ≤ 3 / 2 ∧ |R.bc u| ≤ 3 / 2))
    (hAfl : (T'.nbg (k + 1) s).Aflat = T'.pl.Aflat4 (k + 1))
    (hconj : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) s, T'.conjFactor (k + 1) u =
      Real.exp ((T'.nbg (k + 1) s).imu u))
    (hfeed : T'.pl.manStart (k + 1) ≤ t₁ → ∀ σ ∈ Ioc 0 (T'.pl.slow k t₁), 1 + d.ε₂ σ =
      Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) * T'.conjFactor (k + 1) (T'.pl.ofSlow k σ) *
        (-(inner ℝ (perp (T'.pl.xiN (k + 1) (T'.pl.ofSlow k σ)))
          ((T'.nbg (k + 1) (T'.pl.ofSlow k σ)).G (T'.pl.ofSlow k σ))) /
          (‖T'.pl.xiN (k + 1) (T'.pl.ofSlow k σ)‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
        feedDen (T'.pl.psi0 (k + 1)) (T'.pl.childC k (T'.pl.ofSlow k σ)) /
          (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * T'.pl.varpiS k)) :
    ∀ s' ∈ Icc (T.pl.t k) s, ∀ u ∈ Icc s' s,
      ‖R.Rtil u s'‖ * R.growth s' ≤
        Real.exp 3 * ((Real.sqrt 2 * ((0.34 / T'.pl.psi0 (k + 1)) / 0.6)) *
          (Real.exp (max (1.35 * T'.pl.psi0 (k + 1) ^ 2 / T'.pl.psi0 (k + 1) ^ 2) 0.36 * 1.62) /
            (T'.pl.psi0 (k + 1) * (1 - 0.47)))) * R.growth u := by
  have hψ100 : T'.pl.psi0 (k + 1) ≤ 1 / 100 := hψ8.trans (by norm_num)
  have hψpos := hψ₀
  have hψ1 := hψ100
  have hKc := growing_H1R_along_s_asm_6_aux_KR31 _ hψpos hψ1
  obtain ⟨hAg, -, -, -, -, -, -, -, -, -, _, -, -, -, hpropag, _, -⟩ := id hrun
  have htk' : T'.pl.t k = T.pl.t k := (hAg.pl.times k le_rfl).1
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by cas
  have hBtIn : (T'.nbg (k + 1) s).tIn = T.pl.t k := htIn
  have hBτ : (T'.nbg (k + 1) s).τ = s := rfl
  have hσq : 0 < T'.pl.varpiS k / T'.pl.psi0 (k + 1) := div_pos hϖ hψpos
  have hσpos : 0 < (T'.nbg (k + 1) s).sigma κc := lt_of_lt_of_le (mul_pos (by norm_num) hσq) hσB.1
  have hlam0 : 0 < T'.pl.levelScale k := lt_of_lt_of_le (by norm_num) hls.1
  have hq0 : 0 < T'.pl.varpiS k / (T'.pl.psi0 (k + 1) * (T'.nbg (k + 1) s).sigma κc) :=
    div_pos hϖ (mul_pos hψpos hσpos)
  have hσlo : 0.9936 * T'.pl.varpiS k ≤ (T'.nbg (k + 1) s).sigma κc * T'.pl.psi0 (k + 1) := by
    have := hσB.1; rw [mul_div_assoc', div_le_iff₀ hψpos] at this; exact this
  have hσhi : (T'.nbg (k + 1) s).sigma κc * T'.pl.psi0 (k + 1) ≤ 1.006 * T'.pl.varpiS k := by
    have := hσB.2; rw [mul_div_assoc', le_div_iff₀ hψpos] at this; exact this
  have hq_hi : T'.pl.varpiS k / (T'.pl.psi0 (k + 1) * (T'.nbg (k + 1) s).sigma κc) ≤
      1 / 0.9936 := by
    rw [div_le_iff₀ (mul_pos hψpos hσpos)]; linarith
  have hκa0 :
      0 <
      (T'.pl.levelScale k * T'.pl.varpiS k / (T'.pl.psi0 (k + 1) * (T'.nbg (k + 1) s).sigma κc)) :=
    div_pos (mul_pos hlam0 hϖ) (mul_pos hψpos hσpos)
  have hκa_hi :
      (T'.pl.levelScale k * T'.pl.varpiS k / (T'.pl.psi0 (k + 1) * (T'.nbg (k + 1) s).sigma κc)) ≤
      1.0206 := by
    rw [mul_div_assoc]
    exact (mul_le_mul hls.2 hq_hi hq0.le (by norm_num)).trans (by norm_num)
  have hκb_eq :
      (T'.pl.varpiS k / (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * (T'.nbg (k + 1) s).sigma κc)) =
      T'.pl.varpiS k / (T'.pl.psi0 (k + 1) * (T'.nbg (k + 1) s).sigma κc) / T'.pl.levelScale k := by
    ring
  have hκb0 :
      0 <
      (T'.pl.varpiS k / (T'.pl.psi0 (k + 1) * T'.pl.levelScale k *
        (T'.nbg (k + 1) s).sigma κc)) := by rw [hκb_eq]; exact div_pos hq0 hlam0
  have hκb_hi :
      (T'.pl.varpiS k / (T'.pl.psi0 (k + 1) * T'.pl.levelScale k * (T'.nbg (k + 1) s).sigma κc)) ≤
      1.0595 := by
    rw [hκb_eq, div_le_iff₀ hlam0]
    linarith [hls.1]
  intro s' hs' u hu
  rcases eq_or_lt_of_le hs.1 with hseq | htks
  · have hu' : u = T.pl.t k := le_antisymm (hseq ▸ hu.2) (hs'.1.trans hu.1)
    have hs'' : s' = T.pl.t k := le_antisymm (hseq ▸ (hu.1.trans hu.2)) hs'.1
    have hid := (Layer.Rtil_prop R hμ).init (T.pl.t k) ⟨by rw [hBtIn], by rw [hBτ]; exact hs.1⟩
    rw [hu', hs'', hid]
    have hG0 : 0 < R.growth (T.pl.t k) := by
      rw [← (K0h_growth_eq T' (k + 1) s R hKR (T.pl.t k) ⟨by rw [htIn], hs.1⟩).1]
      exact hgrowth _ ⟨le_rfl, hs.1.trans hs.2⟩
    exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_id_le.trans hKc.1) hG0.le
  have hGW : ∀ t ∈ Icc (T.pl.t k) s, R.growth t = T'.pl.growth (k + 1) t ∧
      R.whatDc t = T'.pl.whatD (k + 1) t := fun t ht ↦ by
    have h := K0h_growth_eq T' (k + 1) s R hKR t ⟨by rw [htIn]; exact ht.1, ht.2⟩
    exact ⟨h.1.symm, h.2.symm⟩
  have hg : ∀ t ∈ Icc (T.pl.t k) (T'.nbg (k + 1) s).τ, 0 < R.growth t := fun t ht ↦ by
    rw [(hGW t ht).1]; exact hgrowth t ⟨ht.1, ht.2.trans hs.2⟩
  have hcoc : ∀ s₁ ∈ Icc (T.pl.t k) (T'.nbg (k + 1) s).τ, ∀ m ∈ Icc (T.pl.t k) (T'.nbg (k + 1) s).τ,
      ∀ u₁ ∈ Icc (T.pl.t k) (T'.nbg (k + 1) s).τ, s₁ ≤ m → m ≤ u₁ →
      R.Rtil u₁ s₁ = (R.Rtil u₁ m).comp (R.Rtil m s₁) := by
    obtain ⟨-, -, hP⟩ := hpropag (k + 1) (by omega) le_rfl
    have hc := growing_H1R_along_s_bh_1_aux_cocycle R (T'.pl.Rhat (k + 1)) (T'.pl.tIn (k + 1)) s
      (fun s₁ hs₁ t ht ↦ hKR.Rtil_eq s₁ hs₁ t ht)
      (fun s₁ hs₁ t ht ↦ by
        obtain ⟨-, -, hu1, hu2⟩ := hP s₁ ⟨hs₁.1, hs₁.2.trans hs.2⟩ t ⟨ht.1, ht.2.trans hs.2⟩
        exact ⟨hu1, hu2⟩)
    rw [htIn] at hc; exact hc
  have htb0 : T.pl.t k ≤ T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc :=
    le_add_of_nonneg_right (by positivity)
  have hburnB : ∀ v u₁ : ℝ, T.pl.t k ≤ v → v ≤ u₁ →
      u₁ ≤ min (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) (T'.nbg (k + 1) s).τ →
      ‖R.Rtil u₁ v‖ ≤ Real.exp 3 := by
    intro v u₁ hv hvu hu₁
    have hG := norm_Rtil_le_exp_of_abs_le R (T.pl.t k)
        (min (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) (T'.nbg (k + 1) s).τ) (3 / 2)
      (by rw [hBtIn]) (min_le_right _ _) hσpos.le hμ
      (fun τ hτ ↦ by
        have hτw : τ ∈ Icc (T.pl.t k) (min s (T'.pl.manStart (k + 1))) :=
          ⟨hτ.1, le_min (hτ.2.trans (min_le_right _ _))
            ((hτ.2.trans (min_le_left _ _)).trans hburn)⟩
        obtain ⟨ha0, _, hsz⟩ := hrows τ hτw
        obtain ⟨ha1, hb1⟩ := hsz (hτ.2.trans (min_le_left _ _))
        exact ⟨by rw [abs_of_pos ha0]; exact ha1, hb1⟩)
      v u₁ hv hvu hu₁
    refine hG.trans (Real.exp_le_exp.2 ?_)
    have h1 : u₁ - v ≤ 2 / (T'.nbg (k + 1) s).sigma κc := by linarith [hu₁.trans (min_le_left _ _)]
    calc (T'.nbg (k + 1) s).sigma κc * (3 / 2) * (u₁ - v) ≤ (T'.nbg (k + 1) s).sigma κc * (3 / 2) *
          (2 / (T'.nbg (k + 1) s).sigma κc) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 3 := by field_simp
  have hCW1 : (1 : ℝ) ≤ 0.34 / T'.pl.psi0 (k + 1) := by rw [le_div_iff₀ hψpos]; linarith
  have hfloorW :
      ∀ t ∈ Icc (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) (min s (T'.pl.manStart (k + 1))),
      0.6 * R.growth t ≤ R.whatDc t := fun t ht ↦ by
    have ht' : t ∈ Icc (T.pl.t k) (min s (T'.pl.manStart (k + 1))) := ⟨htb0.trans ht.1, ht.2⟩
    have hts : t ∈ Icc (T.pl.t k) s := ⟨ht'.1, ht'.2.trans (min_le_left _ _)⟩
    rw [(hGW t hts).1, (hGW t hts).2]
    have h1 := (hwinWG t ht').2 ht.1
    have hGp := hgrowth t ⟨hts.1, hts.2.trans hs.2⟩
    linarith
  have hcapW : ∀ t ∈ Icc (T.pl.t k) (min s (T'.pl.manStart (k + 1))), R.whatDc t ≤
      0.34 / T'.pl.psi0 (k + 1) * R.growth t := fun t ht ↦ by
    have hts : t ∈ Icc (T.pl.t k) s := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    rw [(hGW t hts).1, (hGW t hts).2]
    have h1 := (hwinWG t ht).1
    have hGp := hgrowth t ⟨hts.1, hts.2.trans hs.2⟩
    have h2 : 0.32 / T'.pl.psi0 (k + 1) ≤ 0.34 / T'.pl.psi0 (k + 1) :=
      div_le_div_of_nonneg_right (by norm_num) hψpos.le
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hGp.le)
  rcases le_or_gt s (T'.pl.manStart (k + 1)) with hsms | hmslt
  · set tv := max (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s + 1
    have hτlt : s < tv := by
      have := le_max_right (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) s; linarith
    have hmin : min tv (T'.nbg (k + 1) s).τ = s := by rw [hBτ]; exact min_eq_right hτlt.le
    have haw : ∀ t ∈ Icc (T'.nbg (k + 1) s).tIn (min tv (T'.nbg (k + 1) s).τ), 0 ≤ R.ac t :=
      fun t ht ↦ by
        rw [hBtIn, hmin] at ht; exact (hrows t ⟨ht.1, le_min ht.2 (ht.2.trans hsms)⟩).1.le
    have hbw : ∀ t ∈ Icc (T'.nbg (k + 1) s).tIn (min tv (T'.nbg (k + 1) s).τ), 0 ≤ R.bc t :=
      fun t ht ↦ by
        rw [hBtIn, hmin] at ht; exact (hrows t ⟨ht.1, le_min ht.2 (ht.2.trans hsms)⟩).2.1.le
    have hacw : ContinuousOn R.ac (Icc (T'.nbg (k + 1) s).tIn (min tv (T'.nbg (k + 1) s).τ)) := by
      rw [hmin]; exact hcont.1
    have hbcw : ContinuousOn R.bc (Icc (T'.nbg (k + 1) s).tIn (min tv (T'.nbg (k + 1) s).τ)) := by
      rw [hmin]; exact hcont.2
    have hWnn : ∀ τ ∈ Icc (T'.nbg (k + 1) s).tIn (min tv (T'.nbg (k + 1) s).τ), 0 ≤ R.whatDc τ :=
      fun τ hτ ↦ by
        have hnn := Layer.rtil_apply_nonneg R (min tv (T'.nbg (k + 1) s).τ) (min_le_right _ _)
          hσpos.le hμ haw hbw hacw hbcw
        rw [← (Layer.Rtil_design R τ).2]; exact hnn (T'.nbg (k + 1) s).tIn τ le_rfl hτ.1 hτ.2 1 0
    have hmono := growing_H1R_along_s_bh_1_aux_growthMono R (min tv (T'.nbg (k + 1) s).τ)
        (min_le_right _ _) hσpos.le hμ haw hWnn
    rw [hBtIn] at hmono
    have hfl : ∀ t ∈ Icc (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc)
        (min tv (T'.nbg (k + 1) s).τ), 0.6 * R.growth t ≤ R.whatDc t := fun t ht ↦ by
      rw [hmin] at ht; exact hfloorW t ⟨ht.1, le_min ht.2 (ht.2.trans hsms)⟩
    have hcp : ∀ t ∈ Icc (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc)
        (min tv (T'.nbg (k + 1) s).τ), R.whatDc t ≤ 0.34 / T'.pl.psi0 (k + 1) * R.growth t :=
      fun t ht ↦ by
        rw [hmin] at ht; exact hcapW t ⟨htb0.trans ht.1, le_min ht.2 (ht.2.trans hsms)⟩
    have hemp : ∀ t ∈ Icc tv (T'.nbg (k + 1) s).τ, False := fun t ht ↦
      absurd (ht.1.trans ht.2) (not_le.2 (by rw [hBτ]; exact hτlt))
    have hdurw : (T'.nbg (k + 1) s).sigma κc * T'.pl.psi0 (k + 1) *
        ((T'.nbg (k + 1) s).τ - tv) ≤ 1.62 := by
      have hneg : (T'.nbg (k + 1) s).τ - tv ≤ 0 := by rw [hBτ]; linarith
      linarith [mul_le_mul_of_nonneg_left hneg (mul_pos hσpos hψpos).le]
    have hcore3 := growing_H1R_along_s_bh_1_aux_core3 R (T'.pl.psi0 (k + 1)) (T.pl.t k)
        (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) tv 0.6 (0.34 / T'.pl.psi0 (k + 1))
      (1.35 * T'.pl.psi0 (k + 1) ^ 2) 0.36 1.62 0.47 (Real.exp 3)
      (by rw [hBtIn]) htb0 ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) hσpos hμ
        hψpos (hψ1.trans (by norm_num))
      hcoc (Real.one_le_exp (by norm_num)) hburnB hmono haw hbw hacw hbcw (by norm_num)
        (by norm_num) hCW1 hg hfl hcp (by norm_num) (by norm_num)
      (fun t ht ↦ (hemp t ht).elim) (fun t ht ↦ (hemp t ht).elim) hdurw (by norm_num)
        (fun s₁ t h1 h2 h3 ↦ (hemp s₁ ⟨h1, h2.trans h3⟩).elim)
    exact hcore3 s' u hs'.1 hu.1 hu.2
  have hms_s : (T'.pl.manStart (k + 1)) ≤ s := hmslt.le
  have hmst : (T'.pl.manStart (k + 1)) ≤ t₁ := hms_s.trans hs.2
  have hslow : ∀ t', T'.pl.slow k t' = T'.pl.varpiS k * (t' - (T'.pl.manStart (k + 1))) :=
    fun _ ↦ rfl
  have hofs : ∀ σ, T'.pl.slow k (T'.pl.ofSlow k σ) = σ := fun σ ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hsof : ∀ t', T'.pl.ofSlow k (T'.pl.slow k t') = t' := fun t' ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hofmono : ∀ a₁ a₂ : ℝ, a₁ ≤ a₂ → T'.pl.ofSlow k a₁ ≤ T'.pl.ofSlow k a₂ := fun a₁ a₂ h ↦ by
    unfold Tower.TowerData.ofSlow; linarith [div_le_div_of_nonneg_right h hϖ.le]
  have hofslt : ∀ a₁ a₂ : ℝ, a₁ < a₂ → T'.pl.ofSlow k a₁ < T'.pl.ofSlow k a₂ := fun a₁ a₂ h ↦ by
    unfold Tower.TowerData.ofSlow; linarith [div_lt_div_of_pos_right h hϖ]
  have hslowmono : ∀ a₁ a₂ : ℝ, a₁ ≤ a₂ → T'.pl.slow k a₁ ≤ T'.pl.slow k a₂ := fun a₁ a₂ h ↦ by cas
  have hof0 : T'.pl.ofSlow k 0 = (T'.pl.manStart (k + 1)) := by
    unfold Tower.TowerData.ofSlow; rw [zero_div, add_zero]
  have hslms : T'.pl.slow k (T'.pl.manStart (k + 1)) = 0 := by rw [hslow, sub_self, mul_zero]
  have hS0 : 0 ≤ (T'.pl.slow k s) := by rw [hslow]; exact mul_nonneg hϖ.le (by linarith)
  have hSt : (T'.pl.slow k s) ≤ T'.pl.slow k t₁ := hslowmono _ _ hs.2
  have hofS : T'.pl.ofSlow k (T'.pl.slow k s) = s := hsof s
  have hslowI : ∀ t ∈ Icc (T'.pl.manStart (k + 1)) s, T'.pl.slow k t ∈ Icc 0 (T'.pl.slow k s) :=
    fun t ht ↦
    ⟨by rw [← hslms]; exact hslowmono _ _ ht.1, hslowmono _ _ ht.2⟩
  have hsolS : ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun σ ↦
      T'.pl.tauTilt k (T'.pl.ofSlow k σ) / T'.pl.psi0 (k + 1)) (T'.pl.zOf k) 0 (T'.pl.slow k s) :=
    ⟨(hsol hmst).1.mono (Icc_subset_Icc_right hSt), fun σ hσ ↦
      (hsol hmst).2 σ ⟨hσ.1, hσ.2.trans_le hSt⟩⟩
  obtain ⟨sv, σv, hsv0, hreal, hz0, -, hsolpre, hbefore, hpost, -⟩ :=
    theoremHR_runDressed_aux_preCrossing K hK χ₀ hχ η Cn b T T' k c βnext Λnext aPrevNext t₁ hSR
      hrun hreg hϖ hψpos hΘ₀ hsvc
      (hψ1.trans (by norm_num)) s ⟨hms_s, hs.2⟩ d hd1 hsolS
  have hX01 : (Tower.TowerData.entryXOf (k + 1)) ∈ Icc (0 : ℝ) 1 := by
    unfold Tower.TowerData.entryXOf; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hw' : (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
      T'.pl.growth (k + 1) (T'.pl.manStart (k + 1))) ∈ Icc (0 : ℝ) (3 / 2) :=
    ⟨le_trans (by norm_num) hw.1, hw.2⟩
  have hbox : IsBoxPoint (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
      (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
      (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1))) :=
    ⟨⟨hψpos, hψ1, hX01, hw', InBox.cell_of_le hψpos hψ8 hX01.2⟩, hΘ₀⟩
  have hz0' : T'.pl.zOf k 0 = rsInit (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
      (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
      ((T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1))) * (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))) := by
    cas
  have hzC : ∀ σ, (T'.pl.zOf k σ).C = T'.pl.childC k (T'.pl.ofSlow k σ) := fun σ ↦ by rfl
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℝ, S₀ = min (T'.pl.slow k s) (sv + c.D) := ⟨_, rfl⟩
  have hS₀le : S₀ ≤ (T'.pl.slow k s) := by rw [hS₀]; exact min_le_left _ _
  have hS₀leD : S₀ ≤ sv + c.D := by rw [hS₀]; exact min_le_right _ _
  have hsvS₀ : sv ≤ (T'.pl.slow k s) → sv ≤ S₀ := fun h ↦ by
    rw [hS₀]; exact le_min h (by linarith [c.pos])
  have hS₀0 : 0 ≤ S₀ := by rw [hS₀]; exact le_min hS0 (by linarith [c.pos])
  have hminS₀sv : min S₀ sv = min (T'.pl.slow k s) sv := by
    rw [hS₀, min_assoc, min_eq_right (by linarith [c.pos] : sv ≤ sv + c.D)]
  have hS₀min : min S₀ (sv + c.D) = S₀ := min_eq_left hS₀leD
  have hS₀eq : S₀ < (T'.pl.slow k s) → S₀ = sv + c.D := fun h ↦ by
    rw [hS₀] at h ⊢; exact min_eq_right ((min_lt_iff.1 h).resolve_left (lt_irrefl _)).le
  have hhold : sv ≤ (T'.pl.slow k s) → (T'.pl.slow k s) ≤ S₀ + 1 / 20 := fun hsvS ↦ by
    obtain ⟨hbef, hcross, -⟩ := hpost hsvS
    rw [hS₀, ← min_add_add_right]
    exact le_min (by linarith) (hSt.trans (hland sv hsv0 hbef hcross))
  have hland' : sv ≤ S₀ → S₀ ≤ sv + c.D := fun _ ↦ hS₀leD
  have hCpost' : ∀ σ ∈ Icc sv (T'.pl.slow k s), T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) ≤
      (T'.pl.zOf k σ).C := by
    intro σ hσ
    obtain ⟨-, hcross, -⟩ := hpost (hσ.1.trans hσ.2)
    rw [hzC]
    refine hCpost (T'.pl.ofSlow k σ) ⟨by rw [← hof0]; exact hofmono _ _ (hsv0.le.trans hσ.1),
      (hofmono _ _ hσ.2).trans (by rw [hofS]; exact hs.2)⟩ ⟨sv,
        ⟨hsv0.le, by rw [hofs]; exact hσ.1⟩, hcross⟩
  have hpost' : sv ≤ S₀ → BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl sv)
      (T'.pl.zOf k sv).C = 1 ∧ 1 ≤ sv ∧
      σv = ReducedSystem.dressedCoastSigma (T'.pl.psi0 (k + 1)) d sv (T'.pl.zOf k sv) ∧
      (∃ Rr : ReducedSystem.DressedPreCrossingRun (T'.pl.psi0 (k + 1))
        (Tower.TowerData.entryXOf (k + 1))
        (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
        (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
          (T'.pl.manStart (k + 1))) flatControl d, Rr.x = T'.pl.zOf k ∧ Rr.sv = sv) ∧
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun σ ↦
        ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv c.D (σ - sv) (T'.pl.zOf k σ).C)
        (T'.pl.zOf k) sv (min S₀ (sv + c.D)) := by
    intro hsvS₀
    obtain ⟨-, hcross, -, hsv1, hσv, hR, -, hsolpost⟩ := hpost (hsvS₀.trans hS₀le)
    refine ⟨by rw [hzC]; exact hcross, hsv1, hσv, hR, ?_⟩
    rw [hS₀min, hS₀]; exact hsolpost
  obtain ⟨hΘpos₀, hpreΘV, hpfpre, hpfpost, hcrossF, hyF⟩ :=
    dressedPrefix_facts_at hW (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
      (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
      (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1))) hbox d hd1 hRB (T'.pl.zOf k) S₀ sv σv c.D
      hS₀0 hsv0 c.pos hcD hz0' (by rw [hminS₀sv]; exact hsolpre) (by rw [hminS₀sv]; exact hbefore)
        hpost' hland' (fun σ hσ ↦ hCpost' σ ⟨hσ.1, hσ.2.trans hS₀le⟩)
  rw [hminS₀sv] at hpreΘV hpfpre
  have heps : ∀ σ, |d.ε₁ σ| ≤ 0.0015 ∧ |d.ε₂ σ| ≤ 0.0015 ∧ |d.ε₃ σ| ≤ 0.0015 :=
    fun σ ↦ ⟨hRB.eps1 σ, hRB.eps2 σ, hRB.eps3 σ⟩
  have hC9999' : 0.9999 ≤ T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) :=
    (crossC_bounds _ hψpos hψ1).1
  have hrb : rbD2 ≤ 1.558 := by unfold rbD2; norm_num
  have hratio := ratio_band_prefix hW (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
      (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
      (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1))) hbox d hd1 hRB (T'.pl.zOf k)
    (min (T'.pl.slow k s) sv) hz0' hsolpre hbefore
  have hmin63 :
      min (T'.pl.psi0 (k + 1) * (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
        T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))) (0.63 * T'.pl.psi0 (k + 1)) =
      0.63 * T'.pl.psi0 (k + 1) :=
    min_eq_right (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hw.1 hψpos.le)
  have hOT : ∀ _ : sv ≤ (T'.pl.slow k s),
      (∀ σ ∈ Icc sv S₀, 1 ≤ ReducedSystem.flatBeta (T'.pl.psi0 (k + 1)) σv c.D (σ - sv)
        ((T'.pl.zOf k) σ).C ∧
        ReducedSystem.flatBeta (T'.pl.psi0 (k + 1)) σv c.D (σ - sv) ((T'.pl.zOf k) σ).C ≤ 1.33) ∧
      (∀ σ₁ σ₂ : ℝ, sv ≤ σ₁ → σ₁ ≤ σ₂ → σ₂ ≤ S₀ → (1 - 0.43) * ((T'.pl.zOf k) σ₁).Θ ≤
        ((T'.pl.zOf k) σ₂).Θ) ∧
      -(1.33 * ((T'.pl.zOf k) S₀).Θ) ≤ ((T'.pl.zOf k) S₀).V := by
    intro hsvS
    have hsvS₀ := hsvS₀ hsvS
    obtain ⟨-, -, hσv, ⟨Rr, hRx, hRsv⟩, hsolpost⟩ := hpost' hsvS₀
    rw [hS₀min] at hsolpost
    obtain ⟨y, hy, hzy, -⟩ := hyF hsvS₀
    have hy' : ReducedSystem.IsFlatOverTiltTrajectory (T'.pl.psi0 (k + 1))
        (ReducedSystem.dressedCoastSigma (T'.pl.psi0 (k + 1)) d Rr.sv (Rr.x Rr.sv)) c.D Rr.sv d
        (Rr.x Rr.sv) y := by
      rw [hRx, hRsv, ← hσv]; exact hy
    obtain ⟨-, hβy, hdipy⟩ :=
      overTilt_dip_floor hW (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
          (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
          (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
            (T'.pl.manStart (k + 1))) hbox d hd1 hRB Rr c.D ⟨c.pos, hcD⟩ y hy'
    rw [hRx, hRsv, ← hσv] at hβy
    rw [hRsv] at hdipy
    have hIcc : ∀ σ ∈ Icc sv S₀, σ ∈ Icc sv (sv + c.D) := fun σ hσ ↦ ⟨hσ.1, hσ.2.trans hS₀leD⟩
    have hβz : ∀ σ ∈ Icc sv S₀, 1 ≤
        ReducedSystem.flatBeta (T'.pl.psi0 (k + 1)) σv c.D (σ - sv) ((T'.pl.zOf k) σ).C ∧
        ReducedSystem.flatBeta (T'.pl.psi0 (k + 1)) σv c.D (σ - sv) ((T'.pl.zOf k) σ).C ≤
          1.33 := fun σ hσ ↦ by
      rw [hzy hσ]; exact hβy σ (hIcc σ hσ)
    have hdipz : ∀ σ₁ σ₂ : ℝ, sv ≤ σ₁ → σ₁ ≤ σ₂ → σ₂ ≤ S₀ → (1 - 0.43) * ((T'.pl.zOf k) σ₁).Θ ≤
        ((T'.pl.zOf k) σ₂).Θ := by
      intro σ₁ σ₂ h1 h2 h3
      rw [hzy ⟨h1, h2.trans h3⟩, hzy ⟨h1.trans h2, h3⟩]
      exact hdipy σ₁ σ₂ h1 h2 (h3.trans hS₀leD)
    refine ⟨hβz, hdipz, ?_⟩
    have hpf := hpfpost hsvS₀
    exact growing_H1R_along_s_asm_6_aux_landingRatio (T'.pl.psi0 (k + 1)) hψpos hψ1 d heps
      (fun σ ↦ ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv c.D
        (σ - sv) ((T'.pl.zOf k) σ).C)
        (T'.pl.zOf k) sv S₀ hsvS₀
      (by linarith [hS₀leD, hcD, hrb]) hsolpost
      (fun σ hσ ↦ by
        obtain ⟨hp0, hp1, hoβ, -⟩ := hpf σ ⟨hσ.1, hσ.2.le⟩
        have hb := hβz σ ⟨hσ.1.le, hσ.2.le⟩
        rw [hoβ]; exact ⟨hp0, hp1, hb.1, hb.2⟩)
      (fun σ hσ ↦ hC9999'.trans (hCpost' σ ⟨hσ.1, hσ.2.trans hS₀le⟩))
      (fun σ hσ ↦ hΘpos₀ σ ⟨hsv0.le.trans hσ.1, hσ.2⟩)
      (hpreΘV sv ⟨hsv0.le, by rw [min_eq_right hsvS]⟩).2
      (by
        have hr := (hratio sv ⟨hsv0.le, by rw [min_eq_right hsvS]⟩).1
        have hΘ := hΘpos₀ sv ⟨hsv0.le, hsvS₀⟩
        rwa [div_le_iff₀ hΘ] at hr)
      (by have := hdipz sv S₀ le_rfl hsvS₀ le_rfl; linarith)
  have hsol_hold : ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun σ ↦
      T'.pl.tauTilt k (T'.pl.ofSlow k σ) / T'.pl.psi0 (k + 1)) (T'.pl.zOf k) S₀ (T'.pl.slow k s) :=
    ⟨hsolS.1.mono (Icc_subset_Icc_left hS₀0), fun σ hσ ↦ hsolS.2 σ ⟨hS₀0.trans_lt hσ.1, hσ.2⟩⟩
  have hp_hold : ∀ σ ∈ Ioo S₀ (T'.pl.slow k s),
      (fun σ ↦ T'.pl.tauTilt k (T'.pl.ofSlow k σ) / T'.pl.psi0 (k + 1)) σ =
      holdControl (T'.pl.psi0 (k + 1)) ((T'.pl.zOf k) σ).C := by
    intro σ hσ
    have hSD := hS₀eq (hσ.1.trans hσ.2)
    change T'.pl.tauTilt k (T'.pl.ofSlow k σ) / T'.pl.psi0 (k + 1) = _
    rw [hreal σ ⟨hS₀0.trans hσ.1.le, hσ.2.le⟩, hzC]
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_right (not_le.2 (by linarith [hσ.1, c.pos])),
        ite_eq_right (not_le.2 (by linarith [hσ.1]))]
  have hC_hold : sv ≤ (T'.pl.slow k s) → ∀ σ ∈ Icc S₀ (T'.pl.slow k s), 0.9999 ≤
      ((T'.pl.zOf k) σ).C := fun hsvS σ hσ ↦
    hC9999'.trans (hCpost' σ ⟨(hsvS₀ hsvS).trans hσ.1, hσ.2⟩)
  have hL1 := fun hsvS : sv ≤ (T'.pl.slow k s) ↦
    growing_H1R_along_s_asm_6_aux_holdFacts (T'.pl.psi0 (k + 1)) hψpos hψ1 d heps
      (fun σ ↦ T'.pl.tauTilt k (T'.pl.ofSlow k σ) / T'.pl.psi0 (k + 1)) (T'.pl.zOf k) S₀
        (T'.pl.slow k s) hS₀le hsol_hold hp_hold (hC_hold hsvS)
  have hΘS₀ := hΘpos₀ S₀ ⟨hS₀0, le_rfl⟩
  have hholdFloor : sv ≤ T'.pl.slow k s → ∀ σ ∈ Icc S₀ (T'.pl.slow k s),
      (1 - 0.0667) * ((T'.pl.zOf k) S₀).Θ ≤ ((T'.pl.zOf k) σ).Θ := fun hsvS σ hσ ↦ by
    have h := (hL1 hsvS).2.2.2.2.2.2 1.33 (by norm_num) hΘS₀.le (hOT hsvS).2.2 σ hσ
    have hlen : σ - S₀ ≤ 1 / 20 := by linarith [hhold hsvS, hσ.2]
    have h1 : (1 - 1.002 * 1.33 * (1 / 20)) * ((T'.pl.zOf k) S₀).Θ ≤
        (1 - 1.002 * 1.33 * (σ - S₀)) * ((T'.pl.zOf k) S₀).Θ :=
      mul_le_mul_of_nonneg_right (by linarith) hΘS₀.le
    linarith
  have hΘpos : ∀ σ ∈ Icc 0 (T'.pl.slow k s), 0 < ((T'.pl.zOf k) σ).Θ := by
    intro σ hσ
    rcases le_or_gt σ S₀ with hle | hgt
    · exact hΘpos₀ σ ⟨hσ.1, hle⟩
    · have hSD := hS₀eq (hgt.trans_le hσ.2)
      have hsvS : sv ≤ (T'.pl.slow k s) := by linarith [c.pos]
      linarith [hholdFloor hsvS σ ⟨hgt.le, hσ.2⟩]
  obtain ⟨⟨-, -, _, _⟩, hslowOf, _, hii, hii', _, -, -, hiv, hiv'⟩ :=
    dressedCoeffs_ident_along_run T T' k hAg s htks R hKR hμ hϖ hψpos hlam0 hΘ₀ htkms hσpos hcont
  have hzΘ0 : (T'.pl.zOf k 0).Θ = (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1))) := by
    rw [hz0']; simp [rsInit, St.Θ]
  have hGrun : ∀ t ∈ Icc (T'.pl.manStart (k + 1)) s, R.growth t =
      (T'.pl.zOf k (T'.pl.slow k t)).Θ := fun t ht ↦ by
    rw [(hii t ht).1]
    unfold ReducedSystem.growthOf
    rw [hslowOf, hzΘ0, mul_div_assoc', mul_div_cancel_left₀ _ hΘ₀.ne']
  have hWrun : ∀ t ∈ Icc (T'.pl.manStart (k + 1)) s, R.whatDc t =
      (T'.pl.zOf k (T'.pl.slow k t)).V / (T'.pl.psi0 (k + 1) * T'.pl.levelScale k) := fun t ht ↦ by
    rw [(hii t ht).2]; unfold ReducedSystem.whatOf
    rw [hslowOf, hzΘ0, div_mul_div_comm,
        div_eq_div_iff (mul_pos hlam0 (mul_pos hψpos hΘ₀)).ne' (mul_pos hψpos hlam0).ne']; ring
  have hmstv : (T'.pl.manStart (k + 1)) ≤ (T'.pl.ofSlow k sv) := by
    rw [← hof0]; exact hofmono _ _ hsv0.le
  have hsltv : T'.pl.slow k (T'.pl.ofSlow k sv) = sv := hofs sv
  have hslow_min : ∀ t ∈ Icc (T'.pl.manStart (k + 1)) (min (T'.pl.ofSlow k sv) s), T'.pl.slow k t ∈
      Icc 0 (min (T'.pl.slow k s) sv) := fun t ht ↦
    ⟨(hslowI t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).1,
      le_min (hslowmono _ _ (ht.2.trans (min_le_right _ _)))
        (by rw [← hsltv]; exact hslowmono _ _ (ht.2.trans (min_le_left _ _)))⟩
  have hfloorM : ∀ t ∈ Icc (T'.pl.manStart (k + 1)) (min (T'.pl.ofSlow k sv) (T'.nbg (k + 1) s).τ),
      0.6 * R.growth t ≤ R.whatDc t := fun t ht ↦ by
    have ht' : t ∈ Icc (T'.pl.manStart (k + 1)) s := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have hΘ := hΘpos _ (hslowI t ht')
    have hr := (hratio _ (hslow_min t ht)).2
    rw [hmin63, le_div_iff₀ hΘ] at hr
    rw [hGrun t ht', hWrun t ht', le_div_iff₀ (mul_pos hψpos hlam0)]
    linarith [mul_le_mul_of_nonneg_right hls.2 (mul_pos hψpos hΘ).le, mul_pos hψpos hΘ]
  have hcapM : ∀ t ∈ Icc (T'.pl.manStart (k + 1)) (min (T'.pl.ofSlow k sv) (T'.nbg (k + 1) s).τ),
      R.whatDc t ≤ 0.34 / T'.pl.psi0 (k + 1) * R.growth t := fun t ht ↦ by
    have ht' : t ∈ Icc (T'.pl.manStart (k + 1)) s := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have hΘ := hΘpos _ (hslowI t ht')
    have hr := (hratio _ (hslow_min t ht)).1
    rw [div_le_iff₀ hΘ] at hr
    rw [hGrun t ht', hWrun t ht', div_le_iff₀ (mul_pos hψpos hlam0)]
    have h2 : 0.34 / T'.pl.psi0 (k + 1) * (T'.pl.zOf k (T'.pl.slow k t)).Θ *
        (T'.pl.psi0 (k + 1) * T'.pl.levelScale k) =
        0.34 * (T'.pl.levelScale k * (T'.pl.zOf k (T'.pl.slow k t)).Θ) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hψpos.ne']; ring
    rw [h2]
    linarith [mul_le_mul_of_nonneg_right hls.1 hΘ.le]
  have hGpos_era : ∀ t ∈ Icc (T.pl.t k) s, 0 < T'.pl.growth (k + 1) t :=
    fun t ht ↦ hgrowth t ⟨ht.1, ht.2.trans hs.2⟩
  have hSpos : 0 < (T'.pl.slow k s) := by rw [hslow]; exact mul_pos hϖ (by linarith)
  have hminpos : 0 < min (T'.pl.slow k s) sv := lt_min hSpos hsv0
  have hmstv' : (T'.pl.manStart (k + 1)) < (T'.pl.ofSlow k sv) := by
    rw [← hof0]; exact hofslt _ _ hsv0
  have hmin_of : T'.pl.ofSlow k (min (T'.pl.slow k s) sv) = min (T'.pl.ofSlow k sv) s := by
    rcases le_total (T'.pl.slow k s) sv with h | h
    · rw [min_eq_left h, hofS, min_eq_right (hofS.symm.trans_le (hofmono _ _ h))]
    · rw [min_eq_right h, min_eq_left ((hofmono _ _ h).trans_eq hofS)]
  have hWpos_pre : ∀ t ∈ Icc (T'.pl.manStart (k + 1)) (min (T'.pl.ofSlow k sv) s), 0 <
      R.whatDc t := fun t ht ↦ by
    have ht' : t ∈ Icc (T'.pl.manStart (k + 1)) s := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have hΘ := hΘpos _ (hslowI t ht')
    have hr := (hratio _ (hslow_min t ht)).2
    rw [hmin63, le_div_iff₀ hΘ] at hr
    have hVpos : 0 < (T'.pl.zOf k (T'.pl.slow k t)).V :=
      lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hψpos) hΘ) hr
    rw [hWrun t ht']; exact div_pos hVpos (mul_pos hψpos hlam0)
  have hWne_pre : ∀ t ∈ Ioo (T'.pl.ofSlow k 0) (T'.pl.ofSlow k (min (T'.pl.slow k s) sv)),
      T'.pl.whatD (k + 1) t ≠ 0 := fun t ht ↦ by
    rw [hof0, hmin_of] at ht
    rw [← (hii' t ⟨htkms.trans ht.1.le, ht.2.le.trans (min_le_right _ _)⟩).2]
    exact (hWpos_pre t ⟨ht.1.le, ht.2.le⟩).ne'
  have hflatc : ContinuousOn flatControl (Icc 0 (min (T'.pl.slow k s) sv)) :=
    ReducedSystem.flatStep_contDiff.continuous.continuousOn
  have hidpre := hiv' d flatControl 0 (min (T'.pl.slow k s) sv) le_rfl hminpos (min_le_left _ _) hd1
      hflatc hsolpre hGpos_era hWne_pre
  rw [hof0, hmin_of] at hidpre
  have heps2 : ∀ σ, |d.ε₂ σ| ≤ 0.0015 := hRB.eps2
  have heps3 : ∀ σ, |d.ε₃ σ| ≤ 0.0015 := hRB.eps3
  have haOf_nn : ∀ t, 0 ≤ ReducedSystem.aOf (T'.pl.psi0 (k + 1))
      (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
      (T'.pl.manStart (k + 1)) d (T'.pl.zOf k) t := fun t ↦ by
    unfold ReducedSystem.aOf
    refine mul_nonneg ?_ (div_nonneg (sq_nonneg _) (by unfold BoussinesqBlowup.feedDen; positivity))
    linarith [(abs_le.1 (heps2 (ReducedSystem.slowOf (T'.pl.psi0 (k + 1))
      (T'.pl.varpiS k / T'.pl.psi0 (k + 1)) (T'.pl.manStart (k + 1)) t))).1]
  have hslowlt : ∀ a₁ a₂ : ℝ, a₁ < a₂ → T'.pl.slow k a₁ < T'.pl.slow k a₂ := fun a₁ a₂ h ↦ by cas
  have hbOf_nn : ∀ t ∈ Ico (T'.pl.manStart (k + 1)) (min (T'.pl.ofSlow k sv) s), 0 ≤
      ReducedSystem.bOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
        (T'.pl.manStart (k + 1)) d
      flatControl (T'.pl.zOf k) t := fun t ht ↦ by
    unfold ReducedSystem.bOf
    rw [hslowOf]
    have hσI : T'.pl.slow k t ∈ Ico 0 (min (T'.pl.slow k s) sv) := by
      refine ⟨by rw [← hslms]; exact hslowmono _ _ ht.1, lt_min ?_ ?_⟩
      · exact hslowlt _ _ (lt_of_lt_of_le ht.2 (min_le_right _ _))
      · rw [← hsltv]; exact hslowlt _ _ (lt_of_lt_of_le ht.2 (min_le_left _ _))
    have hβ := hbefore _ hσI
    have hp := hpfpre _ ⟨hσI.1, hσI.2.le⟩
    have hcos : 0 < Real.cos ((T'.pl.psi0 (k + 1)) * flatControl (T'.pl.slow k t)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.1, Real.pi_gt_three],
        by linarith [hp.2, Real.pi_gt_three]⟩
    rw [ReducedSystem.hab_h1_signs_torque_aux (T'.pl.psi0 (k + 1)) (flatControl (T'.pl.slow k t))
        ((T'.pl.zOf k) (T'.pl.slow k t)).C hψpos.ne' hcos.ne']
    exact mul_nonneg (by linarith [(abs_le.1 (heps3 (T'.pl.slow k t))).1])
      (mul_nonneg hcos.le (by linarith))
  have ha : ∀ t ∈ Icc (T'.nbg (k + 1) s).tIn (min (T'.pl.ofSlow k sv) (T'.nbg (k + 1) s).τ),
      0 ≤ R.ac t := by
    intro t ht; rw [hBtIn] at ht
    rcases le_or_gt t (T'.pl.manStart (k + 1)) with htm | htm
    · exact (hrows t ⟨ht.1, le_min (ht.2.trans (min_le_right _ _)) htm⟩).1.le
    · rw [(hidpre t ⟨htm.le, ht.2⟩).1]; exact mul_nonneg hκa0.le (haOf_nn t)
  have hb : ∀ t ∈ Icc (T'.nbg (k + 1) s).tIn (min (T'.pl.ofSlow k sv) (T'.nbg (k + 1) s).τ),
      0 ≤ R.bc t := by
    have hIco : ∀ t ∈ Ico (T'.pl.manStart (k + 1)) (min (T'.pl.ofSlow k sv) s), 0 ≤
        R.bc t := fun t ht ↦ by
      rw [(hidpre t ⟨ht.1, ht.2.le⟩).2]; exact mul_nonneg hκb0.le (hbOf_nn t ht)
    have hne : (T'.pl.manStart (k + 1)) ≠ min (T'.pl.ofSlow k sv) s := (lt_min hmstv' hmslt).ne
    have hcc :
        ContinuousOn R.bc (closure (Ico (T'.pl.manStart (k + 1)) (min (T'.pl.ofSlow k sv) s))) := by
      rw [closure_Ico hne]
      exact hcont.2.mono (by rw [hBtIn, hBτ]; exact Icc_subset_Icc htkms (min_le_right _ _))
    have hcl := le_on_closure (f := fun _ ↦ (0 : ℝ))
        (g := R.bc) (fun x hx ↦ hIco x hx) continuousOn_const hcc
    intro t ht; rw [hBtIn] at ht
    rcases le_or_gt t (T'.pl.manStart (k + 1)) with htm | htm
    · exact (hrows t ⟨ht.1, le_min (ht.2.trans (min_le_right _ _)) htm⟩).2.1.le
    · exact hcl (by rw [closure_Ico hne]; exact ⟨htm.le, ht.2⟩)
  have hac :
      ContinuousOn R.ac (Icc (T'.nbg (k + 1) s).tIn
        (min (T'.pl.ofSlow k sv) (T'.nbg (k + 1) s).τ)) :=
    hcont.1.mono (Icc_subset_Icc_right (min_le_right _ _))
  have hbc :
      ContinuousOn R.bc (Icc (T'.nbg (k + 1) s).tIn
        (min (T'.pl.ofSlow k sv) (T'.nbg (k + 1) s).τ)) :=
    hcont.2.mono (Icc_subset_Icc_right (min_le_right _ _))
  have htDdef : T'.pl.slow k (T'.pl.ofSlow k S₀) = S₀ := hofs S₀
  have hdipz' : sv ≤ (T'.pl.slow k s) → ∀ σ₁ σ₂ : ℝ, sv ≤ σ₁ → σ₁ ≤ σ₂ → σ₂ ≤ (T'.pl.slow k s) →
      (1 - 0.47) * ((T'.pl.zOf k) σ₁).Θ ≤ ((T'.pl.zOf k) σ₂).Θ := by
    intro hsvS σ₁ σ₂ h1 h2 h3
    have hsvS₀ := hsvS₀ hsvS
    obtain ⟨-, hdipz, -⟩ := hOT hsvS
    obtain ⟨-, -, hmono, hanti, -, -, -⟩ := hL1 hsvS
    have hfl := hholdFloor hsvS
    have hmo : MonotoneOn (fun σ ↦ ((T'.pl.zOf k) σ).Θ) (Icc S₀ (T'.pl.slow k s)) ∨
        AntitoneOn (fun σ ↦ ((T'.pl.zOf k) σ).Θ) (Icc S₀ (T'.pl.slow k s)) :=
      (le_total 0 ((T'.pl.zOf k) S₀).V).elim (fun h ↦ Or.inl (hmono h)) (fun h ↦ Or.inr (hanti h))
    have h := growing_H1R_along_s_asm_6_aux_dipGlue (fun σ ↦ ((T'.pl.zOf k) σ).Θ) sv S₀
        (T'.pl.slow k s) 0.43 0.0667 hS₀le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun σ hσ ↦
        (hΘpos σ ⟨hsv0.le.trans hσ.1, hσ.2⟩).le) hdipz hfl hmo σ₁ σ₂ h1 h2 h3
    have hΘ1 := (hΘpos σ₁ ⟨hsv0.le.trans h1, h2.trans h3⟩).le
    linarith [h, hΘ1]
  have hot : ∀ t ∈ Icc (T'.pl.ofSlow k sv) s,
      (R.ac t ≤ 1.35 * (T'.pl.psi0 (k + 1)) ^ 2 ∧ |R.bc t| ≤ 0.36) ∧ 0 ≤ R.ac t ∧
      (∀ t' ∈ Icc t s, (1 - 0.47) * R.growth t ≤ R.growth t') := by
    intro t ht
    have hsvS : sv ≤ (T'.pl.slow k s) := by
      by_contra hlt; rw [not_le] at hlt
      have := hofslt _ _ hlt; rw [hofS] at this; exact absurd (ht.1.trans ht.2) (not_le.2 this)
    have hsvS₀ := hsvS₀ hsvS
    obtain ⟨hcross, _, _, ⟨Rr, hRx, hRsv⟩, hsolpost⟩ := hpost' hsvS₀
    rw [hS₀min] at hsolpost
    obtain ⟨_, hC9999, -, _, -, _⟩ := hcrossF hsvS₀
    obtain ⟨hβz, -, -⟩ := hOT hsvS
    have hslowt : T'.pl.slow k t ∈ Icc sv (T'.pl.slow k s) :=
      ⟨by rw [← hsltv]; exact hslowmono _ _ ht.1, hslowmono _ _ ht.2⟩
    have hdipR : ∀ t' ∈ Icc t s, (1 - 0.47) * R.growth t ≤ R.growth t' := fun t' ht' ↦ by
      rw [hGrun t ⟨hmstv.trans ht.1, ht.2⟩, hGrun t' ⟨hmstv.trans (ht.1.trans ht'.1), ht'.2⟩]
      exact hdipz' hsvS _ _ hslowt.1 (hslowmono _ _ ht'.1) (hslowmono _ _ ht'.2)
    have hpf := hpfpost hsvS₀
    have hApre : ∀ t', R.ac t' =
        (T'.pl.levelScale k * T'.pl.varpiS k / (T'.pl.psi0 (k + 1) * (T'.nbg (k + 1) s).sigma κc)) *
        ReducedSystem.aOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
          (T'.pl.manStart (k + 1)) d
        (T'.pl.zOf k) t' → (T'.pl.manStart (k + 1)) ≤ t' → t' ≤ s → sv ≤ T'.pl.slow k t' →
        R.ac t' ≤ 1.35 * (T'.pl.psi0 (k + 1)) ^ 2 := by
      intro t' hid _ h2 h3
      rw [hid]
      refine (mul_le_mul hκa_hi (?_ : _ ≤ 1.3 * T'.pl.psi0 (k + 1) ^ 2) (haOf_nn t')
        (by norm_num)).trans (by linarith [sq_nonneg (T'.pl.psi0 (k + 1))])
      unfold ReducedSystem.aOf; rw [hslowOf]
      have hC0 : 0.9999 ≤ ((T'.pl.zOf k) (T'.pl.slow k t')).C :=
        hC9999.trans (hCpost' _ ⟨h3, hslowmono _ _ h2⟩)
      have hden' : 0.9998 ≤ BoussinesqBlowup.feedDen (T'.pl.psi0 (k + 1))
          ((T'.pl.zOf k) (T'.pl.slow k t')).C := by
        unfold BoussinesqBlowup.feedDen
        linarith [mul_le_mul hC0 hC0 (by norm_num) (by linarith), sq_nonneg (T'.pl.psi0 (k + 1))]
      have he : 1 + d.ε₂ (T'.pl.slow k t') ≤ 1.0015 := by
        linarith [(abs_le.1 (heps2 (T'.pl.slow k t'))).2]
      calc _ ≤ 1.0015 * (T'.pl.psi0 (k + 1) ^ 2 / 0.9998) :=
            mul_le_mul he (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden')
              (by positivity) (by norm_num)
        _ = (1.0015 / 0.9998) * T'.pl.psi0 (k + 1) ^ 2 := by ring
        _ ≤ 1.3 * T'.pl.psi0 (k + 1) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    have htI : t ∈ Icc (T'.pl.tIn (k + 1)) s :=
      ⟨by rw [htIn]; exact htkms.trans (hmstv.trans ht.1), ht.2⟩
    have hida :
        R.ac t =
        (T'.pl.levelScale k * T'.pl.varpiS k / (T'.pl.psi0 (k + 1) * (T'.nbg (k + 1) s).sigma κc)) *
        ReducedSystem.aOf (T'.pl.psi0 (k + 1)) (T'.pl.varpiS k / T'.pl.psi0 (k + 1))
          (T'.pl.manStart (k + 1)) d
        (T'.pl.zOf k) t :=
      growing_H1R_along_s_asm_6_aux_acIdent T' k s R hKR d hψpos hlam0 hϖ hσpos hAfl t
        htI (hconj t htI)
        (by
          have hσt : T'.pl.slow k t ∈ Ioc 0 (T'.pl.slow k t₁) :=
            ⟨by rw [← hslms]; exact hslowlt _ _ (hmstv'.trans_le ht.1),
              (hslowmono _ _ ht.2).trans hSt⟩
          have h := hfeed hmst (T'.pl.slow k t) hσt
          rwa [hsof t] at h)
    refine ⟨⟨hApre t hida (hmstv.trans ht.1) ht.2 hslowt.1, ?_⟩,
        by rw [hida]; exact mul_nonneg hκa0.le (haOf_nn _), hdipR⟩
    have hbO : ∀ t' ∈ Ioo (T'.pl.ofSlow k sv) (T'.pl.ofSlow k S₀), |R.bc t'| ≤ 0.36 := by
      intro t' ht'
      have hσI : T'.pl.slow k t' ∈ Ioo sv S₀ :=
        ⟨by rw [← hsltv]; exact hslowlt _ _ ht'.1, by rw [← htDdef]; exact hslowlt _ _ ht'.2⟩
      have ht's : t' ≤ s := ht'.2.le.trans ((hofmono _ _ hS₀le).trans_eq hofS)
      have h :=
        (hiv d (fun σ ↦ ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv c.D
            (σ - sv) ((T'.pl.zOf k) σ).C) sv S₀ hsv0.le hS₀le hsolpost t' ht').2
      have hG : 0 < T'.pl.growth (k + 1) t' :=
        hGpos_era t' ⟨htkms.trans (hmstv.trans ht'.1.le), ht's⟩
      rw [mul_right_cancel₀ hG.ne' h, abs_mul, abs_of_pos hκb0]
      simp only [ReducedSystem.bOf, hslowOf]
      obtain ⟨hp0, hp1, hoβ, -⟩ := hpf _ ⟨hσI.1, hσI.2.le⟩
      have hb2 := hβz _ ⟨hσI.1.le, hσI.2.le⟩
      have hq := growing_H1R_along_s_asm_6_aux_otTorque (T'.pl.psi0 (k + 1))
        (ReducedSystem.flatOverTiltControl (T'.pl.psi0 (k + 1)) σv c.D (T'.pl.slow k t' - sv)
          ((T'.pl.zOf k) (T'.pl.slow k t')).C)
        ((T'.pl.zOf k) (T'.pl.slow k t')).C (d.ε₃ (T'.pl.slow k t')) hψpos hp0 hp1
          (by rw [hoβ]; exact hb2.1) (by rw [hoβ]; exact hb2.2) (heps3 _)
      exact (mul_le_mul hκb_hi (abs_le.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ :
        _ ≤ (0.3305 : ℝ)) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hbH : ∀ t' ∈ Ioo (T'.pl.ofSlow k S₀) s, |R.bc t'| ≤ 0.36 := by
      intro t' ht'
      have hσI : T'.pl.slow k t' ∈ Ioo S₀ (T'.pl.slow k s) :=
        ⟨by rw [← htDdef]; exact hslowlt _ _ ht'.1, hslowlt _ _ ht'.2⟩
      have htvt' : T'.pl.ofSlow k sv ≤ t' := (hofmono _ _ hsvS₀).trans ht'.1.le
      have h :=
        (hiv d (fun σ ↦ T'.pl.tauTilt k (T'.pl.ofSlow k σ) / T'.pl.psi0 (k + 1)) S₀ (T'.pl.slow k s)
            hS₀0 le_rfl hsol_hold t' (by rw [hofS]; exact ht')).2
      have hG : 0 < T'.pl.growth (k + 1) t' :=
        hGpos_era t' ⟨htkms.trans (hmstv.trans htvt'), ht'.2.le⟩
      obtain ⟨-, -, -, -, hvals, -, -⟩ := hL1 hsvS
      have htq : BoussinesqBlowup.torque (T'.pl.psi0 (k + 1))
          (T'.pl.tauTilt k (T'.pl.ofSlow k (T'.pl.slow k t')) / T'.pl.psi0 (k + 1))
          ((T'.pl.zOf k) (T'.pl.slow k t')).C = 0 := (hvals _ hσI).2.1
      rw [mul_right_cancel₀ hG.ne' h]
      simp only [ReducedSystem.bOf, hslowOf]
      rw [htq, mul_zero, mul_zero, abs_zero]; norm_num
    rcases eq_or_lt_of_le ht.1 with hteq | htlt
    · have hidtv := hidpre (T'.pl.ofSlow k sv) ⟨hmstv, le_min le_rfl (ht.1.trans ht.2)⟩
      rw [← hteq, hidtv.2]; unfold ReducedSystem.bOf; rw [hslowOf, hsltv]
      have hp := hpfpre sv ⟨hsv0.le, by rw [min_eq_right hsvS]⟩
      have hcos : 0 < Real.cos ((T'.pl.psi0 (k + 1)) * flatControl sv) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.1, Real.pi_gt_three],
          by linarith [hp.2, Real.pi_gt_three]⟩
      rw [ReducedSystem.hab_h1_signs_torque_aux _ _ _ hψpos.ne' hcos.ne', hcross]; norm_num
    · have hsvS₀' : sv < S₀ := by
        rw [hS₀]; refine lt_min ?_ (by linarith [c.pos])
        have := hslowlt _ _ (htlt.trans_le ht.2); rwa [hsltv] at this
      have htD : T'.pl.ofSlow k sv < T'.pl.ofSlow k S₀ := hofslt _ _ hsvS₀'
      have htDs : T'.pl.ofSlow k S₀ ≤ s := (hofmono _ _ hS₀le).trans_eq hofS
      have hcontb : ContinuousOn R.bc (Icc (T'.pl.ofSlow k sv) s) :=
        hcont.2.mono (by rw [hBtIn, hBτ]; exact Icc_subset_Icc_left (htkms.trans hmstv))
      rcases le_or_gt t (T'.pl.ofSlow k S₀) with hle | hgt
      · exact chain_drive_classfacts_aux_closure R.bc (T'.pl.ofSlow k sv)
            (T'.pl.ofSlow k S₀) 0.36 htD
          (hcontb.mono (Icc_subset_Icc_right htDs)) hbO t ⟨ht.1, hle⟩
      · exact chain_drive_classfacts_aux_closure R.bc (T'.pl.ofSlow k S₀) s 0.36 (hgt.trans_le ht.2)
          (hcontb.mono (Icc_subset_Icc_left htD.le)) hbH t ⟨hgt.le, ht.2⟩
  have hdur : (T'.nbg (k + 1) s).sigma κc * (T'.pl.psi0 (k + 1)) *
      ((T'.nbg (k + 1) s).τ - (T'.pl.ofSlow k sv)) ≤ 1.62 := by
    have hst : s - T'.pl.ofSlow k sv = ((T'.pl.slow k s) - sv) / T'.pl.varpiS k := by
      rw [eq_div_iff hϖ.ne', show (T'.pl.slow k s) - sv =
          (T'.pl.slow k s) - T'.pl.slow k (T'.pl.ofSlow k sv) by rw [hsltv], hslow, hslow]; ring
    rw [hBτ, hst]
    rcases le_or_gt sv (T'.pl.slow k s) with h | h
    · have hlen : 1.006 * (T'.pl.slow k s - sv) ≤ 1.62 := by linarith [hhold h, hS₀leD, hcD, hrb]
      rw [← mul_div_assoc, div_le_iff₀ hϖ]
      linarith [mul_le_mul_of_nonneg_right hσhi (sub_nonneg.2 h),
        mul_le_mul_of_nonneg_left hlen hϖ.le]
    · have hneg : ((T'.pl.slow k s) - sv) / T'.pl.varpiS k ≤ 0 := by
        rw [div_le_iff₀ hϖ, zero_mul]; linarith
      linarith [mul_le_mul_of_nonneg_left hneg (mul_pos hσpos hψpos).le]
  have hfloor : ∀ t ∈ Icc (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) (min (T'.pl.ofSlow k sv)
      (T'.nbg (k + 1) s).τ), 0.6 * R.growth t ≤ R.whatDc t := fun t ht ↦ by
    rcases le_or_gt t (T'.pl.manStart (k + 1)) with htm | htm
    · exact hfloorW t ⟨ht.1, le_min (ht.2.trans (min_le_right _ _)) htm⟩
    · exact hfloorM t ⟨htm.le, ht.2⟩
  have hcap : ∀ t ∈ Icc (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) (min (T'.pl.ofSlow k sv)
      (T'.nbg (k + 1) s).τ), R.whatDc t ≤ 0.34 / T'.pl.psi0 (k + 1) * R.growth t := fun t ht ↦ by
    rcases le_or_gt t (T'.pl.manStart (k + 1)) with htm | htm
    · exact hcapW t ⟨htb0.trans ht.1, le_min (ht.2.trans (min_le_right _ _)) htm⟩
    · exact hcapM t ⟨htm.le, ht.2⟩
  have hWnn : ∀ τ ∈ Icc (T'.nbg (k + 1) s).tIn (min (T'.pl.ofSlow k sv) (T'.nbg (k + 1) s).τ), 0 ≤
      R.whatDc τ := fun τ hτ ↦ by
    have hnn := Layer.rtil_apply_nonneg R (min (T'.pl.ofSlow k sv) (T'.nbg (k + 1) s).τ)
        (min_le_right _ _) hσpos.le hμ ha hb hac hbc
    rw [← (Layer.Rtil_design R τ).2]; exact hnn (T'.nbg (k + 1) s).tIn τ le_rfl hτ.1 hτ.2 1 0
  have hmono := growing_H1R_along_s_bh_1_aux_growthMono R
      (min (T'.pl.ofSlow k sv) (T'.nbg (k + 1) s).τ) (min_le_right _ _) hσpos.le hμ ha hWnn
  rw [hBtIn] at hmono
  have hcore3 := growing_H1R_along_s_bh_1_aux_core3 R (T'.pl.psi0 (k + 1)) (T.pl.t k)
      (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc) (T'.pl.ofSlow k sv) 0.6
      (0.34 / T'.pl.psi0 (k + 1))
    (1.35 * T'.pl.psi0 (k + 1) ^ 2) 0.36 1.62 0.47 (Real.exp 3)
    (by rw [hBtIn]) htb0 (hburn.trans hmstv) hσpos hμ hψpos (hψ1.trans (by norm_num)) hcoc
      (Real.one_le_exp (by norm_num))
    hburnB hmono ha hb hac hbc (by norm_num) (by norm_num) hCW1 hg hfloor hcap (by norm_num)
      (by norm_num) (fun t ht ↦ (hot t ht).1) (fun t ht ↦ (hot t ht).2.1) hdur (by norm_num)
      (fun s₁ t h1 h2 h3 ↦ (hot s₁ ⟨h1, h2.trans h3⟩).2.2 t ⟨h2, h3⟩)
  exact hcore3 s' u hs'.1 hu.1 hu.2

end EulerBlowup.Ring.Tower
