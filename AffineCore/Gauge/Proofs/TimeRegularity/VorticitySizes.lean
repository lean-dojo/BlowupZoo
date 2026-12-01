/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.OrderZero
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Order zero size Z4: the vorticities by phase

The vorticity `Ω_p` of a landed layer is zero up to the next target time (and during the blend of
stage 2 for `p = 1`), at most `C_W σ_p` afterwards, at most `ε σ_p` in the next blend from stage 3
on, at least `-ε σ_p` in the next steer, and in `[c_W σ_p, C_W σ_p]` after the next landing
(`SizesZ4Closed.proof`).
-/

public section

noncomputable section

open Set
open AffineCore.StageAnalysis

namespace AffineCore.TimeRegularity

namespace SizesZ4Closed

/-- Under Lemma S (b), the times of stage `m` are ordered and `t_b(m) = t_in(m + 1) < T*`. -/
theorem times {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hb : Timeline W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    S.tIn m < S.tA m ∧ S.tA m < S.tOne m ∧ S.tOne m < S.tB m ∧ S.tB m = S.tIn (m + 1) ∧
      S.tB m < S.Tstar := by
  obtain ⟨-, -, h, -⟩ := hb
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h m hm
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Times of the stage window lie below `T*`. -/
private theorem lt_Tstar {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hb : Timeline W P ε N1 k S) {l : ℕ} (hl : 1 ≤ l) {t : ℝ}
    (ht : t ∈ S.Wwin l) : t < S.Tstar :=
  ht.2.trans_lt (times hb hl).2.2.2.2

/-- A time of stage `l` after `t_a(p + 1)` lies in `[t_b(p), T*)`. -/
private theorem mem_Ico_tB {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hb : Timeline W P ε N1 k S) {p l : ℕ} (hp : 1 ≤ p)
    (hpl : p + 1 ≤ l) {t : ℝ} (ht : t ∈ S.Wwin l) (hA : S.tA (p + 1) ≤ t) :
    t ∈ Ico (S.tB p) S.Tstar := by
  obtain ⟨h1, -, -, -, -⟩ := times hb (Nat.le_succ_of_le hp)
  obtain ⟨-, -, -, h4, -⟩ := times hb hp
  exact ⟨by rw [h4]; exact (h1.le.trans hA),
      lt_Tstar hb (hp.trans (Nat.le_of_succ_le hpl)) ht⟩

/-- `ε ≤ C_W` for `ε ≤ min(1/4, s_*, C_tl)`. -/
private theorem eps_le_CW {W : StageWindows} {P : DesignParams} {ε : ℝ} (hW : W.Valid)
    (hε' : ε ≤ min (min (1 / 4) P.sStar) W.Ctl) : ε ≤ W.CW := by
  have h1 : ε ≤ 1 / 4 := hε'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := hW.vbar_gt
  have h3 := hW.CW_gt
  linarith

/-- From `-ε σ ≤ Ω ≤ C_W σ` and `ε ≤ C_W`, `|Ω| ≤ C_W σ`. -/
theorem abs_le {ε CW σ Ω : ℝ} (hlo : -(ε * σ) ≤ Ω) (hhi : Ω ≤ CW * σ) (hε : ε ≤ CW)
    (hσ : 0 < σ) : ‖Ω‖ ≤ CW * σ := by
  rw [Real.norm_eq_abs, _root_.abs_le]
  refine ⟨?_, hhi⟩
  have : ε * σ ≤ CW * σ := mul_le_mul_of_nonneg_right hε hσ.le
  linarith

/-- The first layer's tilt vanishes from its landing to the end of the second blend. -/
private theorem phi_one_eq_zero {W : StageWindows} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hb : Timeline W P ε N1 k S) (he : AngleBounds W P ε N1 k S)
    {t : ℝ} (ht : t ∈ Icc (S.tB 1) (S.tOne 2)) : S.phi 1 t = 0 := by
  obtain ⟨hth, -, -, -, -, -, -, -, hpsi, -⟩ := he
  obtain ⟨h1, h12, h13, -, -⟩ := times hb (le_refl 1)
  obtain ⟨-, -, h3, -, h5⟩ := times hb (Nat.le_succ 1)
  have htI : t ∈ S.Iwin 1 :=
    ⟨(h1.trans (h12.trans h13)).le.trans ht.1, ht.2.trans_lt (h3.trans h5)⟩
  have hpair := hth t htI
  have hps := hpsi t ht
  unfold SkeletonReadout.thetaPair SkeletonReadout.tilt at hpair
  simp only [ite_true, Nat.one_ne_zero, ite_false] at hpair
  linarith

/-- The first layer's vorticity vanishes from its landing to the end of the second blend. -/
private theorem Omega_one_eq_zero {W : StageWindows} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hb : Timeline W P ε N1 k S) (hc : CovectorAmplitudeBounds W P ε N1 k S)
    (hd : VorticityScaleBounds W P ε N1 S) (he : AngleBounds W P ε N1 k S)
    (hloop : LoopEquations P N1 k S) {t : ℝ} (ht : t ∈ Icc (S.tB 1) (S.tOne 2)) :
    S.Omega 1 t = 0 := by
  obtain ⟨h1, h12, h13, _, -⟩ := times hb (le_refl 1)
  obtain ⟨-, _, h3, _, h5⟩ := times hb (Nat.le_succ 1)
  have hsub : Icc (S.tB 1) (S.tOne 2) ⊆ S.Iwin 1 := fun s hs ↦
    ⟨(h1.trans (h12.trans h13)).le.trans hs.1, hs.2.trans_lt (h3.trans h5)⟩
  have hderiv : ∀ s ∈ Icc (S.tB 1) (S.tOne 2),
      HasDerivWithinAt (S.Omega 1) (0 : ℝ) (Icc (S.tB 1) (S.tOne 2)) s := by
    intro s hs
    have hsI := hsub hs
    obtain ⟨hlp, -, -⟩ := hloop
    obtain ⟨-, hl2, -, -⟩ := hlp 1 (le_refl 1)
    obtain ⟨-, -, -, hOm⟩ := hl2 s hsI
    obtain ⟨-, hcs⟩ := hc 1 (le_refl 1)
    obtain ⟨hpolar, -⟩ := hcs s hsI
    have hz0 : (S.zeta 1 s) 0 = 0 := by
      rw [hpolar, PiLp.smul_apply, smul_eq_mul, (Mat2.unitAt_coord _).1,
        phi_one_eq_zero hb he hs, Real.sin_zero, mul_zero]
    have hcoef : S.bcoef P N1 1 s * S.Theta 1 s = 0 := by
      unfold SkeletonReadout.bcoef
      rw [hz0, mul_zero, zero_mul]
    rw [← hcoef]
    exact hOm.mono hsub
  have hconst := (convex_Icc (S.tB 1) (S.tOne 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv (fun s _ ↦ by rw [norm_zero]) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  obtain ⟨hd1, -⟩ := hd
  rw [hconst, (hd1 1 (le_refl 1)).1]

/-- Z4 at stage `l` from Lemma S (b)-(e), the loop equations and the landing facts. -/
private theorem core {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hb : Timeline W P ε N1 k S) (hc : CovectorAmplitudeBounds W P ε N1 k S)
    (hd : VorticityScaleBounds W P ε N1 S) (he : AngleBounds W P ε N1 k S)
    (hloop : LoopEquations P N1 k S) (hplus : LandingBounds W P ε N1 k S) (hεCW : ε ≤ W.CW) {l : ℕ}
    (hl : 1 ≤ l) :
    SizesZ4 W ε S l := by
  intro p hp hpl t ht
  have hd1 := hd.1
  have hσ : ∀ j : ℕ, 0 < S.sigma j := hd.2.2.2.2.2
  obtain ⟨-, -, -, hland, hearly⟩ := hd.2.1 p hp
  have hp1 : 1 ≤ p + 1 := Nat.le_succ_of_le hp
  have hp2 : 2 ≤ p + 1 := Nat.succ_le_succ hp
  obtain ⟨g1, g2, -, -, -⟩ := times hb hp1
  obtain ⟨-, -, -, f4, -⟩ := times hb hp
  have htT : t < S.Tstar := lt_Tstar hb hl ht
  obtain ⟨-, -, -, hblend, -⟩ := hplus (p + 1) hp1
  refine ⟨fun hI ↦ (hd1 p hp |>.2) t hI |>.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpeq hBl
    subst hpeq
    exact Omega_one_eq_zero hb hc hd he hloop
        ⟨by rw [f4]; exact g1.le.trans hBl.1, hBl.2⟩
  · intro hA
    obtain ⟨hlo, hhi⟩ := hearly t (mem_Ico_tB hb hp hpl ht hA)
    exact abs_le hlo hhi hεCW (hσ p)
  · intro hBl _
    have h := (hblend hp2 t hBl).2
    rw [Nat.add_sub_cancel] at h
    rwa [Real.norm_eq_abs]
  · intro hSw
    exact hearly t ⟨by rw [f4]; exact (g1.trans g2).le.trans hSw.1, htT⟩
  · intro hB
    obtain ⟨-, -, -, h1, h2⟩ := hland t ⟨hB, htT⟩
    exact ⟨h1, h2⟩

end SizesZ4Closed

open TimeRegularity.SizesZ4Closed in
/-- Z4 at every stage for every readout in standing. -/
theorem SizesZ4Closed.proof : SizesZ4Closed :=
  fun _ _ _ _ _ _ _ _ ↦ ⟨0, fun _ _ _ _ h _ hl ↦
    core h.facts.b h.facts.c h.facts.d h.facts.e h.facts.loop h.facts.plus
      (eps_le_CW h.valid h.eps_le) hl⟩

end AffineCore.TimeRegularity
