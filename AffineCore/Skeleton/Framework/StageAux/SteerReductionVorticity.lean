/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.RecoverS
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Statement.StageAnalysis.Reduction
import AffineCore.Framework.ODE.ElementaryBounds
import AffineCore.Skeleton.Framework.StageAux.SteerSystemBridge
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldOlderLayers
import CAS.CEGA

/-!
# Item M2 of Lemma 4.14: the coefficient boxes of the steer model

We prove `SteerReductionVorticity` on the family readouts (`of_instance`): the coefficients `c2`,
`c3`, `d2`, `d3` of the reduced steer model stay within `kRed εs` of `1`, `1`, `0`, `0` on the
steer, and the model's coefficients are continuous there. `boxes_at` does the estimate at one time
from the tilt, angle and covector bounds of the bootstrap, `coeff_cont` and `family` give the
continuity along the runs of the stage field, and `core` transfers the bounds to the clock of the
model.
-/

public section

noncomputable section
open Set Real

namespace AffineCore.Skeleton.StageAux.SteerReductionVorticity

open AffineCore.StageAnalysis AffineCore.Skeleton.StageAux SkeletonReadout

/-- The arithmetic step behind the bound on `d2`: a quotient of quadratic terms in `φe ≤ F εs` and
`2 C s` with `s ≤ εs` is at most `(F^2 + 32 C^2) εs`. -/
private theorem d2_arith {a' κ₀ φe F C s εs : ℝ} (ha'0 : 0 ≤ a') (ha'1 : a' ≤ 1)
    (hsin : s / 2 ≤ κ₀) (hs0 : 0 < s) (hs : s ≤ εs) (hεs : εs ≤ 1 / 2)
    (hφe0 : 0 ≤ φe) (hφe : φe ≤ F * εs) :
    (1 + a') * (κ₀ * (φe ^ 2 / 2) + 2 * ((2 * C * s) ^ 2 / 2)) / (κ₀ * (1 / 2)) ≤
      (F ^ 2 + 32 * C ^ 2) * εs := by
  have hκ₀ : 0 < κ₀ := by linarith
  have hεs0 : 0 ≤ εs := hs0.le.trans hs
  have key : (1 + a') * (κ₀ * (φe ^ 2 / 2) + 2 * ((2 * C * s) ^ 2 / 2)) / (κ₀ * (1 / 2)) =
      (1 + a') * (φe ^ 2 + 8 * C ^ 2 * (s ^ 2 / κ₀)) := by
    field_simp
    ring
  rw [key]
  have h1 : φe ^ 2 ≤ F ^ 2 * εs * εs := by nlinarith
  have h1' : F ^ 2 * εs * εs ≤ F ^ 2 * εs * (1 / 2) :=
    mul_le_mul_of_nonneg_left hεs (mul_nonneg (sq_nonneg F) hεs0)
  have h2 : s ^ 2 / κ₀ ≤ s ^ 2 / (s / 2) :=
    div_le_div_of_nonneg_left (sq_nonneg s) (by linarith) hsin
  have h2' : s ^ 2 / (s / 2) = 2 * s := by field_simp
  have h3 : 8 * C ^ 2 * (s ^ 2 / κ₀) ≤ 16 * C ^ 2 * εs := by nlinarith
  have hsum : φe ^ 2 + 8 * C ^ 2 * (s ^ 2 / κ₀) ≤ (F ^ 2 / 2 + 16 * C ^ 2) * εs := by linarith
  have hsum0 : 0 ≤ φe ^ 2 + 8 * C ^ 2 * (s ^ 2 / κ₀) := by positivity
  calc (1 + a') * (φe ^ 2 + 8 * C ^ 2 * (s ^ 2 / κ₀)) ≤ 2 * ((F ^ 2 / 2 + 16 * C ^ 2) * εs) :=
        mul_le_mul (by linarith) hsum hsum0 (by norm_num)
    _ = (F ^ 2 + 32 * C ^ 2) * εs := by ring

/-- `F^2 + 32 C^2 ≤ 4 F^2 + 32 C^2 (1 + x y)` for `x, y ≥ 0`. -/
private theorem poly_le {F C x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    F ^ 2 + 32 * C ^ 2 ≤ 4 * F ^ 2 + 32 * C ^ 2 * (1 + x * y) := by
  have h1 : 0 ≤ F ^ 2 := sq_nonneg F
  have h2 : 0 ≤ C ^ 2 * (x * y) := mul_nonneg (sq_nonneg C) (mul_nonneg hx hy)
  have : 4 * F ^ 2 + 32 * C ^ 2 * (1 + x * y) - (F ^ 2 + 32 * C ^ 2) =
      3 * F ^ 2 + 32 * (C ^ 2 * (x * y)) := by
    linarith
  linarith

/-- At one time of the steer, with the dominations `hk_d2`, `hk_d3` of `kRed` and the bootstrap
bounds, `|c2 - 1|`, `|c3 - 1|`, `|d2|` and `|d3|` are all at most `kRed εs`. -/
private theorem boxes_at (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (lam εs t : ℝ)
    (hεs0 : 0 ≤ εs) (hεs : εs ≤ 1 / 2)
    (hkK0 : 0 ≤ L.kKappa) (hkA0 : 0 ≤ L.kEpsA) (hkE0 : 0 ≤ L.kE4) (hCφ : 0 ≤ W.Cphi)
    (hCϑ : 0 ≤ W.Cvth)
    (hcLam : 0 ≤ P.cLam) (hH2 : 0 ≤ P.H2)
    (hhalfK : L.kKappa * εs ≤ 1 / 2) (hepsA1 : L.kEpsA * εs ≤ 1)
    (hs0 : 0 < S.sTilt P N1 k m) (hs : S.sTilt P N1 k m ≤ εs) (hϖ0 : 0 ≤ S.varpi P N1 k m)
    (hϖ : S.varpi P N1 k m ≤ εs)
    (hκlo : (1 - L.kKappa * εs) * sinTilt P N1 k S m ≤ kappa S m t)
    (hκhi : kappa S m t ≤ sinTilt P N1 k S m)
    (hκ1lo : (1 - L.kKappa * εs) * sinTilt P N1 k S m ≤ kappa S m (S.tOne m))
    (hκ1hi : kappa S m (S.tOne m) ≤ sinTilt P N1 k S m)
    (hεA : |epsA P N1 S m t| ≤ L.kEpsA * εs) (he4 : |e4 S m| ≤ L.kE4 * εs)
    (hφ : |S.phi m t| ≤ 2 * (W.Cphi + W.Cvth) * S.varpi P N1 k m + 2 * W.Cvth * S.sTilt P N1 k m)
    (hϑ0 : 0 ≤ S.vartheta m t) (hϑ : S.vartheta m t ≤ 2 * W.Cvth * S.sTilt P N1 k m)
    (hχlo : 1 / 2 ≤ ‖S.zeta m t‖) (hχhi : ‖S.zeta m t‖ ≤ 2)
    (hsteer : (S.zeta m t) 0 = S.ZsteerAt P N1 k m lam t)
    (hk_c2 : L.kEpsA + L.kKappa + L.kEpsA * L.kKappa ≤ L.kRed) (hk_c3 : 2 * L.kKappa ≤ L.kRed)
    (hk_d3 : 4 * L.kKappa + L.kE4 + 2 * L.kKappa * L.kE4 ≤ L.kRed)
    (hk_d2 : 4 * (2 * W.Cphi + 4 * W.Cvth) ^ 2 + 32 * W.Cvth ^ 2 * (1 + P.cLam * P.H2) ≤ L.kRed) :
    |coefC2 P N1 k S m t - 1| ≤ L.kRed * εs ∧ |coefC3 P N1 k S m t - 1| ≤ L.kRed * εs ∧
      |coefD2 P N1 k S m lam t| ≤ L.kRed * εs ∧ |coefD3 S m t| ≤ L.kRed * εs := by
  set a := L.kKappa * εs with ha
  set a' := L.kEpsA * εs with ha'
  set a'' := L.kE4 * εs with ha''
  set s := S.sTilt P N1 k m
  have hκ₀ : 0 < sinTilt P N1 k S m := by
    unfold sinTilt
    exact Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have ha0 : 0 ≤ a := mul_nonneg hkK0 hεs0
  have ha'0 : 0 ≤ a' := mul_nonneg hkA0 hεs0
  have ha''0 : 0 ≤ a'' := mul_nonneg hkE0 hεs0
  have hϑabs : |S.vartheta m t| ≤ 2 * W.Cvth * s := by rw [abs_of_nonneg hϑ0]; exact hϑ
  obtain ⟨-, hc2, hc3⟩ := SteerSystemBridge.coefBoxes_c123 (k := k) hκ₀ hκlo hκhi hhalfK hεA hϑabs
  obtain ⟨-, hd3⟩ := SteerSystemBridge.coefBoxes_c4_d3 (k := k) hκ₀ hκ1lo hκ1hi hκlo hκhi hhalfK he4
  have hZ : |S.ZsteerAt P N1 k m lam t| ≤ 2 := by
    rw [← hsteer, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans hχhi
  have hκ0' : 0 ≤ kappa S m t := le_trans (mul_nonneg (by linarith) hκ₀.le) hκlo
  have hd2 := SteerSystemBridge.coefD2_box (k := k) (lam := lam) hκ₀ hεA hκ0' hκhi hZ hφ hϑabs
    (by norm_num : (0 : ℝ) < 1 / 2) hχlo
  have hε2 : εs * εs ≤ εs := by nlinarith
  refine ⟨hc2.trans ?_, hc3.trans ?_, hd2.trans ?_, hd3.trans ?_⟩
  · have h1 : a' * a ≤ L.kEpsA * L.kKappa * εs := by
      rw [ha', ha]
      calc L.kEpsA * εs * (L.kKappa * εs) = L.kEpsA * L.kKappa * (εs * εs) := by ring
        _ ≤ L.kEpsA * L.kKappa * εs := mul_le_mul_of_nonneg_left hε2 (mul_nonneg hkA0 hkK0)
    have h2 := mul_le_mul_of_nonneg_right hk_c2 hεs0
    calc a' + a + a' * a ≤ L.kEpsA * εs + L.kKappa * εs + L.kEpsA * L.kKappa * εs := by linarith
      _ = (L.kEpsA + L.kKappa + L.kEpsA * L.kKappa) * εs := by ring
      _ ≤ L.kRed * εs := h2
  · have h2 := mul_le_mul_of_nonneg_right hk_c3 hεs0
    calc 2 * a = 2 * L.kKappa * εs := by rw [ha]; ring
      _ ≤ L.kRed * εs := h2
  · have hs1 : s ≤ 1 := hs.trans (hεs.trans (by norm_num))
    have hsin : s / 2 ≤ sinTilt P N1 k S m := ODE.half_le_sin hs0.le hs1
    have hφhi : 2 * (W.Cphi + W.Cvth) * S.varpi P N1 k m + 2 * W.Cvth * s ≤
        (2 * W.Cphi + 4 * W.Cvth) * εs := by
      have h1 := mul_le_mul_of_nonneg_left hϖ (by positivity : (0 : ℝ) ≤ 2 * (W.Cphi + W.Cvth))
      have h2 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * W.Cvth)
      calc 2 * (W.Cphi + W.Cvth) * S.varpi P N1 k m + 2 * W.Cvth * s
          ≤ 2 * (W.Cphi + W.Cvth) * εs + 2 * W.Cvth * εs := add_le_add h1 h2
        _ = (2 * W.Cphi + 4 * W.Cvth) * εs := by ring
    have hφhi0 : 0 ≤ 2 * (W.Cphi + W.Cvth) * S.varpi P N1 k m + 2 * W.Cvth * s :=
      add_nonneg (mul_nonneg (by positivity) hϖ0) (mul_nonneg (by positivity) hs0.le)
    have harith := d2_arith (C := W.Cvth) ha'0 hepsA1 hsin hs0 hs hεs hφhi0 hφhi
    refine harith.trans ?_
    have hpoly := poly_le (F := 2 * W.Cphi + 4 * W.Cvth) (C := W.Cvth) hcLam hH2
    exact mul_le_mul_of_nonneg_right (hpoly.trans hk_d2) hεs0
  · have h0 : a * (2 * a) ≤ a := by cega
    have h1 : a + 2 * a + a * (2 * a) ≤ 4 * a := by linarith
    have h2 : (a + 2 * a + a * (2 * a)) * a'' ≤ 4 * a * a'' := mul_le_mul_of_nonneg_right h1 ha''0
    have h3 : 4 * a * a'' ≤ 2 * L.kKappa * L.kE4 * εs := by
      rw [ha, ha'']
      calc 4 * (L.kKappa * εs) * (L.kE4 * εs) = 4 * (L.kKappa * L.kE4) * (εs * εs) := by ring
        _ ≤ 4 * (L.kKappa * L.kE4) * (εs * (1 / 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hεs hεs0
        _ = 2 * L.kKappa * L.kE4 * εs := by ring
    have h4 := mul_le_mul_of_nonneg_right hk_d3 hεs0
    calc a + 2 * a + a * (2 * a) + a'' + (a + 2 * a + a * (2 * a)) * a''
        ≤ 4 * a + a'' + 2 * L.kKappa * L.kE4 * εs := by linarith
      _ = (4 * L.kKappa + L.kE4 + 2 * L.kKappa * L.kE4) * εs := by rw [ha, ha'']; ring
      _ ≤ L.kRed * εs := h4

/-- The shear variable `Wsh` and the coefficients `c2`, `c3`, `d2`, `d3` are continuous on any set
where the amplitudes, covector lengths and tilts are continuous and the denominators do not
vanish. -/
private theorem coeff_cont (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (lam : ℝ) (I : Set ℝ) (hm : 2 ≤ m)
    (hΩ : ContinuousOn (S.Omega (m - 1)) I) (hΘ : ContinuousOn (S.Theta (m - 1)) I)
    (hζp : ContinuousOn (fun t ↦ ‖S.zeta (m - 1) t‖) I) (hζ : ContinuousOn (fun t ↦ ‖S.zeta m t‖) I)
    (hφp : ContinuousOn (S.phi (m - 1)) I) (hφ : ContinuousOn (S.phi m) I)
    (hζ0 : ∀ t ∈ I, S.zeta m t ≠ 0) (hκ0 : ∀ t ∈ I, kappa S m t ≠ 0) (hs0 : sinTilt P N1 k S m ≠ 0)
    (hη : Continuous P.eta) (hη₂ : Continuous P.eta2) :
    ContinuousOn (Wsh S m) I ∧ ContinuousOn (coefC2 P N1 k S m) I ∧
    ContinuousOn (coefC3 P N1 k S m) I ∧
      ContinuousOn (coefD2 P N1 k S m lam) I ∧ ContinuousOn (coefD3 S m) I := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m - 1 ≠ 0 := by omega
  have htilt : ∀ j : ℕ, j ≠ 0 → S.tilt j = S.phi j := fun j hj ↦ by
    funext t
    simp [SkeletonReadout.tilt, hj]
  have hvth : ContinuousOn (S.vartheta m) I := by
    have : S.vartheta m = fun t ↦ S.phi m t - S.phi (m - 1) t := by
      funext t
      simp only [SkeletonReadout.vartheta, htilt m hm0, htilt (m - 1) hm1]
    rw [this]
    exact hφ.sub hφp
  have hrho : ContinuousOn (S.rho m) I := by
    unfold SkeletonReadout.rho
    exact hζ.log fun t ht ↦ norm_ne_zero_iff.2 (hζ0 t ht)
  have hκ : ContinuousOn (kappa S m) I := by
    unfold kappa
    exact hrho.rexp.mul (Real.continuous_sin.comp_continuousOn hvth)
  have hPamp : ContinuousOn (S.Pamp (m - 1)) I := by
    unfold SkeletonReadout.Pamp
    exact hΘ.neg
  have hA : ContinuousOn (S.Aamp P N1 (m - 1)) I := by
    have : S.Aamp P N1 (m - 1) = fun t ↦
        N P N1 (m - 1) * ‖S.zeta (m - 1) t‖ * S.Pamp (m - 1) t := by
      funext t
      simp [SkeletonReadout.Aamp, hm1]
    rw [this]
    exact (continuousOn_const.mul hζp).mul hPamp
  have hεA : ContinuousOn (epsA P N1 S m) I := by
    unfold epsA
    exact (hA.div_const _).sub continuousOn_const
  have hZ : ContinuousOn (S.ZsteerAt P N1 k m lam) I := by
    unfold SkeletonReadout.ZsteerAt
    refine Continuous.continuousOn ?_
    fun_prop
  refine ⟨hΩ.div_const _, ?_, ?_, ?_, ?_⟩
  · unfold coefC2
    exact ((continuousOn_const.add hεA).mul hκ).div_const _
  · unfold coefC3
    exact continuousOn_const.div hκ hκ0
  · unfold coefD2
    refine ContinuousOn.div ?_ (continuousOn_const.mul hζ) fun t ht ↦
      mul_ne_zero ?_ (norm_ne_zero_iff.2 (hζ0 t ht))
    · exact (continuousOn_const.add hεA).mul
        ((hκ.mul ((Real.continuous_cos.comp_continuousOn hφ).sub continuousOn_const)).sub
          (hZ.mul ((Real.continuous_cos.comp_continuousOn hvth).sub continuousOn_const)))
    · exact hs0
  · unfold coefD3
    exact continuousOn_const.sub ((continuousOn_const.div hκ hκ0).mul continuousOn_const)

/-- Along a solution of the stage field with kick `lam`, the model coefficients of the family
readout are continuous on the steer window `[tOne, t']`. -/
theorem family (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    {n : ℕ} (hn : 1 ≤ n) (lam t' : ℝ)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam))
    (hlo : Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤
      (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1))
    (hhi : t' ≤ Protocol.Readout.tB (Protocol.protocolData W.CS P N1 k) n)
    (hκ0 : ∀ t ∈ Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) t',
      kappa (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t ≠ 0)
    (hs0 : sinTilt P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) ≠ 0)
    (hη : Continuous P.eta) (hη₂ : Continuous P.eta2) :
    (∀ t ∈ Ioo ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) t',
      HasDerivAt ((Protocol.familyReadout W P N1 k (n + 1) lam).Omega (n + 1 - 1))
        ((Protocol.familyReadout W P N1 k (n + 1) lam).bcoef P N1 (n + 1 - 1) t *
          (Protocol.familyReadout W P N1 k (n + 1) lam).Theta (n + 1 - 1) t) t) ∧
    (∀ t ∈ Ioo ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) t',
      (Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1 - 1) t =
        ‖(Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1 - 1) t‖ •
          Mat2.unitAt ((Protocol.familyReadout W P N1 k (n + 1) lam).phi (n + 1 - 1) t)) ∧
    (∀ t ∈ Ioo ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) t',
      (Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1) t =
        ‖(Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1) t‖ •
          Mat2.unitAt ((Protocol.familyReadout W P N1 k (n + 1) lam).phi (n + 1) t)) ∧
    (∀ t ∈ Ioo ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) t',
      (Protocol.familyReadout W P N1 k (n + 1) lam).zeta (n + 1) t ≠ 0) ∧
    ContinuousOn (Wsh (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1))
      (Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) t') ∧
    ContinuousOn (coefC2 P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1))
      (Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) t') ∧
    ContinuousOn (coefC3 P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1))
      (Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) t') ∧
    ContinuousOn (coefD2 P N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) lam)
      (Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) t') ∧
    ContinuousOn (coefD3 (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1))
      (Icc ((Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1)) t') := by
  set R := Protocol.familyReadout W P N1 k (n + 1) lam
  set pd := Protocol.protocolData W.CS P N1 k
  have hth := ReadoutAlong.thresholds_protocolData W.CS P N1 k
  have hseg : Icc (R.tOne (n + 1)) t' ⊆
      Icc (Protocol.Readout.tIn pd n) (Protocol.Readout.tB pd n) :=
    fun t ht ↦ ⟨hlo.trans ht.1, ht.2.trans hhi⟩
  have hsegO : Ioo (R.tOne (n + 1)) t' ⊆
      Ioo (Protocol.Readout.tIn pd n) (Protocol.Readout.tB pd n) :=
    fun t ht ↦ ⟨hlo.trans_lt ht.1, ht.2.trans_le hhi⟩
  let jp : Fin (n + 1) := ⟨n - 1, by omega⟩
  let jt : Fin (n + 1) := ⟨n, by omega⟩
  have hjp : jp.val + 1 = n + 1 - 1 := by simp [jp]; omega
  have hjt : jt.val + 1 = n + 1 := rfl
  have hnd :=
    fun t (ht : t ∈ Icc (Protocol.Readout.tIn pd n) (Protocol.Readout.tB pd n)) (j : Fin (n + 1)) ↦
    SteerSystemBridge.familyReadout_nondegenerate W P N1 k lam hsol
      ⟨hth.det, hth.len, hth.z2⟩ j ht ht
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · have h := ReadoutAlong.familyReadout_hasDerivAt_Omega W P N1 k lam hsol jp (hsegO ht)
    rw [hjp] at h
    exact h
  · have h2 := (hnd t (Ioo_subset_Icc_self (hsegO ht)) jp).2.2 (by simp [jp]; omega)
    rw [hjp] at h2
    exact ReadoutAlong.familyReadout_zeta_chart W P N1 k (n + 1) lam (n + 1 - 1) t h2
  · have h2 := (hnd t (Ioo_subset_Icc_self (hsegO ht)) jt).2.2 (by simp [jt])
    exact ReadoutAlong.familyReadout_zeta_chart W P N1 k (n + 1) lam (n + 1) t h2
  · exact (hnd t (Ioo_subset_Icc_self (hsegO ht)) jt).2.1
  · have hζ0 : ∀ t ∈ Icc (R.tOne (n + 1)) t', R.zeta (n + 1) t ≠ 0 := fun t ht ↦
      (hnd t (hseg ht) jt).2.1
    have hΩT := ReadoutAlong.familyReadout_continuousOn_Omega W P N1 k lam hsol jp
    have hζp := (ReadoutAlong.familyReadout_continuousOn_zeta W P N1 k lam hsol jp).1
    have hζt := (ReadoutAlong.familyReadout_continuousOn_zeta W P N1 k lam hsol jt).1
    have hφp := StageAnalysis.HoldOlderLayersStatement.fam_continuousOn_phi W P N1 k lam hsol jp
    have hφt := StageAnalysis.HoldOlderLayersStatement.fam_continuousOn_phi W P N1 k lam hsol jt
    rw [hjp] at hΩT hζp hφp
    exact coeff_cont P N1 k R (n + 1) lam _ (by omega)
      (hΩT.1.mono hseg) (hΩT.2.mono hseg) (hζp.norm.mono hseg) (hζt.norm.mono hseg)
      (hφp.mono hseg) (hφt.mono hseg) hζ0 hκ0 hs0 hη hη₂

/-- On the clock of the steer model, the coefficients `c2`, `c3`, `d2`, `d3` of `steerSystemOf` lie
within `kRed εs` of `1`, `1`, `0`, `0` wherever the time-domain bounds hold. -/
theorem core (L : StageLetters) (P : DesignParams)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (lam εs t' : ℝ)
    (hm : 2 ≤ m) (hΓ : 0 < S.Gam P N1 k m) (hΛ : 0 < SkeletonReadout.Lam P N1 k m)
    (hη : ∀ s ≥ 1, P.eta s = 1) (hη₂ : ∀ y ≤ 0, P.eta2 y = 0) (hκ1 : kappa S m (S.tOne m) ≠ 0)
    (hΩp : ∀ t ∈ Ioo (S.tOne m) t',
      HasDerivAt (S.Omega (m - 1)) (S.bcoef P N1 (m - 1) t * S.Theta (m - 1) t) t)
    (htiltp : ∀ t ∈ Ioo (S.tOne m) t',
      S.zeta (m - 1) t = ‖S.zeta (m - 1) t‖ • Mat2.unitAt (S.phi (m - 1) t))
    (htilt : ∀ t ∈ Ioo (S.tOne m) t', S.zeta m t = ‖S.zeta m t‖ • Mat2.unitAt (S.phi m t))
    (hsteer : ∀ t ∈ Icc (S.tOne m) t', (S.zeta m t) 0 = S.ZsteerAt P N1 k m lam t)
    (hζ : ∀ t ∈ Ioo (S.tOne m) t', S.zeta m t ≠ 0)
    (hκ : ∀ t ∈ Ioo (S.tOne m) t', kappa S m t ≠ 0)
    (hW : ContinuousOn (Wsh S m) (Icc (S.tOne m) t'))
    (hc2 : ContinuousOn (coefC2 P N1 k S m) (Icc (S.tOne m) t'))
    (hc3 : ContinuousOn (coefC3 P N1 k S m) (Icc (S.tOne m) t'))
    (hd2 : ContinuousOn (coefD2 P N1 k S m lam) (Icc (S.tOne m) t'))
    (hd3 : ContinuousOn (coefD3 S m) (Icc (S.tOne m) t'))
    (hbox : ∀ t ∈ Icc (S.tOne m) t',
      |coefC2 P N1 k S m t - 1| ≤ L.kRed * εs ∧ |coefC3 P N1 k S m t - 1| ≤ L.kRed * εs ∧
        |coefD2 P N1 k S m lam t| ≤ L.kRed * εs ∧ |coefD3 S m t| ≤ L.kRed * εs) :
    ContinuousOn (steerSystemOf P N1 k S m lam t').W
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
    ContinuousOn (steerSystemOf P N1 k S m lam t').c2
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
    ContinuousOn (steerSystemOf P N1 k S m lam t').c3
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
    ContinuousOn (steerSystemOf P N1 k S m lam t').d2
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
    ContinuousOn (steerSystemOf P N1 k S m lam t').d3
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
    (∀ τ ∈ Ioo 0 (min 1 (steerSystemOf P N1 k S m lam t').tauEnd),
      HasDerivAt (steerSystemOf P N1 k S m lam t').W
        ((steerSystemOf P N1 k S m lam t').c2 τ *
              (steerSystemOf P N1 k S m lam t').gsteerFirst ⟨P.eta, P.eta2⟩ τ /
            (steerSystemOf P N1 k S m lam t').chi τ +
          (steerSystemOf P N1 k S m lam t').d2 τ) τ) ∧
    (∀ τ ∈ Ioo 1 (steerSystemOf P N1 k S m lam t').tauEnd,
      HasDerivAt (steerSystemOf P N1 k S m lam t').W
        ((steerSystemOf P N1 k S m lam t').c2 τ *
              (steerSystemOf P N1 k S m lam t').gsteerDip ⟨P.eta, P.eta2⟩ τ /
            (steerSystemOf P N1 k S m lam t').chi τ +
          (steerSystemOf P N1 k S m lam t').d2 τ) τ) ∧
    ∀ τ ∈ Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd,
      |(steerSystemOf P N1 k S m lam t').c2 τ - 1| ≤ L.kRed * εs ∧
        |(steerSystemOf P N1 k S m lam t').c3 τ - 1| ≤ L.kRed * εs ∧
        |(steerSystemOf P N1 k S m lam t').d2 τ| ≤ L.kRed * εs ∧
        |(steerSystemOf P N1 k S m lam t').d3 τ| ≤ L.kRed * εs := by
  have hsteer' : ∀ t ∈ Ioo (S.tOne m) t', (S.zeta m t) 0 = S.ZsteerAt P N1 k m lam t :=
    fun t ht ↦ hsteer t (Ioo_subset_Icc_self ht)
  refine ⟨SteerSystemBridge.continuousOn_steerTime hΓ hW,
      SteerSystemBridge.continuousOn_steerTime hΓ hc2,
    SteerSystemBridge.continuousOn_steerTime hΓ hc3,
      SteerSystemBridge.continuousOn_steerTime hΓ hd2,
    SteerSystemBridge.continuousOn_steerTime hΓ hd3,
    SteerSystemBridge.eqM2a_steerSystemOf hm hΓ hΛ.le hη₂ hκ1 hΩp htiltp htilt hsteer' hζ hκ,
    SteerSystemBridge.eqM2b_steerSystemOf hm hΓ hΛ.ne' hη hΩp htiltp htilt hsteer' hζ hκ,
    fun τ hτ ↦ ?_⟩
  have ht : steerTime P N1 k S m τ ∈ Icc (S.tOne m) t' := RecoverS.timeOf_mem_Icc hΓ hτ
  exact hbox _ ht

/-- Item M2 of Lemma 4.14 on the family readout of layer `n + 1` with kick `lam`. -/
theorem of_instance (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (lam t' : ℝ)
    (hCφ : 0 ≤ W.Cphi) (hCϑ : 0 ≤ W.Cvth) (hcLam : 0 ≤ P.cLam) (hH2 : 0 ≤ P.H2)
    (hη : Continuous P.eta) (hη₂ : Continuous P.eta2) (hη1 : ∀ s ≥ 1, P.eta s = 1)
    (hη₂0 : ∀ y ≤ 0, P.eta2 y = 0)
    (hkK0 : 0 ≤ L.kKappa) (hkA0 : 0 ≤ L.kEpsA) (hkE0 : 0 ≤ L.kE4)
    (hεs : εs ≤ 1 / 2) (hhalfK : L.kKappa * εs ≤ 1 / 2) (hepsA1 : L.kEpsA * εs ≤ 1)
    (hk_c2 : L.kEpsA + L.kKappa + L.kEpsA * L.kKappa ≤ L.kRed) (hk_c3 : 2 * L.kKappa ≤ L.kRed)
    (hk_d3 : 4 * L.kKappa + L.kE4 + 2 * L.kKappa * L.kE4 ≤ L.kRed)
    (hk_d2 : 4 * (2 * W.Cphi + 4 * W.Cvth) ^ 2 + 32 * W.Cvth ^ 2 * (1 + P.cLam * P.H2) ≤ L.kRed)
    (hs0 : 0 < (Protocol.familyReadout W P N1 k (n + 1) lam).sTilt P N1 k (n + 1))
    (hs : (Protocol.familyReadout W P N1 k (n + 1) lam).sTilt P N1 k (n + 1) ≤ εs)
    (hϖ0 : 0 ≤ (Protocol.familyReadout W P N1 k (n + 1) lam).varpi P N1 k (n + 1))
    (hϖ : (Protocol.familyReadout W P N1 k (n + 1) lam).varpi P N1 k (n + 1) ≤ εs)
    (hsol : ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tin
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam))
    (htin : (Protocol.familyReadout W P N1 k (n + 1) lam).tIn (n + 1) ≤
      (Protocol.familyReadout W P N1 k (n + 1) lam).tOne (n + 1))
    (hΓ : 0 < (Protocol.familyReadout W P N1 k (n + 1) lam).Gam P N1 k (n + 1))
    (hΛ : 0 < SkeletonReadout.Lam P N1 k (n + 1)) :
    SteerReductionVorticity W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam)
      (n + 1) lam t' := by
  have htb :
      (Protocol.familyReadout W P N1 k (n + 1) lam).tB (n + 1) ≤ Protocol.Readout.tB
      (Protocol.protocolData W.CS P N1 k) n := by
    rfl
  have hlo :
      Protocol.Readout.tIn (Protocol.protocolData W.CS P N1 k) n ≤ (Protocol.familyReadout W P N1 k
      (n + 1) lam).tOne (n + 1) := by
    assumption
  have hεs0 : 0 ≤ εs := by linarith
  set R := Protocol.familyReadout W P N1 k (n + 1) lam
  intro hyp
  obtain ⟨-, -, -, hB, -, ht1, ht', -, -, -, hsteer, -, -, -, hκ1, -, he4, -, -, hbox⟩ := hyp
  have hκ₀ : 0 < sinTilt P N1 k R (n + 1) := by grind
  have hκpos : ∀ t ∈ Icc (R.tIn (n + 1)) t', 0 < kappa R (n + 1) t := fun t ht ↦
    lt_of_lt_of_le (mul_pos (by linarith) hκ₀) (hbox t ht).1
  have hκseg : ∀ t ∈ Icc (R.tOne (n + 1)) t', kappa R (n + 1) t ≠ 0 := fun t ht ↦
    (hκpos t ⟨htin.trans ht.1, ht.2⟩).ne'
  obtain ⟨hΩp, htiltp, htilt, hζ, hW, hc2, hc3, hd2, hd3⟩ :=
    family W P N1 k hn lam t' hsol hlo (ht'.trans htb) hκseg hκ₀.ne' hη hη₂
  refine core L P N1 k R (n + 1) lam εs t' (by omega) hΓ hΛ hη1 hη₂0
    hκ1.ne' hΩp htiltp htilt hsteer hζ (fun t ht ↦ hκseg t (Ioo_subset_Icc_self ht)) hW
      hc2 hc3 hd2 hd3
    fun t ht ↦ ?_
  have htJ : t ∈ Icc (R.tIn (n + 1)) t' := ⟨htin.trans ht.1, ht.2⟩
  have ht1J : R.tOne (n + 1) ∈ Icc (R.tIn (n + 1)) t' := ⟨htin, ht1⟩
  obtain ⟨hκlo, hκhi, hεA⟩ := hbox t htJ
  obtain ⟨hκ1lo, hκ1hi, -⟩ := hbox _ ht1J
  obtain ⟨-, hφ, hϑ0, hϑ, -, -, -, hχlo, hχhi⟩ := hB.1 t htJ
  exact boxes_at W L P N1 k R (n + 1) lam εs t hεs0 hεs hkK0 hkA0 hkE0 hCφ hCϑ hcLam
    hH2 hhalfK hepsA1 hs0 hs hϖ0 hϖ hκlo hκhi hκ1lo hκ1hi hεA he4 hφ hϑ0 hϑ hχlo hχhi (hsteer t ht)
    hk_c2 hk_c3 hk_d3 hk_d2

/-- The sign and shape facts M2 uses, read off valid windows, valid letters and an admissible
compatible design. -/
theorem letters (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (hW : W.Valid) (hL : L.Valid) (hP : P.Admissible) (hC : P.Compatible W) :
    0 ≤ W.Cphi ∧ 0 ≤ W.Cvth ∧ 0 ≤ P.cLam ∧ 0 ≤ P.H2 ∧ Continuous P.eta ∧ Continuous P.eta2 ∧
      (∀ s ≥ 1, P.eta s = 1) ∧ (∀ y ≤ 0, P.eta2 y = 0) ∧
      0 ≤ L.kKappa ∧ 0 ≤ L.kEpsA ∧ 0 ≤ L.kE4 := by
  have hcLam := hP.cLam_pos
  have hH2 := hP.one_le_H2
  have hCphi : 0 ≤ W.Cphi := by
    have := hC.Cphi_gt
    nlinarith
  refine ⟨hCphi, by linarith [hW.Cvth_gt], hcLam.le, by linarith, hP.eta_smooth.continuous,
    hP.eta2_smooth.continuous, fun s hs ↦ hP.eta_one s hs, fun y hy ↦ ?_, hL.kKappa_pos.le,
    hL.kEpsA_pos.le, hL.kE4_pos.le⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  exact absurd (hP.eta2_support hmem).1 (not_lt.2 hy)

end AffineCore.Skeleton.StageAux.SteerReductionVorticity
