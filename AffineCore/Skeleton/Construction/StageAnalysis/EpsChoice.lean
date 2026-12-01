/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Letters
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
import Mathlib.Topology.Sheaves.Init

/-!
# Choosing the error size of Lemma S

`SmallEnough W L P ε εs` is the list of 163 smallness conditions on the stage error size `εs` (book
chapter 18, "Boxes as propositions"). Each condition compares continuous functions of `εs` that are
strictly ordered at `εs = 0`, so it holds near zero. `eventually_smallEnough` intersects them in the
neighbourhood filter, and `exists_pos_forall_smallEnough` turns this into a cap `εs₁ > 0` below
which every condition holds, which `AffineCore.StageAnalysis.SmallEnoughInhabited` uses.
-/

public section

noncomputable section
open Real Set Filter Topology

namespace AffineCore.Construction.StageAnalysis.EpsChoice

open AffineCore.StageAnalysis

/-- A strict inequality `f 0 < g 0` between continuous functions persists as `f < g` near zero. -/
private theorem eventually_lt_nhds_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h0 : f 0 < g 0) :
    ∀ᶠ x : ℝ in 𝓝 0, f x < g x :=
  hf.continuousAt.eventually_lt hg.continuousAt h0

/-- A relation implied by `<` between continuous functions strictly ordered at zero holds near
zero. -/
private theorem eventually_rel_nhds_zero {R : ℝ → ℝ → Prop} (hR : ∀ a b, a < b → R a b)
    {f g : ℝ → ℝ} (hfg : Continuous fun x ↦ (f x, g x)) (h0 : f 0 < g 0) :
    ∀ᶠ x : ℝ in 𝓝 0, R (f x) (g x) :=
  (eventually_lt_nhds_zero hfg.fst hfg.snd h0).mono fun _ ↦ hR _ _

set_option maxHeartbeats 800000 in
-- `fun_prop`, `simp` and `linarith` once for each of the about 180 inequalities of `SmallEnough`
set_option linter.unusedSimpArgs false in
/-- For valid windows, an admissible and compatible design, any stage letters and `ε > 0`, the
conditions `SmallEnough W L P ε εs` hold for all `εs` near zero. -/
private theorem eventually_smallEnough {W : StageWindows} (hW : W.Valid) {P : DesignParams}
    (hP : P.Admissible)
    (hPW : P.Compatible W) (L : StageLetters) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ εs : ℝ in 𝓝 0, SmallEnough W L P ε εs := by
  have hε2 : 0 < 2 * ε := by linarith
  have hCS : 1 < W.CS := hW.CS_gt
  have hCvth : 1 < W.Cvth := hW.Cvth_gt
  have hcvth : 0 < W.cvth := hW.cvth_pos
  have hcvth2 : W.cvth < 2 / 3 := hW.cvth_lt
  have hzLo : 0 < W.zetaLo := hW.zetaLo_pos
  have hzLo1 : W.zetaLo < 1 := hW.zetaLo_lt_one
  have hzHi : 3 / 2 < W.zetaHi := hW.zetaHi_gt
  have hGlo : W.Glo < 1 + I0 := hW.Glo_lt
  have hGhi : 1 + W.vbar < W.Ghi := hW.Ghi_gt
  have hGallLo : W.GallLo < 1 := hW.GallLo_lt
  have hGallHi : W.Ghi ≤ W.GallHi := hW.GallHi_ge
  have hcA : W.cA < 1 := hW.cA_lt_one
  have hCtl : 0 < W.Ctl := hW.Ctl_pos
  have hcW : W.cW < 1 / 3 := hW.cW_lt
  have hz2 : W.zeta2Lo < 15 / 16 := hW.zeta2Lo_lt
  have hvbar : 3 / 2 < W.vbar := hW.vbar_gt
  have hCW : 1 + W.vbar < W.CW := hW.CW_gt
  have hCphi : P.cLam * P.H2 < W.Cphi := hPW.Cphi_gt
  have hCWall : 1 + P.cLam < W.CWall := hPW.CWall_gt
  have hcv : max W.vbar (P.cLam - 1 / 2) < W.cv := hPW.cv_gt
  have hcvpos : 0 < W.cv := lt_trans (by linarith) (lt_of_le_of_lt (le_max_left _ _) hcv)
  have hCOmcv : W.cv < W.COmHat := lt_of_le_of_lt (le_max_left _ _) hPW.COmHat_gt
  have hCOm1 : 1 < W.COmHat := by grind
  have hCst : 4 + P.cLam + P.Lambda1⁻¹ < W.Cst := hPW.Cst_gt
  have hCh : P.sStar < W.Ch := hPW.Ch_gt
  have hs0 : 0 < P.sStar := hP.sStar_pos
  have hsinCh : Real.sin P.sStar < W.Ch := lt_trans (Real.sin_lt hs0) hCh
  have hpsi : P.sStar < P.psiPlus := by
    have hz : 0 < P.cLam * P.Lambda1 * P.H2 * Real.sin P.sStar :=
      mul_pos (mul_pos (mul_pos hP.cLam_pos hP.Lambda1_pos) (by linarith [hP.one_le_H2]))
        (Real.sin_pos_of_pos_of_lt_pi hs0 (hP.sStar_lt_one.trans (by linarith [Real.pi_gt_three])))
    change P.sStar < P.sStar + 6 / 5 * (P.cLam * P.Lambda1 * P.H2 * Real.sin P.sStar)
    linarith
  have hblend : 0 < blendScale W := by unfold blendScale; positivity
  have hcsig : W.cSig < Real.exp (1 + I0) := Real.exp_lt_exp.mpr hGlo
  have hCSig : 3 / 2 * Real.exp (1 + W.vbar) < W.CSig :=
    mul_lt_mul'' hzHi (Real.exp_lt_exp.mpr hGhi) (by norm_num) (Real.exp_pos _).le
  have hCK : 2 * W.zetaHi * (W.zetaLo ^ 2)⁻¹ * (1 / 4) < W.CK :=
    mul_lt_of_lt_one_right (by positivity) (by norm_num)
  have hlogLo : Real.log W.zetaLo < 0 := Real.log_neg hzLo hzLo1
  have hlogHi : Real.log (3 / 2) < Real.log W.zetaHi := Real.log_lt_log (by norm_num) hzHi
  have hrhoP : Real.log (3 / 2) < W.rhoPlus := hlogHi
  have hrhoM : 0 < W.rhoMinus := by change 0 < -Real.log W.zetaLo; linarith
  have hcvε : W.cv ≤ (1 + ε) * W.cv := le_mul_of_one_le_left hcvpos.le (by linarith)
  have hCWpos : 0 < W.CW := by linarith
  have hcSigpos : 0 < W.cSig := Real.exp_pos _
  have hpi2 : 0 < 2 / Real.pi := by positivity
  have hz2z : W.zeta2Lo < W.zetaLo := hW.zeta2Lo_lt_zetaLo
  -- one goal `∀ᶠ εs in 𝓝 0, c εs` for each inequality `c` among the fields of `SmallEnough`
  have H := Eventually.of_forall (f := 𝓝 (0 : ℝ)) fun εs ↦
    SmallEnough.mk (W := W) (L := L) (P := P) (ε := ε) (εs := εs)
  simp only [and_imp] at H
  repeat replace H := Eventually.mp ?_ H
  · exact H
  all_goals
    exact eventually_rel_nhds_zero (fun _ _ h ↦ by linarith only [h]) (by fun_prop)
      (by simp -failIfUnchanged only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one,
        one_mul, neg_zero, Real.exp_zero, Real.cos_zero]; linarith)

/-- There is a cap `εs₁ > 0` such that `SmallEnough W L P ε εs` holds for every `εs ∈ (0, εs₁]`. -/
theorem exists_pos_forall_smallEnough {W : StageWindows} (hW : W.Valid) {P : DesignParams}
    (hP : P.Admissible) (hPW : P.Compatible W) (L : StageLetters) {ε : ℝ} (hε : 0 < ε) :
    ∃ εs₁ : ℝ, 0 < εs₁ ∧ ∀ εs : ℝ, 0 < εs → εs ≤ εs₁ → SmallEnough W L P ε εs := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_smallEnough hW hP hPW L hε)
  refine ⟨δ / 2, half_pos hδ, fun εs h0 h1 ↦ hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos h0]
  linarith

end AffineCore.Construction.StageAnalysis.EpsChoice
