/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.PresentationCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

public import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation.Parity
import BoussinesqBlowup.Original.Lit.PotentialTheory

/-!
# The exact equation

The partial sum of the first `j₀` pieces solves the forced Boussinesq equations on the background
exactly, with the force defined as what is left (`thetaUpTo_solves`, `add_thetaUpTo_solves`). The
main piece is `thetaUpTo_one_solves`, from the algebraic identities `thetaUpTo_one_solves_auxIdTh`
and `thetaUpTo_one_solves_auxIdOm`, and `thetaUpTo_solves_step` adds one piece. The parity of the
pieces and the partial sums are in `BoussinesqBlowup.Layer.Iteration.ExactEquation.Parity`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Layer

open PDE
variable {κ : ℝ} {M : ℕ} {B : Background}

/-- The amplitudes `parA k` of the zero envelope vanish. -/
private theorem thetaUpTo_one_solves_auxParA0 (N : ℝ) (φ : R2 → ℝ) :
    ∀ k, parA N φ (fun _ ↦ (0 : ℝ)) k = fun _ ↦ 0
  | 0 => by funext x; simp [parA]
  | k + 1 => by
      funext x
      have ih := thetaUpTo_one_solves_auxParA0 N φ k
      simp only [parA, ih]
      have h0 : ∀ i, pdC i (fun _ : R2 ↦ (0 : ℂ)) = fun _ ↦ 0 := fun i ↦ by
        funext y; simp [pdC]
      have hT : parT N φ (fun _ ↦ (0 : ℂ)) x = 0 := by
        simp [parT, lapC, h0, pdC]
      rw [show (fun _ : R2 ↦ (0 : ℂ)) = fun _ ↦ 0 from rfl] at hT
      rw [hT, zero_div]

/-- The local velocity `uK` of the zero envelope vanishes. -/
theorem uK_zero_envelope (N : ℝ) (φ : R2 → ℝ) (ϑ : ℝ) (K : ℕ) :
    uK N φ ϑ (fun _ ↦ (0 : ℝ)) K = fun _ ↦ 0 := by
  have hA : parAK N φ (fun _ ↦ (0 : ℝ)) K = fun _ ↦ 0 := by
    funext x; unfold parAK
    exact Finset.sum_eq_zero fun k _ ↦ by rw [thetaUpTo_one_solves_auxParA0 N φ k]
  have hψ : psiK N φ ϑ (fun _ ↦ (0 : ℝ)) K = fun _ ↦ 0 := by
    funext x; simp [psiK, hA]
  funext x
  simp [uK, perpGrad, hψ, pd]

/-- Advection of a finite sum of differentiable functions is the sum of the advections. -/
private theorem thetaUpTo_one_solves_auxAdvSum (u : R2 → R2) {ι : Type*} (s : Finset ι)
    (f : ι → R2 → ℝ) (x : R2)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    advect u (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, advect u (f i) x := by
  simp only [advect, pd]
  rw [fderiv_fun_sum hf]
  simp only [FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- `y ↦ sin (phase)` is differentiable when the phase is. -/
private theorem thetaUpTo_one_solves_auxSin (X : ℝ → R2 → ℝ) (N : ℝ) (l : ℕ) (q : Fin 2) (t : ℝ)
    (hX : Differentiable ℝ (X t)) :
      Differentiable ℝ (fun y ↦ Real.sin (Pres2.phase X N l q t y)) := by
  have : Differentiable ℝ (fun y ↦ Pres2.phase X N l q t y) := by
    unfold Pres2.phase; fun_prop
  exact Real.differentiable_sin.comp this

/-- Advection of the realised temperature of a presentation: the advection of each coefficient times
the sine plus each coefficient times the advection of the sine. -/
theorem advect_realTrig (X : ℝ → R2 → ℝ) (N : ℝ) (P : Analysis.Pres) (t : ℝ)
    (hX : Differentiable ℝ (X t)) (hP : ∀ l (s : Fin 2), Differentiable ℝ (P.g l s t))
    (u : R2 → R2) (x : R2) :
    advect u (realTrig X N P t) x =
      (∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
        advect u (P.g l q t) x * Real.sin (Pres2.phase X N l q t x)) +
      ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
        P.g l q t x * advect u (fun y ↦ Real.sin (Pres2.phase X N l q t y)) x := by
  have hrt : realTrig X N P t = fun y ↦ ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
      P.g l q t y * Real.sin (Pres2.phase X N l q t y) := rfl
  rw [hrt, ← Finset.sum_add_distrib]
  have hdq : ∀ l (q : Fin 2),
      DifferentiableAt ℝ (fun y ↦ P.g l q t y * Real.sin (Pres2.phase X N l q t y)) x :=
    fun l q ↦ ((hP l q) x).mul ((thetaUpTo_one_solves_auxSin X N l q t hX) x)
  rw [thetaUpTo_one_solves_auxAdvSum u _ _ x (fun l _ ↦ by fun_prop)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_add_distrib, thetaUpTo_one_solves_auxAdvSum u _ _ x (fun q _ ↦ hdq l q)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact (advect_add_sub_mul u ((hP l q) x) ((thetaUpTo_one_solves_auxSin X N l q t hX) x)).2.2

/-- The realisation of the dot product of the local velocity with `presGrad` of a temperature
presentation is the advection of its realised temperature by the local velocity `uMfun`. -/
private theorem thetaUpTo_one_solves_auxDot {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (N : ℝ) (t : ℝ)
    (Pω : Analysis.Pres) (Qθ : Analysis.Pres) (hX : Differentiable ℝ (R.X t))
    (hA : ∀ (l : ℕ) (q : Fin 2),
      Differentiable ℝ (parAK N (fun y ↦ (l : ℝ) * R.X t y) (Pω.g l q t) M))
    (hQ : ∀ l (s : Fin 2), Differentiable ℝ (Qθ.g l s t)) (x : R2) :
    realTrig R.X N (Analysis.Pres.dot (fun m ↦ uMpres M R.X N Pω m)
      (fun m ↦ presGrad R.X N m Qθ)) t x =
      advect (uMfun M R.X N Pω t) (realTrig R.X N Qθ t) x := by
  rw [(realTrig_mul R.X N Analysis.Pres.zero Analysis.Pres.zero (fun m ↦ uMpres M R.X N Pω m)
    (fun m ↦ presGrad R.X N m Qθ) t x).2]
  simp only [advect, Fin.sum_univ_two]
  rw [← uMpres_real M R.X N Pω t hX hA 0 x, ← uMpres_real M R.X N Pω t hX hA 1 x,
    (realTrig_presGrad R.X N Qθ t 0 hX hQ x).1, (realTrig_presGrad R.X N Qθ t 1 hX hQ x).1]

/-- The frozen velocity against the background gradient, `G · uFrFun`, is minus the sum of `pCoef`
times the coefficients times the sines. -/
private theorem thetaUpTo_one_solves_auxFr {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (N : ℝ) (P : Analysis.Pres)
    (t : ℝ) (x : R2) :
    B.G t 0 * uFrFun R.X N (R.xi N) P t x 0 + B.G t 1 * uFrFun R.X N (R.xi N) P t x 1 =
      -∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
        pCoef l (R.xi N t) (B.G t) * P.g l q t x * Real.sin (Pres2.phase R.X N l q t x) := by
  have h : ∀ l (q : Fin 2), B.G t 0 * uFr (R.xi N t) l (Pres2.phase R.X N l q t) (P.g l q t) x 0 +
      B.G t 1 * uFr (R.xi N t) l (Pres2.phase R.X N l q t) (P.g l q t) x 1 =
      -(pCoef l (R.xi N t) (B.G t) * P.g l q t x * Real.sin (Pres2.phase R.X N l q t x)) := by
    intro l q
    rw [← inner_uFr_G R N l q (P.g l q t) t x]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [uFrFun, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact h l q

/-- The algebraic identity behind Lemma 4.7(i) for the temperature: the linearised operator
`LmodeTh` summed over the harmonics of piece `j` equals its good force plus the error it passes on,
minus the advection terms of the exact nonlinear equation (by the background, by the exact
velocities of the piece and of the earlier pieces, and of the background temperature). -/
private theorem thetaUpTo_one_solves_auxIdTh {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (N : ℝ)
    (Z : ℕ → Pres2) (j : ℕ) (t : ℝ) (x : R2)
    (hX : Differentiable ℝ (R.X t))
    (hZ : ∀ l (q : Fin 2), Differentiable ℝ ((Z j).th.g l q t))
    (hS : ∀ l (q : Fin 2), Differentiable ℝ ((Def46.sumTo Z j).th.g l q t))
    (hAj : ∀ (l : ℕ) (q : Fin 2),
      Differentiable ℝ (parAK N (fun y ↦ (l : ℝ) * R.X t y) ((Z j).om.g l q t) M))
    (hAs : ∀ (l : ℕ) (q : Fin 2),
      Differentiable ℝ (parAK N (fun y ↦ (l : ℝ) * R.X t y) ((Def46.sumTo Z (j - 1)).om.g l q t) M))
    (hL : (Z j).om.L = (Z j).th.L) :
    ∑ l ∈ Finset.range ((Z j).th.L + 1), ∑ q : Fin 2,
        LmodeTh R N l q ((Z j).th.g l q t) ((Z j).om.g l q t) t x =
      Def46.FgTh R N Z j t x + realTrig R.X N (Def46.FtTh R N Z j) t x
        - advect (B.U t) (Pres2.realTh R.X N (Z j) t) x
        - advect (Def46.uEx R N (Z j) t) (Pres2.realTh R.X N (Def46.sumTo Z j) t) x
        - advect (Def46.uEx R N (Def46.sumTo Z (j - 1)) t) (Pres2.realTh R.X N (Z j) t) x
        - advect (Def46.uEx R N (Z j) t) (B.Th t) x := by
  set P := Z j
  set θ := Pres2.realTh R.X N P t
  have hθeq : θ = realTrig R.X N P.th t := rfl
  set Sj := Pres2.realTh R.X N (Def46.sumTo Z j) t
  set uM := uMfun M R.X N P.om t with huM
  set uMo := uMfun M R.X N (Def46.sumTo Z (j - 1)).om t
  set A := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    P.th.g l q t x * advect (B.PMU M t) (fun y ↦ Real.sin (Pres2.phase R.X N l q t y)) x with hA
  set Bm := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    advect (B.PMU M t) (P.th.g l q t) x * Real.sin (Pres2.phase R.X N l q t x) with hBm
  set B1 := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    advect (B.PMU 1 t) (P.th.g l q t) x * Real.sin (Pres2.phase R.X N l q t x) with hB1
  set Cp := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    pCoef l (R.xi N t) (B.G t) * P.om.g l q t x * Real.sin (Pres2.phase R.X N l q t x) with hCp
  set D := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    P.th.g l q t x * (N * l) * R.RX t x * Real.cos (Pres2.phase R.X N l q t x) with hD
  have hLHS : ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
      LmodeTh R N l q (P.th.g l q t) (P.om.g l q t) t x = -A - B1 + Cp + D := by
    rw [hA, hB1, hCp, hD]
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    unfold LmodeTh
    ring
  have Ladd : ∀ P' Q' : Analysis.Pres, realTrig R.X N (Analysis.Pres.add P' Q') t x =
      realTrig R.X N P' t x + realTrig R.X N Q' t x :=
    fun P' Q' ↦ (realTrig_linear R.X N P' Q' (fun _ _ ↦ 0) t x).1
  have Lneg : ∀ P' : Analysis.Pres, realTrig R.X N (Analysis.Pres.neg P') t x =
      -realTrig R.X N P' t x :=
    fun P' ↦ (realTrig_linear R.X N P' P' (fun _ _ ↦ 0) t x).2.1
  have Lsmul : ∀ (a : ℝ → R2 → ℝ) (P' : Analysis.Pres),
      realTrig R.X N (Analysis.Pres.smulFun a P') t x =
      a t x * realTrig R.X N P' t x :=
    fun a P' ↦ (realTrig_linear R.X N P' P' a t x).2.2.1
  have Lpos : ∀ P' : Analysis.Pres, realTrig R.X N P' t x =
      realTrig R.X N (Analysis.Pres.Ppos P') t x + Analysis.Pres.P0 P' t x :=
    fun P' ↦ (realTrig_linear R.X N P' P' (fun _ _ ↦ 0) t x).2.2.2
  have hPMU : advect (B.PMU M t) θ x = Bm + A := by
    rw [hθeq, advect_realTrig R.X N P.th t hX hZ]
  have hgoodTr : Def46.FgTh_transport R N Z j t x = advect (B.U t) θ x - advect (B.PMU M t) θ x :=
    (advect_add_sub_vel _ _ _ _).2
  have hFtTr : realTrig R.X N (Def46.FtTh_transport R N Z j) t x = Bm - B1 := by
    unfold Def46.FtTh_transport
    rw [Ladd, Lsmul, Lsmul, realTrig_presGradCoeff, realTrig_presGradCoeff, hBm, hB1,
        ← Finset.sum_sub_distrib]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [advect]
    ring
  have hQuad : realTrig R.X N (Def46.FtTh_quad R N Z j) t x + Def46.FgTh_quad R N Z j t x =
      advect uM Sj x + advect uMo θ x := by
    unfold Def46.FtTh_quad Def46.FgTh_quad
    rw [← Lpos]
    unfold Def46.quadTh
    rw [Ladd, thetaUpTo_one_solves_auxDot R N t _ _ hX hAj hS x,
        thetaUpTo_one_solves_auxDot R N t _ _ hX hAs hZ x]
    rfl
  have hLeakS : Def46.FgTh_leakSelf R N Z j t x =
      advect (Def46.uEx R N P t) Sj x - advect uM Sj x := (advect_add_sub_vel _ _ _ _).2
  have hLeakO : Def46.FgTh_leakOlder R N Z j t x =
      advect (Def46.uEx R N (Def46.sumTo Z (j - 1)) t) θ x - advect uMo θ x :=
    (advect_add_sub_vel _ _ _ _).2
  have hBrace : Def46.FgTh_brace R N Z j t x =
      advect (Def46.uEx R N P t) (B.Th t) x - advect uM (B.PMTh M t) x := rfl
  have hTay : realTrig R.X N (Def46.FtTh_taylor R N Z j) t x =
      advect uM (B.PMTh M t) x - advect uM (B.PMTh 1 t) x := by
    unfold Def46.FtTh_taylor
    rw [Ladd, Lsmul, Lsmul,
      ← uMpres_real M R.X N P.om t hX hAj 0 x, ← uMpres_real M R.X N P.om t hX hAj 1 x]
    simp only [advect, huM]
    ring
  have hFro : realTrig R.X N (Def46.FtTh_frozen R N Z j) t x = advect uM (B.PMTh 1 t) x + Cp := by
    unfold Def46.FtTh_frozen
    rw [Ladd, Lsmul, Lsmul, Ladd, Ladd, Lneg, Lneg,
      ← uMpres_real M R.X N P.om t hX hAj 0 x, ← uMpres_real M R.X N P.om t hX hAj 1 x,
      ← uFrPres_real R.X N (R.xi N) P.om t 0 x, ← uFrPres_real R.X N (R.xi N) P.om t 1 x]
    have hfr := thetaUpTo_one_solves_auxFr R N P.om t x
    rw [show P.om.L = P.th.L from hL] at hfr
    simp only [advect, pd_PMTh_one, huM, hCp]
    linarith [hfr]
  have hRX : Def46.FgTh_RX R N Z j t x = D := by
    simp only [hD, Def46.FgTh_RX]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hFg : Def46.FgTh R N Z j t x = Def46.FgTh_quad R N Z j t x +
      Def46.FgTh_leakSelf R N Z j t x +
      Def46.FgTh_leakOlder R N Z j t x + Def46.FgTh_brace R N Z j t x +
        Def46.FgTh_transport R N Z j t x +
      Def46.FgTh_RX R N Z j t x := rfl
  have hFt : realTrig R.X N (Def46.FtTh R N Z j) t x =
      realTrig R.X N (Def46.FtTh_quad R N Z j) t x +
      realTrig R.X N (Def46.FtTh_taylor R N Z j) t x +
        realTrig R.X N (Def46.FtTh_frozen R N Z j) t x +
      realTrig R.X N (Def46.FtTh_transport R N Z j) t x := by
    unfold Def46.FtTh
    rw [Ladd, Ladd, Ladd]
  rw [hLHS, hFg, hFt]
  linarith [hPMU, hgoodTr, hFtTr, hQuad, hLeakS, hLeakO, hBrace, hTay, hFro, hRX]

/-- `y ↦ cos (phase)` is differentiable when the phase is. -/
private theorem thetaUpTo_one_solves_auxCos (X : ℝ → R2 → ℝ) (N : ℝ) (l : ℕ) (q : Fin 2) (t : ℝ)
    (hX : Differentiable ℝ (X t)) :
      Differentiable ℝ (fun y ↦ Real.cos (Pres2.phase X N l q t y)) := by
  have : Differentiable ℝ (fun y ↦ Pres2.phase X N l q t y) := by
    unfold Pres2.phase; fun_prop
  exact Real.differentiable_cos.comp this

/-- The partial derivative of `sin (N l X + slot phase)` is `cos (...) N l ∂X`. -/
theorem pd_sin_phase (X : ℝ → R2 → ℝ) (N : ℝ) (l : ℕ) (q : Fin 2) (t : ℝ)
    (hX : Differentiable ℝ (X t))
    (m : Fin 2) (x : R2) :
    pd m (fun y ↦ Real.sin (Pres2.phase X N l q t y)) x =
      Real.cos (Pres2.phase X N l q t x) * (N * l * pd m (X t) x) := by
  have hφ : HasFDerivAt (fun y ↦ Pres2.phase X N l q t y) ((N * l) • fderiv ℝ (X t) x) x := by
    unfold Pres2.phase
    exact ((hX x).hasFDerivAt.const_mul (N * l)).add_const _
  have h : HasFDerivAt (fun y ↦ Real.sin (Pres2.phase X N l q t y))
      (Real.cos (Pres2.phase X N l q t x) • ((N * l) • fderiv ℝ (X t) x)) x :=
    (Real.hasDerivAt_sin _).comp_hasFDerivAt x hφ
  simp only [pd]
  rw [h.fderiv]
  simp [smul_eq_mul]

/-- Advection of the realised vorticity of a presentation, coefficient by coefficient and through
the cosines. -/
theorem advect_realOm (X : ℝ → R2 → ℝ) (N : ℝ) (P : Pres2) (t : ℝ)
    (hX : Differentiable ℝ (X t)) (hP : ∀ l (s : Fin 2), Differentiable ℝ (P.om.g l s t))
    (u : R2 → R2) (x : R2) :
    advect u (Pres2.realOm X N P t) x =
      (∑ l ∈ Finset.range (P.om.L + 1), ∑ q : Fin 2,
        advect u (P.om.g l q t) x * Real.cos (Pres2.phase X N l q t x)) +
      ∑ l ∈ Finset.range (P.om.L + 1), ∑ q : Fin 2,
        P.om.g l q t x * advect u (fun y ↦ Real.cos (Pres2.phase X N l q t y)) x := by
  have hrt : Pres2.realOm X N P t = fun y ↦ ∑ l ∈ Finset.range (P.om.L + 1), ∑ q : Fin 2,
      P.om.g l q t y * Real.cos (Pres2.phase X N l q t y) := rfl
  rw [hrt, ← Finset.sum_add_distrib]
  have hdq : ∀ l (q : Fin 2),
      DifferentiableAt ℝ (fun y ↦ P.om.g l q t y * Real.cos (Pres2.phase X N l q t y)) x :=
    fun l q ↦ ((hP l q) x).mul ((thetaUpTo_one_solves_auxCos X N l q t hX) x)
  rw [thetaUpTo_one_solves_auxAdvSum u _ _ x (fun l _ ↦ by fun_prop)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_add_distrib, thetaUpTo_one_solves_auxAdvSum u _ _ x (fun q _ ↦ hdq l q)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact (advect_add_sub_mul u ((hP l q) x) ((thetaUpTo_one_solves_auxCos X N l q t hX) x)).2.2

/-- `presGradCoeff i` commutes with `omToTrig`. -/
theorem presGradCoeff_omToTrig (i : Fin 2) (Q : Analysis.Pres) :
    presGradCoeff i (omToTrig Q) = omToTrig (presGradCoeff i Q) := by
  simp only [presGradCoeff, omToTrig, Analysis.Pres.mk.injEq, true_and]
  funext l s t x
  by_cases hs : s = 0
  · simp only [hs, ite_true]
    simp only [pd]
    rw [show (fun x ↦ -Q.g l 1 t x) = -(Q.g l 1 t) from rfl, fderiv_neg]
    rfl
  · simp only [hs, ite_false]

/-- `omToTrig` keeps differentiability of the coefficients. -/
theorem differentiable_omToTrig_coef (Q : Analysis.Pres) (t : ℝ)
    (hQ : ∀ l (s : Fin 2), Differentiable ℝ (Q.g l s t)) :
    ∀ l (s : Fin 2), Differentiable ℝ ((omToTrig Q).g l s t) := by
  intro l s
  by_cases hs : s = 0
  · have : (omToTrig Q).g l s t = fun x ↦ -Q.g l 1 t x := by funext x; simp [omToTrig, hs]
    rw [this]; exact (hQ l 1).neg
  · have : (omToTrig Q).g l s t = Q.g l 0 t := by funext x; simp [omToTrig, hs]
    rw [this]; exact hQ l 0

/-- Realising `requad` coefficients against the sines of the two slots gives back the cosine and
sine sums. -/
theorem requad_sum_sin (X : ℝ → R2 → ℝ) (N : ℝ) (l : ℕ) (t : ℝ) (x : R2)
    (a b : Fin 2 → ℝ) :
    (∑ s : Fin 2, (∑ q : Fin 2, requad q 0 (b q) s) * Real.sin (Pres2.phase X N l s t x) =
      ∑ q : Fin 2, b q * Real.cos (Pres2.phase X N l q t x)) ∧
    (∑ s : Fin 2, (∑ q : Fin 2, requad q (a q) 0 s) * Real.sin (Pres2.phase X N l s t x) =
      ∑ q : Fin 2, a q * Real.sin (Pres2.phase X N l q t x)) := by
  constructor
  · simp [Fin.sum_univ_two, requad, Pres2.phase, Analysis.slotPhase, Real.sin_add_pi_div_two,
      Real.cos_add_pi_div_two]
    ring
  · simp [Fin.sum_univ_two, requad, Pres2.phase, Analysis.slotPhase, Real.sin_add_pi_div_two]

/-- The horizontal component of the wave vector is `N ∂₀X(0)`. -/
private theorem thetaUpTo_one_solves_auxXi0 {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (N : ℝ) (t : ℝ) :
    R.xi N t 0 = N * pd 0 (R.X t) 0 := by
  have h := (fderiv_poly_eval_zero_e (R.Xt t)).1
  change (N • R.xiN t) 0 = N * fderiv ℝ (Analysis.Poly.eval (R.Xt t)) 0 (e 0)
  rw [h]; rfl

/-- The algebraic identity behind Lemma 4.7(i) for the vorticity: `LmodeOm` summed over the
harmonics of piece `j` equals its good force plus the passed on error plus the buoyancy torque,
minus the advection terms of the exact equation. -/
private theorem thetaUpTo_one_solves_auxIdOm {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (N : ℝ)
    (Z : ℕ → Pres2) (j : ℕ) (t : ℝ) (x : R2)
    (hX : Differentiable ℝ (R.X t))
    (hZ : ∀ l (q : Fin 2), Differentiable ℝ ((Z j).th.g l q t))
    (hZo : ∀ l (q : Fin 2), Differentiable ℝ ((Z j).om.g l q t))
    (hSo : ∀ l (q : Fin 2), Differentiable ℝ ((Def46.sumTo Z j).om.g l q t))
    (hAj : ∀ (l : ℕ) (q : Fin 2),
      Differentiable ℝ (parAK N (fun y ↦ (l : ℝ) * R.X t y) ((Z j).om.g l q t) M))
    (hAs : ∀ (l : ℕ) (q : Fin 2),
      Differentiable ℝ (parAK N (fun y ↦ (l : ℝ) * R.X t y) ((Def46.sumTo Z (j - 1)).om.g l q t) M))
    (hL : (Z j).om.L = (Z j).th.L) :
    ∑ l ∈ Finset.range ((Z j).th.L + 1), ∑ q : Fin 2,
        LmodeOm R N l q ((Z j).th.g l q t) ((Z j).om.g l q t) t x =
      Def46.FgOm R N Z j t x + realTrig R.X N (Def46.FtOmTrig R N Z j) t x
        + κ * pd 0 (Pres2.realTh R.X N (Z j) t) x
        - advect (B.U t) (Pres2.realOm R.X N (Z j) t) x
        - advect (Def46.uEx R N (Z j) t) (Pres2.realOm R.X N (Def46.sumTo Z j) t) x
        - advect (Def46.uEx R N (Def46.sumTo Z (j - 1)) t) (Pres2.realOm R.X N (Z j) t) x
        - advect (Def46.uEx R N (Z j) t) (B.Om t) x := by
  set P := Z j
  set wom := Pres2.realOm R.X N P t with hwom
  set So := Pres2.realOm R.X N (Def46.sumTo Z j) t
  set uM := uMfun M R.X N P.om t with huM
  set uMo := uMfun M R.X N (Def46.sumTo Z (j - 1)).om t
  have hro : ∀ P' : Pres2, realTrig R.X N (omToTrig P'.om) t = Pres2.realOm R.X N P' t :=
    fun P' ↦ funext fun y ↦ ((realTrig_omToTrig R.X N P' P'.om t y).1).symm
  have Ladd : ∀ P' Q' : Analysis.Pres, realTrig R.X N (Analysis.Pres.add P' Q') t x =
      realTrig R.X N P' t x + realTrig R.X N Q' t x :=
    fun P' Q' ↦ (realTrig_linear R.X N P' Q' (fun _ _ ↦ 0) t x).1
  have Lsmul : ∀ (a : ℝ → R2 → ℝ) (P' : Analysis.Pres),
      realTrig R.X N (Analysis.Pres.smulFun a P') t x =
      a t x * realTrig R.X N P' t x :=
    fun a P' ↦ (realTrig_linear R.X N P' P' a t x).2.2.1
  have Lpos : ∀ P' : Analysis.Pres, realTrig R.X N P' t x =
      realTrig R.X N (Analysis.Pres.Ppos P') t x + Analysis.Pres.P0 P' t x :=
    fun P' ↦ (realTrig_linear R.X N P' P' (fun _ _ ↦ 0) t x).2.2.2
  set A := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    P.om.g l q t x * advect (B.PMU M t) (fun y ↦ Real.cos (Pres2.phase R.X N l q t y)) x with hA
  set Bm := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    advect (B.PMU M t) (P.om.g l q t) x * Real.cos (Pres2.phase R.X N l q t x) with hBm
  set B1 := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    advect (B.PMU 1 t) (P.om.g l q t) x * Real.cos (Pres2.phase R.X N l q t x) with hB1
  set T := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    κ * ((l : ℝ) * (R.xi N t) 0) * P.th.g l q t x * Real.cos (Pres2.phase R.X N l q t x) with hT
  set D := ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
    P.om.g l q t x * (N * l) * R.RX t x * Real.sin (Pres2.phase R.X N l q t x) with hD
  have hLHS : ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
      LmodeOm R N l q (P.th.g l q t) (P.om.g l q t) t x = -A - B1 + T - D := by
    rw [hA, hB1, hT, hD]
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    unfold LmodeOm
    ring
  have hPMU : advect (B.PMU M t) wom x = Bm + A := by
    rw [hwom, advect_realOm R.X N P t hX hZo, hBm, hA, hL]
  have hgoodTr : Def46.FgOm_transport R N Z j t x = advect (B.U t) wom x -
      advect (B.PMU M t) wom x :=
    (advect_add_sub_vel _ _ _ _).2
  have hPGC : ∀ m : Fin 2, realTrig R.X N (presGradCoeff m (omToTrig P.om)) t x =
      ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
        pd m (P.om.g l q t) x * Real.cos (Pres2.phase R.X N l q t x) := by
    intro m
    rw [presGradCoeff_omToTrig,
      show presGradCoeff m P.om = (⟨P.th, presGradCoeff m P.om⟩ : Pres2).om from rfl, hro, ← hL]
    rfl
  have hFtTr : realTrig R.X N (Def46.FtOm_transport R N Z j) t x = Bm - B1 := by
    unfold Def46.FtOm_transport
    rw [Ladd, Lsmul, Lsmul, hPGC, hPGC, hBm, hB1, ← Finset.sum_sub_distrib]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [advect]
    ring
  have hQuad : realTrig R.X N (Def46.FtOm_quad R N Z j) t x + Def46.FgOm_quad R N Z j t x =
      advect uM So x + advect uMo wom x := by
    unfold Def46.FtOm_quad Def46.FgOm_quad
    rw [← Lpos]
    unfold Def46.quadOm
    rw [Ladd, thetaUpTo_one_solves_auxDot R N t _ _ hX hAj (differentiable_omToTrig_coef _ t hSo) x,
      thetaUpTo_one_solves_auxDot R N t _ _ hX hAs (differentiable_omToTrig_coef _ t hZo) x, hro,
      hro]
  have hLeakS : Def46.FgOm_leakSelf R N Z j t x =
      advect (Def46.uEx R N P t) So x - advect uM So x := (advect_add_sub_vel _ _ _ _).2
  have hLeakO : Def46.FgOm_leakOlder R N Z j t x =
      advect (Def46.uEx R N (Def46.sumTo Z (j - 1)) t) wom x - advect uMo wom x :=
    (advect_add_sub_vel _ _ _ _).2
  have hBrace : Def46.FgOm_brace R N Z j t x =
      advect (Def46.uEx R N P t) (B.Om t) x - advect uM (B.PMOm M t) x := rfl
  have hTay : realTrig R.X N (Def46.FtOm_taylor R N Z j) t x = advect uM (B.PMOm M t) x := by
    unfold Def46.FtOm_taylor
    rw [Ladd, Lsmul, Lsmul, ← uMpres_real M R.X N P.om t hX hAj 0 x,
        ← uMpres_real M R.X N P.om t hX hAj 1 x]
    simp only [advect, huM]
    ring
  have hCurv : realTrig R.X N (Def46.FtOm_torqueCurv R N Z j) t x =
      -(κ * ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
        P.th.g l q t x * (N * l * (pd 0 (R.X t) x - pd 0 (R.X t) 0)) *
          Real.cos (Pres2.phase R.X N l q t x)) := by
    unfold realTrig Def46.FtOm_torqueCurv
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(requad_sum_sin R.X N l t x (fun _ ↦ 0) _).1, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hEnv : realTrig R.X N (Def46.FtOm_torqueEnv R N Z j) t x =
      -(κ * ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
        pd 0 (P.th.g l q t) x * Real.sin (Pres2.phase R.X N l q t x)) := by
    unfold realTrig Def46.FtOm_torqueEnv
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(requad_sum_sin R.X N l t x _ (fun _ ↦ 0)).2, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hdθ : pd 0 (Pres2.realTh R.X N P t) x =
      (∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
        pd 0 (P.th.g l q t) x * Real.sin (Pres2.phase R.X N l q t x)) +
      ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
        P.th.g l q t x * (Real.cos (Pres2.phase R.X N l q t x) * (N * l * pd 0 (R.X t) x)) := by
    have h := advect_realTrig R.X N P.th t hX hZ (fun _ ↦ e 0) x
    have hadv : ∀ f : R2 → ℝ, advect (fun _ ↦ e 0) f x = pd 0 f x := fun f ↦ by simp [advect, e]
    simp only [hadv] at h
    rw [show Pres2.realTh R.X N P t = realTrig R.X N P.th t from rfl, h]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [pd_sin_phase R.X N l q t hX 0 x]
  have hTorque : κ * pd 0 (Pres2.realTh R.X N P t) x +
      realTrig R.X N (Def46.FtOm_torqueEnv R N Z j) t x +
      realTrig R.X N (Def46.FtOm_torqueCurv R N Z j) t x = T := by
    rw [hdθ, hEnv, hCurv, hT, thetaUpTo_one_solves_auxXi0 R N t]
    rw [mul_add]
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hRX : Def46.FgOm_RX R N Z j t x = -D := by
    rw [hD]
    change -(∑ l ∈ Finset.range ((Z j).om.L + 1), ∑ q : Fin 2,
      (Z j).om.g l q t x * (N * l * R.RX t x) * Real.sin (Pres2.phase R.X N l q t x)) = _
    rw [hL]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hFg : Def46.FgOm R N Z j t x = Def46.FgOm_quad R N Z j t x +
      Def46.FgOm_leakSelf R N Z j t x +
      Def46.FgOm_leakOlder R N Z j t x + Def46.FgOm_brace R N Z j t x +
        Def46.FgOm_transport R N Z j t x +
      Def46.FgOm_RX R N Z j t x := rfl
  have hFt : realTrig R.X N (Def46.FtOmTrig R N Z j) t x =
      realTrig R.X N (Def46.FtOm_quad R N Z j) t x +
      realTrig R.X N (Def46.FtOm_taylor R N Z j) t x +
        realTrig R.X N (Def46.FtOm_transport R N Z j) t x +
      realTrig R.X N (Def46.FtOm_torqueCurv R N Z j) t x +
        realTrig R.X N (Def46.FtOm_torqueEnv R N Z j) t x := by
    unfold Def46.FtOmTrig
    rw [Ladd, Ladd, Ladd, Ladd]
  rw [hLHS, hFg, hFt]
  linarith [hPMU, hgoodTr, hFtTr, hQuad, hLeakS, hLeakO, hBrace, hTay, hTorque, hRX]

/-- The Biot–Savart velocity of the zero vorticity is zero. -/
theorem biotSavart_zero : biotSavart (fun _ : R2 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  have hN : newtonPotential (fun _ : R2 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    funext x; simp [newtonPotential]
  funext x
  simp [biotSavart, hN, perpGrad, pd]

/-- The zero presentation has zero realised temperature, vorticity and exact velocity. -/
private theorem thetaUpTo_one_solves_auxZero {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (N : ℝ) (t : ℝ) :
    Pres2.realTh R.X N Pres2.zero t = (fun _ ↦ 0) ∧ Pres2.realOm R.X N Pres2.zero t = (fun _ ↦ 0) ∧
    Def46.uEx R N Pres2.zero t = fun _ ↦ 0 := by
  have h1 : Pres2.realTh R.X N Pres2.zero t = fun _ ↦ 0 := by
    funext x; simp [Pres2.realTh, Pres2.zero, Analysis.Pres.zero]
  have h2 : Pres2.realOm R.X N Pres2.zero t = fun _ ↦ 0 := by
    funext x; simp [Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
  refine ⟨h1, h2, ?_⟩
  unfold Def46.uEx
  rw [h2, biotSavart_zero]

/-- Advection by the zero field vanishes. -/
private theorem thetaUpTo_one_solves_auxAdv0 (f : R2 → ℝ) (x : R2) :
    advect (fun _ ↦ (0 : R2)) f x = 0 := by
  simp [advect]

/-- Differentiability passes from `g` to the truncated coefficients `coef`. -/
theorem differentiable_coef (P : Analysis.Pres) (l : ℕ) (q : Fin 2) (t : ℝ)
    (h : Differentiable ℝ (P.g l q t)) :
    Differentiable ℝ (P.coef l q t) := by
  rcases Analysis.coef_eq_g_or_eq_zero P l q t with hc | hc <;> rw [hc]
  · exact h
  · exact differentiable_const _

/-- The coefficients of a finite sum of presentations with differentiable coefficients are
differentiable. -/
private theorem thetaUpTo_one_solves_auxSumD (F : ℕ → Pres2) (t : ℝ)
    (h : ∀ i l (q : Fin 2), Differentiable ℝ ((F i).th.g l q t) ∧
      Differentiable ℝ ((F i).om.g l q t)) :
    ∀ n l (q : Fin 2), Differentiable ℝ ((Pres2.sum F n).th.g l q t) ∧
      Differentiable ℝ ((Pres2.sum F n).om.g l q t)
  | 0, l, q => ⟨differentiable_const _, differentiable_const _⟩
  | n + 1, l, q => by
      obtain ⟨h1, h2⟩ := thetaUpTo_one_solves_auxSumD F t h n l q
      refine ⟨?_, ?_⟩
      · change Differentiable ℝ (fun x ↦ (Pres2.sum F n).th.coef l q t x + (F n).th.coef l q t x)
        exact (differentiable_coef _ l q t h1).add (differentiable_coef _ l q t (h n l q).1)
      · change Differentiable ℝ (fun x ↦ (Pres2.sum F n).om.coef l q t x + (F n).om.coef l q t x)
        exact (differentiable_coef _ l q t h2).add (differentiable_coef _ l q t (h n l q).2)

/-- `parAK` is differentiable when every `parA k` is. -/
theorem differentiable_parAK (N : ℝ) (φ g : R2 → ℝ) (K : ℕ)
    (h : ∀ k, Differentiable ℝ (parA N φ g k)) : Differentiable ℝ (parAK N φ g K) := by
  have : parAK N φ g K = fun x ↦ ∑ k ∈ Finset.range (K + 1), parA N φ g k x := rfl
  rw [this]
  exact Differentiable.fun_sum fun k _ ↦ h k

/-- On harmonic 0 the phase `0 · X` is constant and `parAK` is differentiable. -/
theorem differentiable_parAK_harmonic_zero (N : ℝ) (X : R2 → ℝ) (g : R2 → ℝ) (K : ℕ) :
    Differentiable ℝ (parAK N (fun y ↦ ((0 : ℕ) : ℝ) * X y) g K) := by
  have hφ : (fun y : R2 ↦ ((0 : ℕ) : ℝ) * X y) = fun _ ↦ (0 : ℝ) := by funext y; simp
  rw [hφ]
  have hgs : ∀ y : R2, gradSq (fun _ : R2 ↦ (0 : ℝ)) y = 0 := fun y ↦ by simp [gradSq, pd]
  have hA : ∀ k, parA N (fun _ : R2 ↦ (0 : ℝ)) g k = fun _ ↦ 0 := by
    intro k
    induction k with
    | zero => funext y; simp [parA, hgs y]
    | succ k ih => funext y; simp [parA, ih, hgs y]
  exact differentiable_parAK N _ g K fun k ↦ by rw [hA k]; exact differentiable_const _

/-- The gauge and stage hypotheses with `M ≥ 1` give the hypotheses `FirstOrderHyp` of Lemma 4.3'.
-/
theorem firstOrderHyp_of_gaugeHyp {κ : ℝ} {B : Background} (p : LayerParams)
    (R : RecipeKin κ p.M B) (K : S4Const)
    {Nprev Cg : ℝ} (hG : GaugeHyp κ p B K Nprev Cg) (hS : S4Hyp R p K) (hM1 : 1 ≤ p.M) :
      FirstOrderHyp R p.N := by
  have hwf := hS.wf
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge
  have hξ : ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ :=
    fun t ht ↦ (hS.stretch t ht).1
  obtain ⟨-, -, -, -, -, -, hGc⟩ := piece_smooth_auxBg hwf
  have hXt := piece_smooth_auxXt R
  have hc : ∀ i j : ℕ, ContinuousOn (fun t ↦ (R.Xt t).coeff i j) (Icc B.tIn B.τ) := by
    intro i j
    by_cases h : i + j ≤ p.M
    · simp only [Analysis.Poly.coeff, dite_eq_left h];
          exact (continuous_apply _).comp_continuousOn hXt
    · simp only [Analysis.Poly.coeff, dite_eq_right h]; exact continuousOn_const
  have hb : ContinuousOn R.b (Icc B.tIn B.τ) :=
    (hc 1 0).congr fun t _ ↦ by simp [RecipeKin.b, bCoef, Layer.xiN, Analysis.Poly.linVec]
  have hGv : ContinuousOn (fun t ↦ B.G t) (Icc B.tIn B.τ) := by
    have he : ∀ t, B.G t = (B.G t 0) • e 0 + (B.G t 1) • e 1 := by
      intro t; ext i; fin_cases i <;> simp [e]
    have h : ContinuousOn (fun t ↦ (B.G t 0) • e 0 + (B.G t 1) • e 1) (Icc B.tIn B.τ) :=
      ((hGc 0).smul (continuousOn_const (c := e 0))).add
        ((hGc 1).smul (continuousOn_const (c := e 1)))
    exact h.congr fun t _ ↦ he t
  have hxi : ContinuousOn (fun t ↦ Layer.xiN R.Xt t) (Icc B.tIn B.τ) := piece_smooth_auxxiN R
  have hperp : ContinuousOn (fun t ↦ perp (Layer.xiN R.Xt t)) (Icc B.tIn B.τ) := by
    have h : ContinuousOn (fun t ↦ (-((R.Xt t).coeff 0 1)) • e 0 + ((R.Xt t).coeff 1 0) • e 1)
        (Icc B.tIn B.τ) :=
      ((hc 0 1).neg.smul (continuousOn_const (c := e 0))).add
        ((hc 1 0).smul (continuousOn_const (c := e 1)))
    exact h.congr fun t _ ↦ by simp [perp, Layer.xiN, Analysis.Poly.linVec]
  have hA1 := hG.Aflat.1
  have ha : ContinuousOn R.a (Icc B.tIn B.τ) := by
    have h := ((hperp.inner hGv).neg).div ((hxi.norm.pow 2).mul (continuousOn_const (c := B.Aflat)))
      (fun t ht ↦ by
        have h1 : 0 < ‖Layer.xiN R.Xt t‖ := lt_of_lt_of_le (by positivity) (hξ t ht)
        exact mul_ne_zero (pow_ne_zero _ h1.ne') (ne_of_gt (by linarith)))
    exact h.congr fun t _ ↦ rfl
  exact ⟨hwf, hG.kappa.1, by linarith, hNpos, hM1, ha, hb⟩

/-- Lemma 4.7(i) for the main piece. Above a threshold, the temperature and vorticity of piece 1
solve the exact perturbation equations on the background with the force of piece 1
(`forceThUpTo 1`), at every time of the stage and every point. -/
private theorem thetaUpTo_one_solves (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
        HasDerivWithinAt (fun s ↦ thetaUpTo Pr p R Nprev 1 s x)
          (forceThUpTo Pr p R Nprev 1 t x
            - advect (fun y ↦ B.U t y + velUpTo Pr p R Nprev 1 t y) (thetaUpTo Pr p R Nprev 1 t) x
            - advect (velUpTo Pr p R Nprev 1 t) (B.Th t) x) (Icc B.tIn B.τ) t ∧
        HasDerivWithinAt (fun s ↦ omegaUpTo Pr p R Nprev 1 s x)
          (forceOmUpTo Pr p R Nprev 1 t x + κ * pd 0 (thetaUpTo Pr p R Nprev 1 t) x
            - advect (fun y ↦ B.U t y + velUpTo Pr p R Nprev 1 t y) (omegaUpTo Pr p R Nprev 1 t) x
            - advect (velUpTo Pr p R Nprev 1 t) (B.Om t) x) (Icc B.tIn B.τ) t := by
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun p hβ _ ↦ absurd (hβ ▸ p.β_pos) hβ0⟩
  obtain ⟨N0, hMain⟩ := piece_smooth_auxMain Pr β Cg
  refine ⟨N0, fun p hβ hN κ B R K Nprev hG hS t ht x ↦ ?_⟩
  obtain ⟨hr, hpos, _, hFs, hFam⟩ := hMain p hβ hN R K Nprev hG hS
  have hwf := hS.wf
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge
  have hN0 : p.N ≠ 0 := hNpos.ne'
  have hM1 : 1 ≤ p.M := by
    unfold LayerParams.M
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by have := p.β_pos; positivity)).ne'
  have hL43 := firstOrderHyp_of_gaugeHyp p R K hG hS hM1
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hX : Differentiable ℝ (R.X t) := Analysis.R10_propagator_aux1 (R.Xt t)
  set Z : ℕ → Pres2 := pieceFam Pr p R Nprev 1 with hZdef
  set Q₀ : Pres2 := solOp R p.N B.tIn (seedMode Pr p)
  set w : ℝ → ℝ := ramp Pr B Nprev
  have hpiece1 : piece Pr p R Nprev 1 = Pres2.smulTime w Q₀ := (piece_succ Pr p R Nprev).2.1
  have hZ1 : Z 1 = piece Pr p R Nprev 1 := rfl
  have hsum0 : Def46.sumTo Z 0 = Pres2.zero := rfl
  have hsum1th : Pres2.realTh R.X p.N (Def46.sumTo Z 1) t = Pres2.realTh R.X p.N (Z 1) t := by
    funext y
    have := (realPres2_linear R.X p.N Pres2.zero Pres2.zero (fun i ↦ Z (i + 1)) 1 w t y).2.2.2.2.1
    simpa [Def46.sumTo] using this
  have hsum1om : Pres2.realOm R.X p.N (Def46.sumTo Z 1) t = Pres2.realOm R.X p.N (Z 1) t := by
    funext y
    have := (realPres2_linear R.X p.N Pres2.zero Pres2.zero (fun i ↦ Z (i + 1)) 1 w t y).2.2.2.2.2.1
    simpa [Def46.sumTo] using this
  obtain ⟨_, _, hz3⟩ := thetaUpTo_one_solves_auxZero R p.N t
  have hθ1 : thetaUpTo Pr p R Nprev 1 t = Pres2.realTh R.X p.N (Z 1) t := by
    funext y; simp [thetaUpTo, hZ1]
  have hω1 : omegaUpTo Pr p R Nprev 1 t = Pres2.realOm R.X p.N (Z 1) t := by
    funext y; simp [omegaUpTo, hZ1]
  have hu1 : velUpTo Pr p R Nprev 1 t = Def46.uEx R p.N (Z 1) t := by
    funext y; simp [velUpTo, Def46.uEx, hZ1]
  have hZpkg := hFam 1 1
  have hDth : ∀ l (q : Fin 2), Differentiable ℝ ((Z 1).th.g l q t) :=
    fun l q ↦ ((hZpkg l q).1.1 t ht).differentiable (by simp)
  have hDom : ∀ l (q : Fin 2), Differentiable ℝ ((Z 1).om.g l q t) :=
    fun l q ↦ ((hZpkg l q).2.1 t ht).differentiable (by simp)
  have hDall : ∀ i l (q : Fin 2), Differentiable ℝ ((Z (i + 1)).th.g l q t) ∧
      Differentiable ℝ ((Z (i + 1)).om.g l q t) := fun i l q ↦
    ⟨((hFam 1 (i + 1) l q).1.1 t ht).differentiable (by simp),
      ((hFam 1 (i + 1) l q).2.1 t ht).differentiable (by simp)⟩
  have hDS : ∀ l (q : Fin 2), Differentiable ℝ ((Def46.sumTo Z 1).th.g l q t) ∧
      Differentiable ℝ ((Def46.sumTo Z 1).om.g l q t) :=
    fun l q ↦ thetaUpTo_one_solves_auxSumD (fun i ↦ Z (i + 1)) t hDall 1 l q
  have hAj : ∀ (l : ℕ) (q : Fin 2),
      Differentiable ℝ (parAK p.N (fun y ↦ (l : ℝ) * R.X t y) ((Z 1).om.g l q t) p.M) := by
    intro l q
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact differentiable_parAK_harmonic_zero p.N (R.X t) _ p.M
    · have hP := (piece_smooth_auxPar R p.N hN0 hr hpos (g := (Z 1).om.g l q) (hZpkg l q).2
        (fun s hs y hy ↦ (hFs 1 1).2 s hs l q y hy) l hl p.M).1
      exact differentiable_parAK p.N _ _ p.M fun k ↦ ((hP k).2.2 t ht).differentiable (by simp)
  have hAs : ∀ (l : ℕ) (q : Fin 2),
      Differentiable ℝ (parAK p.N (fun y ↦ (l : ℝ) * R.X t y)
        ((Def46.sumTo Z (1 - 1)).om.g l q t) p.M) := by
    intro l q
    have : (Def46.sumTo Z (1 - 1)).om.g l q t = fun _ ↦ 0 := rfl
    rw [this]
    exact differentiable_parAK p.N _ _ p.M fun k ↦ by
      rw [thetaUpTo_one_solves_auxParA0]; exact differentiable_const _
  have hTh : Differentiable ℝ (B.Th t) := by
    obtain ⟨hThp, -, -, -, -, -, -⟩ := piece_smooth_auxBg hwf
    exact (hThp.1 t ht).differentiable (by simp)
  have hLeq : (Z 1).om.L = (Z 1).th.L := by rw [hZ1, hpiece1]; rfl
  have idTh := thetaUpTo_one_solves_auxIdTh R p.N Z 1 t x hX hDth (fun l q ↦ (hDS l q).1) hAj hAs
      hLeq
  have idOm := thetaUpTo_one_solves_auxIdOm R p.N Z 1 t x hX hDth hDom
      (fun l q ↦ (hDS l q).2) hAj hAs hLeq
  rw [hsum1th, show (1 - 1 : ℕ) = 0 from rfl, hsum0, hz3] at idTh
  rw [hsum1om, show (1 - 1 : ℕ) = 0 from rfl, hsum0, hz3] at idOm
  rw [thetaUpTo_one_solves_auxAdv0] at idTh idOm
  have hsm : ∀ l q, ContDiff ℝ ∞ ((seedMode Pr p).th.coef l q B.tIn) ∧
      ContDiff ℝ ∞ ((seedMode Pr p).om.coef l q B.tIn) := by
    intro l q
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • x))) :=
      (contDiff_const.mul (Pr.hf.smooth.smooth.comp (contDiff_const_smul _))).neg
    constructor
    · rcases Analysis.coef_eq_g_or_eq_zero (seedMode Pr p).th l q
          B.tIn with hc | hc <;> rw [hc]
      · by_cases h : l = 1 ∧ q = 0
        · have : (seedMode Pr p).th.g l q B.tIn = fun x ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • x)) := by
            funext y; simp [seedMode, h]
          rw [this]; exact hf
        · have : (seedMode Pr p).th.g l q B.tIn = fun _ ↦ 0 := by funext y; simp [seedMode, h]
          rw [this]; exact contDiff_const
      · exact contDiff_const
    · rcases Analysis.coef_eq_g_or_eq_zero (seedMode Pr p).om l q
          B.tIn with hc | hc <;> rw [hc]
      · exact contDiff_const
      · exact contDiff_const
  have h0 : ∀ q, (seedMode Pr p).th.coef 0 q B.tIn = 0 ∧ (seedMode Pr p).om.coef 0 q B.tIn = 0 := by
    intro q
    constructor
    · funext y; simp [Analysis.Pres.coef, seedMode]
    · funext y; simp [Analysis.Pres.coef, seedMode, Analysis.Pres.zero]
  obtain ⟨hDθ, hDω⟩ := solOp_hasDerivWithinAt R p.N hL43 (seedMode Pr p) B.tIn htIn hsm h0 t ht x
  have hLseed : max (seedMode Pr p).th.L (seedMode Pr p).om.L + 1 = (Z 1).th.L + 1 := by rfl
  rw [hLseed] at hDθ hDω
  have hramp := (ramp_hasDerivAt Pr B Nprev t).2.hasDerivWithinAt (s := Icc B.tIn B.τ)
  have hgθ : ∀ l q, (Z 1).th.g l q t = fun y ↦ w t * (Q₀).th.g l q t y := by
    intro l q; rw [hZ1, hpiece1]; rfl
  have hgω : ∀ l q, (Z 1).om.g l q t = fun y ↦ w t * (Q₀).om.g l q t y := by
    intro l q; rw [hZ1, hpiece1]; rfl
  have hscaleTh : ∑ l ∈ Finset.range ((Z 1).th.L + 1), ∑ q : Fin 2,
      LmodeTh R p.N l q ((Z 1).th.g l q t) ((Z 1).om.g l q t) t x =
      w t * ∑ l ∈ Finset.range ((Z 1).th.L + 1), ∑ q : Fin 2,
        LmodeTh R p.N l q (Q₀.th.g l q t) (Q₀.om.g l q t) t x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hgθ, hgω, (lmode_const_mul R p.N l q _ _ (w t) t x).1]
  have hscaleOm : ∑ l ∈ Finset.range ((Z 1).th.L + 1), ∑ q : Fin 2,
      LmodeOm R p.N l q ((Z 1).th.g l q t) ((Z 1).om.g l q t) t x =
      w t * ∑ l ∈ Finset.range ((Z 1).th.L + 1), ∑ q : Fin 2,
        LmodeOm R p.N l q (Q₀.th.g l q t) (Q₀.om.g l q t) t x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hgθ, hgω, (lmode_const_mul R p.N l q _ _ (w t) t x).2]
  have hF0th : FgoodTh Pr p R Nprev 0 t x =
      rampDeriv Pr B Nprev t * Pres2.realTh R.X p.N Q₀ t x := by
    simp only [FgoodTh, ite_true, insertionForce]
    exact (realPres2_linear R.X p.N Q₀ Q₀ (fun i ↦ Z (i + 1)) 1
        (rampDeriv Pr B Nprev) t x).2.2.2.2.2.2.1
  have hF0om : FgoodOm Pr p R Nprev 0 t x =
      rampDeriv Pr B Nprev t * Pres2.realOm R.X p.N Q₀ t x := by
    simp only [FgoodOm, ite_true, insertionForce]
    exact (realPres2_linear R.X p.N Q₀ Q₀ (fun i ↦ Z (i + 1)) 1
        (rampDeriv Pr B Nprev) t x).2.2.2.2.2.2.2
  have hF1th : FgoodTh Pr p R Nprev 1 t x = Def46.FgTh R p.N Z 1 t x := by rfl
  have hF1om : FgoodOm Pr p R Nprev 1 t x = Def46.FgOm R p.N Z 1 t x := by rfl
  have hFtth : Pres2.realTh R.X p.N (Ftilde Pr p R Nprev 1) t x =
      realTrig R.X p.N (Def46.FtTh R p.N Z 1) t x := rfl
  have hFtom : Pres2.realOm R.X p.N (Ftilde Pr p R Nprev 1) t x =
      realTrig R.X p.N (Def46.FtOmTrig R p.N Z 1) t x :=
    (realTrig_omToTrig R.X p.N (Ftilde Pr p R Nprev 1) (Def46.FtOmTrig R p.N Z 1) t x).2
  have hforceTh : forceThUpTo Pr p R Nprev 1 t x =
      FgoodTh Pr p R Nprev 0 t x + FgoodTh Pr p R Nprev 1 t x +
        realTrig R.X p.N (Def46.FtTh R p.N Z 1) t x := by
    simp [forceThUpTo, Finset.sum_range_succ, hFtth]
  have hforceOm : forceOmUpTo Pr p R Nprev 1 t x =
      FgoodOm Pr p R Nprev 0 t x + FgoodOm Pr p R Nprev 1 t x +
        realTrig R.X p.N (Def46.FtOmTrig R p.N Z 1) t x := by
    simp [forceOmUpTo, Finset.sum_range_succ, hFtom]
  have hθfun : (fun s ↦ thetaUpTo Pr p R Nprev 1 s x) = fun s ↦
      w s * Pres2.realTh R.X p.N Q₀ s x := by
    funext s
    simp only [thetaUpTo, Finset.sum_range_one, zero_add, hpiece1]
    exact (realPres2_linear R.X p.N Q₀ Q₀ (fun i ↦ Z (i + 1)) 1 w s x).2.2.2.2.2.2.1
  have hωfun : (fun s ↦ omegaUpTo Pr p R Nprev 1 s x) = fun s ↦
      w s * Pres2.realOm R.X p.N Q₀ s x := by
    funext s
    simp only [omegaUpTo, Finset.sum_range_one, zero_add, hpiece1]
    exact (realPres2_linear R.X p.N Q₀ Q₀ (fun i ↦ Z (i + 1)) 1 w s x).2.2.2.2.2.2.2
  constructor
  · rw [hθfun]
    have hd := hramp.mul hDθ
    refine hd.congr_deriv ?_
    rw [hforceTh, hF0th, hF1th, hθ1, hu1, (advect_add_sub_vel _ _ _ x).1, ← hscaleTh, idTh]
    ring
  · rw [hωfun]
    have hd := hramp.mul hDω
    refine hd.congr_deriv ?_
    rw [hforceOm, hF0om, hF1om, hθ1, hω1, hu1,
        (advect_add_sub_vel _ _ _ x).1, ← hscaleOm, idOm]
    ring

/-- The Newton potential is additive on continuous compactly supported functions. -/
private theorem thetaUpTo_solves_step_auxNP (f g : R2 → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) :
    newtonPotential (fun y ↦ f y + g y) = fun x ↦ newtonPotential f x + newtonPotential g x := by
  funext x
  have hi : ∀ {h : R2 → ℝ}, Continuous h → HasCompactSupport h →
      Integrable (fun y ↦ Gfun (x - y) * h y) volume := by
    intro h hh hhc
    have hex : ConvolutionExistsAt Gfun h x (ContinuousLinearMap.mul ℝ ℝ) volume :=
      hhc.convolutionExists_right _ Gfun_locallyIntegrable hh x
    have := hex.integrable_swap
    simpa using this
  simp only [newtonPotential, mul_add]
  exact integral_add (hi hf hfc) (hi hg hgc)

/-- The Biot–Savart law is additive on smooth compactly supported functions. -/
theorem biotSavart_add (f g : R2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    biotSavart (fun y ↦ f y + g y) = fun x ↦ biotSavart f x + biotSavart g x := by
  have hP := Lit.potential_theory_R2
  have hN := thetaUpTo_solves_step_auxNP f g hf.continuous hfc hg.continuous hgc
  have hdf : Differentiable ℝ (newtonPotential f) :=
    (hP.newtonian f hf hfc).1.differentiable (by simp)
  have hdg : Differentiable ℝ (newtonPotential g) :=
    (hP.newtonian g hg hgc).1.differentiable (by simp)
  funext x
  simp only [biotSavart, hN, perpGrad, pd]
  rw [fderiv_fun_add (hdf x) (hdg x)]
  simp only [add_apply]
  ext i
  fin_cases i <;> simp <;> ring

/-- A finite sum of compactly supported functions is compactly supported. -/
private theorem thetaUpTo_solves_step_auxCS (f : ℕ → R2 → ℝ) (hfc : ∀ i, HasCompactSupport (f i)) :
    ∀ n, HasCompactSupport (fun y ↦ ∑ i ∈ Finset.range n, f i y)
  | 0 => by simp only [Finset.range_zero, Finset.sum_empty]; exact HasCompactSupport.zero
  | k + 1 => by
      have e : (fun y ↦ ∑ i ∈ Finset.range (k + 1), f i y) =
          (fun y ↦ ∑ i ∈ Finset.range k, f i y) + f k := by
        funext y; simp [Finset.sum_range_succ]
      rw [e]; exact (thetaUpTo_solves_step_auxCS f hfc k).add (hfc k)

/-- The Biot–Savart law commutes with finite sums of smooth compactly supported functions. -/
private theorem thetaUpTo_solves_step_auxBSsum (f : ℕ → R2 → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hfc : ∀ i, HasCompactSupport (f i)) :
    ∀ n, biotSavart (fun y ↦ ∑ i ∈ Finset.range n, f i y) = fun x ↦ ∑ i ∈ Finset.range n,
      biotSavart (f i) x
  | 0 => by
      have : (fun y : R2 ↦ ∑ i ∈ Finset.range 0, f i y) = fun _ ↦ 0 := by funext _; simp
      rw [this, biotSavart_zero]; funext _; simp
  | n + 1 => by
      have hs : ContDiff ℝ ∞ (fun y ↦ ∑ i ∈ Finset.range n, f i y) := ContDiff.sum fun i _ ↦ hf i
      have hsc : HasCompactSupport (fun y ↦ ∑ i ∈ Finset.range n, f i y) :=
        thetaUpTo_solves_step_auxCS f hfc n
      have e1 : (fun y ↦ ∑ i ∈ Finset.range (n + 1), f i y) =
          fun y ↦ (∑ i ∈ Finset.range n, f i y) + f n y := by funext y; simp [Finset.sum_range_succ]
      rw [e1, biotSavart_add _ _ hs hsc (hf n) (hfc n),
          thetaUpTo_solves_step_auxBSsum f hf hfc n]
      funext x; simp [Finset.sum_range_succ]

/-- A presentation with smooth compactly supported vorticity coefficients has smooth compactly
supported realised vorticity, for a smooth phase. -/
theorem contDiff_realOm (X : ℝ → R2 → ℝ) (N : ℝ) (P : Pres2) (t : ℝ)
    (hX : ContDiff ℝ ∞ (X t))
    (hg : ∀ l (q : Fin 2), ContDiff ℝ ∞ (P.om.g l q t) ∧ HasCompactSupport (P.om.g l q t)) :
    ContDiff ℝ ∞ (Pres2.realOm X N P t) ∧ HasCompactSupport (Pres2.realOm X N P t) := by
  have hterm : ∀ l (q : Fin 2),
      ContDiff ℝ ∞ (fun y ↦ P.om.g l q t y * Real.cos (Pres2.phase X N l q t y)) ∧
      HasCompactSupport (fun y ↦ P.om.g l q t y * Real.cos (Pres2.phase X N l q t y)) := by
    intro l q
    have hφ : ContDiff ℝ ∞ (fun y ↦ Pres2.phase X N l q t y) := by unfold Pres2.phase; fun_prop
    exact ⟨(hg l q).1.mul (Real.contDiff_cos.comp hφ), (hg l q).2.mul_right⟩
  have hrt : Pres2.realOm X N P t = fun y ↦ ∑ l ∈ Finset.range (P.om.L + 1), ∑ q : Fin 2,
      P.om.g l q t y * Real.cos (Pres2.phase X N l q t y) := rfl
  rw [hrt]
  constructor
  · exact ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦ (hterm l q).1
  · have : (fun y ↦ ∑ l ∈ Finset.range (P.om.L + 1), ∑ q : Fin 2,
        P.om.g l q t y * Real.cos (Pres2.phase X N l q t y)) =
        fun y ↦ ∑ l ∈ Finset.range (P.om.L + 1),
          (fun l y ↦ P.om.g l 0 t y * Real.cos (Pres2.phase X N l 0 t y) +
            P.om.g l 1 t y * Real.cos (Pres2.phase X N l 1 t y)) l y := by norm_num
    rw [this]
    refine thetaUpTo_solves_step_auxCS _ (fun l ↦ ?_) _
    exact (hterm l 0).2.add (hterm l 1).2

/-- Differentiable coefficients and phase give a differentiable realised temperature. -/
theorem differentiable_realTh (X : ℝ → R2 → ℝ) (N : ℝ) (P : Pres2) (t : ℝ)
    (hX : Differentiable ℝ (X t))
    (hg : ∀ l (q : Fin 2), Differentiable ℝ (P.th.g l q t)) :
      Differentiable ℝ (Pres2.realTh X N P t) := by
  have hrt : Pres2.realTh X N P t = fun y ↦ ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
      P.th.g l q t y * Real.sin (Pres2.phase X N l q t y) := rfl
  rw [hrt]
  exact Differentiable.fun_sum fun l _ ↦ Differentiable.fun_sum fun q _ ↦
    (hg l q).mul (thetaUpTo_one_solves_auxSin X N l q t hX)

/-- Differentiable coefficients and phase give a differentiable realised vorticity. -/
theorem differentiable_realOm (X : ℝ → R2 → ℝ) (N : ℝ) (P : Pres2) (t : ℝ)
    (hX : Differentiable ℝ (X t))
    (hg : ∀ l (q : Fin 2), Differentiable ℝ (P.om.g l q t)) :
      Differentiable ℝ (Pres2.realOm X N P t) := by
  have hrt : Pres2.realOm X N P t = fun y ↦ ∑ l ∈ Finset.range (P.om.L + 1), ∑ q : Fin 2,
      P.om.g l q t y * Real.cos (Pres2.phase X N l q t y) := rfl
  rw [hrt]
  exact Differentiable.fun_sum fun l _ ↦ Differentiable.fun_sum fun q _ ↦
    (hg l q).mul (thetaUpTo_one_solves_auxCos X N l q t hX)

/-- Induction step of Lemma 4.7(i). Above a threshold, the time derivative of piece `J₀ + 1` is its
good force plus the error it passes on, minus the error passed on by the pieces before it, minus the
advection terms that couple it to the background and to the earlier pieces. Summed over the pieces
this telescopes. -/
private theorem thetaUpTo_solves_step (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → PotentialTheoryR2 →
      ∀ J₀, 1 ≤ J₀ → ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
        HasDerivWithinAt (fun s ↦ Pres2.realTh R.X p.N (piece Pr p R Nprev (J₀ + 1)) s x)
          (FgoodTh Pr p R Nprev (J₀ + 1) t x +
            Pres2.realTh R.X p.N (Ftilde Pr p R Nprev (J₀ + 1)) t x
            - Pres2.realTh R.X p.N (Ftilde Pr p R Nprev J₀) t x
            - advect (biotSavart (Pres2.realOm R.X p.N (piece Pr p R Nprev (J₀ + 1)) t))
                (fun y ↦ B.Th t y + thetaUpTo Pr p R Nprev (J₀ + 1) t y) x
            - advect (fun y ↦ B.U t y + velUpTo Pr p R Nprev J₀ t y)
                (Pres2.realTh R.X p.N (piece Pr p R Nprev (J₀ + 1)) t) x) (Icc B.tIn B.τ) t ∧
        HasDerivWithinAt (fun s ↦ Pres2.realOm R.X p.N (piece Pr p R Nprev (J₀ + 1)) s x)
          (FgoodOm Pr p R Nprev (J₀ + 1) t x +
            Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (J₀ + 1)) t x
            - Pres2.realOm R.X p.N (Ftilde Pr p R Nprev J₀) t x
            + κ * pd 0 (Pres2.realTh R.X p.N (piece Pr p R Nprev (J₀ + 1)) t) x
            - advect (biotSavart (Pres2.realOm R.X p.N (piece Pr p R Nprev (J₀ + 1)) t))
                (fun y ↦ B.Om t y + omegaUpTo Pr p R Nprev (J₀ + 1) t y) x
            - advect (fun y ↦ B.U t y + velUpTo Pr p R Nprev J₀ t y)
                (Pres2.realOm R.X p.N (piece Pr p R Nprev (J₀ + 1)) t) x) (Icc B.tIn B.τ) t := by
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun p hβ _ ↦ absurd (hβ ▸ p.β_pos) hβ0⟩
  obtain ⟨N0, hMain⟩ := piece_smooth_auxMain Pr β Cg
  obtain ⟨N1, hSm⟩ := piece_smooth Pr β Cg
  obtain ⟨N2, hJs⟩ := piece_jointSmooth Pr β Cg
  refine ⟨max N0 (max N1 N2), fun p hβ hN κ B R K Nprev hG hS hP J₀ hJ₀ t ht x ↦ ?_⟩
  have hN0' : N0 ≤ p.N := (le_max_left _ _).trans hN
  have hN1' : N1 ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2' : N2 ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨hr, hpos, _, hFs, hFam⟩ := hMain p hβ hN0' R K Nprev hG hS
  have hwf := hS.wf
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge
  have hNz : p.N ≠ 0 := hNpos.ne'
  have hM1 : 1 ≤ p.M := by
    unfold LayerParams.M
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by have := p.β_pos; positivity)).ne'
  have hL43 := firstOrderHyp_of_gaugeHyp p R K hG hS hM1
  have hX : Differentiable ℝ (R.X t) := Analysis.R10_propagator_aux1 (R.Xt t)
  have hXs : ContDiff ℝ ∞ (R.X t) := (piece_smooth_auxX R).1 t ht
  set j := J₀ + 1 with hjdef
  set Z : ℕ → Pres2 := pieceFam Pr p R Nprev j with hZdef
  obtain ⟨H, hHdef⟩ : ∃ H : Pres2, H = Pres2.neg (Ftilde Pr p R Nprev J₀) := ⟨_, rfl⟩
  have hZj : Z j = piece Pr p R Nprev j := rfl
  have hpiece : piece Pr p R Nprev j = duhamel R p.N H := by
    rw [hHdef]; exact (piece_succ Pr p R Nprev).2.2 J₀ hJ₀
  have hZi : ∀ i, i ≤ j → Z i = piece Pr p R Nprev i :=
    fun i hi ↦ (pieceFam_stable Pr p R Nprev j i).1 hi
  have hDall : ∀ i l (q : Fin 2), Differentiable ℝ ((Z (i + 1)).th.g l q t) ∧
      Differentiable ℝ ((Z (i + 1)).om.g l q t) := fun i l q ↦
    ⟨((hFam j (i + 1) l q).1.1 t ht).differentiable (by simp),
      ((hFam j (i + 1) l q).2.1 t ht).differentiable (by simp)⟩
  have hDth : ∀ l (q : Fin 2), Differentiable ℝ ((Z j).th.g l q t) := fun l q ↦ (hDall J₀ l q).1
  have hDom : ∀ l (q : Fin 2), Differentiable ℝ ((Z j).om.g l q t) := fun l q ↦ (hDall J₀ l q).2
  have hDS : ∀ n l (q : Fin 2), Differentiable ℝ ((Def46.sumTo Z n).th.g l q t) ∧
      Differentiable ℝ ((Def46.sumTo Z n).om.g l q t) :=
    fun n l q ↦ thetaUpTo_one_solves_auxSumD (fun i ↦ Z (i + 1)) t hDall n l q
  have hSpkg : ∀ n, (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((Def46.sumTo Z n).om).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((((Def46.sumTo Z n).om).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
        ∀ y ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
        ((Def46.sumTo Z n).om).g l sl s y = 0) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ _ ↦ Analysis.Reg_auxD_zero2 _, fun s _ l sl y _ ↦ rfl⟩
    | succ n ih =>
        refine ⟨Analysis.Reg_auxD_P_add ih.1 (fun l sl ↦ (hFam j (n + 1) l sl).2), fun s hs ↦ ?_⟩
        exact pres_add_eq_zero_off (fun l sl y hy ↦ ih.2 s hs l sl y hy)
          (fun l sl y hy ↦ (hFs j (n + 1)).2 s hs l sl y hy)
  have hAgen : ∀ (g : ℝ → R2 → ℝ),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (g tt)) ∧ ∀ w : List (Fin 2),
        ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w (g qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ)) →
      (∀ s ∈ Icc B.tIn B.τ, ∀ y ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell), g s y = 0) →
      ∀ l : ℕ, Differentiable ℝ (parAK p.N (fun y ↦ (l : ℝ) * R.X t y) (g t) p.M) := by
    intro g hg hgs l
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact differentiable_parAK_harmonic_zero p.N (R.X t) _ p.M
    · have hPa := (piece_smooth_auxPar R p.N hNz hr hpos hg hgs l hl p.M).1
      exact differentiable_parAK p.N _ _ p.M fun k ↦ ((hPa k).2.2 t ht).differentiable (by simp)
  have hAj : ∀ (l : ℕ) (q : Fin 2),
      Differentiable ℝ (parAK p.N (fun y ↦ (l : ℝ) * R.X t y) ((Z j).om.g l q t) p.M) :=
    fun l q ↦ hAgen _ (hFam j j l q).2 (fun s hs y hy ↦ (hFs j j).2 s hs l q y hy) l
  have hAs : ∀ (l : ℕ) (q : Fin 2),
      Differentiable ℝ (parAK p.N (fun y ↦ (l : ℝ) * R.X t y)
        ((Def46.sumTo Z (j - 1)).om.g l q t) p.M) :=
    fun l q ↦ hAgen _ ((hSpkg (j - 1)).1 l q) (fun s hs y hy ↦ (hSpkg (j - 1)).2 s hs l q y hy) l
  have hTh : Differentiable ℝ (B.Th t) := by
    obtain ⟨hThp, -, -, -, -, -, -⟩ := piece_smooth_auxBg hwf
    exact (hThp.1 t ht).differentiable (by simp)
  have hLeq : (Z j).om.L = (Z j).th.L := by rw [hZj, hpiece]; rfl
  have idTh := thetaUpTo_one_solves_auxIdTh R p.N Z j t x hX hDth (fun l q ↦ (hDS j l q).1) hAj hAs
      hLeq
  have idOm := thetaUpTo_one_solves_auxIdOm R p.N Z j t x hX hDth hDom
      (fun l q ↦ (hDS j l q).2) hAj hAs hLeq
  have hsumTh : Pres2.realTh R.X p.N (Def46.sumTo Z j) t = thetaUpTo Pr p R Nprev j t := by
    funext y
    rw [show Def46.sumTo Z j = Pres2.sum (fun i ↦ Z (i + 1)) j from rfl,
      (realPres2_linear R.X p.N Pres2.zero Pres2.zero
        (fun i ↦ Z (i + 1)) j (fun _ ↦ 0) t y).2.2.2.2.1]
    unfold thetaUpTo
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hZi (i + 1) (by have := Finset.mem_range.mp hi; omega)]
  have hsumOm : Pres2.realOm R.X p.N (Def46.sumTo Z j) t = omegaUpTo Pr p R Nprev j t := by
    funext y
    rw [show Def46.sumTo Z j = Pres2.sum (fun i ↦ Z (i + 1)) j from rfl,
      (realPres2_linear R.X p.N Pres2.zero Pres2.zero
        (fun i ↦ Z (i + 1)) j (fun _ ↦ 0) t y).2.2.2.2.2.1]
    unfold omegaUpTo
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hZi (i + 1) (by have := Finset.mem_range.mp hi; omega)]
  have hsumOm' : Pres2.realOm R.X p.N (Def46.sumTo Z (j - 1)) t =
      fun y ↦ ∑ i ∈ Finset.range J₀, Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) t y := by
    funext y
    rw [show Def46.sumTo Z (j - 1) = Pres2.sum (fun i ↦ Z (i + 1)) J₀ from rfl,
      (realPres2_linear R.X p.N Pres2.zero Pres2.zero
        (fun i ↦ Z (i + 1)) J₀ (fun _ ↦ 0) t y).2.2.2.2.2.1]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hZi (i + 1) (by have := Finset.mem_range.mp hi; omega)]
  have hro : ∀ i, 1 ≤ i → ContDiff ℝ ∞ (Pres2.realOm R.X p.N (piece Pr p R Nprev i) t) ∧
      HasCompactSupport (Pres2.realOm R.X p.N (piece Pr p R Nprev i) t) := fun i hi ↦
    contDiff_realOm R.X p.N _ t hXs fun l q ↦
      (hSm p hβ hN1' R K Nprev hG hS i hi t ht l q).2.1
  have hvel : Def46.uEx R p.N (Def46.sumTo Z (j - 1)) t = velUpTo Pr p R Nprev J₀ t := by
    unfold Def46.uEx
    rw [hsumOm']
    have := thetaUpTo_solves_step_auxBSsum
      (fun i ↦ Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) t)
      (fun i ↦ (hro (i + 1) (by omega)).1) (fun i ↦ (hro (i + 1) (by omega)).2) J₀
    rw [this]
    funext y; simp [velUpTo]
  have hsm : ∀ l q, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.coef l q z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.coef l q z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) := by
    intro l q
    obtain ⟨-, -, hjθ, hjω⟩ := hJs p hβ hN2' R K Nprev hG hS J₀ hJ₀ l q
    rw [hHdef]
    constructor
    · by_cases hl : l ≤ (Ftilde Pr p R Nprev J₀).th.L
      · have e : (fun z : ℝ × R2 ↦ (Pres2.neg (Ftilde Pr p R Nprev J₀)).th.coef l q z.1 z.2) =
            fun z ↦ -((Ftilde Pr p R Nprev J₀).th.g l q z.1 z.2) := by
          funext z; simp [Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
        rw [e]; exact hjθ.neg
      · have e : (fun z : ℝ × R2 ↦ (Pres2.neg (Ftilde Pr p R Nprev J₀)).th.coef l q z.1 z.2) =
            fun _ ↦ 0 := by
          funext z; simp [Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
        rw [e]; exact contDiffOn_const
    · by_cases hl : l ≤ (Ftilde Pr p R Nprev J₀).om.L
      · have e : (fun z : ℝ × R2 ↦ (Pres2.neg (Ftilde Pr p R Nprev J₀)).om.coef l q z.1 z.2) =
            fun z ↦ -((Ftilde Pr p R Nprev J₀).om.g l q z.1 z.2) := by
          funext z; simp [Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
        rw [e]; exact hjω.neg
      · have e : (fun z : ℝ × R2 ↦ (Pres2.neg (Ftilde Pr p R Nprev J₀)).om.coef l q z.1 z.2) =
            fun _ ↦ 0 := by
          funext z; simp [Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
        rw [e]; exact contDiffOn_const
  have h0 : ∀ q, ∀ s ∈ Icc B.tIn B.τ, H.th.coef 0 q s = 0 ∧ H.om.coef 0 q s = 0 := by
    intro q s _
    obtain ⟨-, -, -, -, -, -, hb1, hb2⟩ := piece_bands Pr p R Nprev J₀ hJ₀
    rw [hHdef]
    constructor
    · funext y
      rcases Analysis.coef_eq_g_or_eq_zero (Pres2.neg (Ftilde Pr p R Nprev J₀)).th 0
          q s with hc | hc
      · rw [hc]; simp [Pres2.neg, Analysis.Pres.neg, hb1 q s]
      · rw [hc]; rfl
    · funext y
      rcases Analysis.coef_eq_g_or_eq_zero (Pres2.neg (Ftilde Pr p R Nprev J₀)).om 0
          q s with hc | hc
      · rw [hc]; simp [Pres2.neg, Analysis.Pres.neg, hb2 q s]
      · rw [hc]; rfl
  obtain ⟨hDθ, hDω⟩ := duhamel_hasDerivWithinAt R p.N hL43 H hsm h0 t ht x
  have hLH : max H.th.L H.om.L + 1 = (Z j).th.L + 1 := by rw [hZj, hpiece]; rfl
  rw [hLH] at hDθ hDω
  have hHth : Pres2.realTh R.X p.N H t x = -Pres2.realTh R.X p.N (Ftilde Pr p R Nprev J₀) t x := by
    rw [hHdef]; exact (realPres2_linear R.X p.N (Ftilde Pr p R Nprev J₀) Pres2.zero (fun i ↦ Z i) 0
      (fun _ ↦ 0) t x).2.2.1
  have hHom : Pres2.realOm R.X p.N H t x = -Pres2.realOm R.X p.N (Ftilde Pr p R Nprev J₀) t x := by
    rw [hHdef]; exact (realPres2_linear R.X p.N (Ftilde Pr p R Nprev J₀) Pres2.zero (fun i ↦ Z i) 0
      (fun _ ↦ 0) t x).2.2.2.1
  have hFth : FgoodTh Pr p R Nprev j t x = Def46.FgTh R p.N Z j t x := by rfl
  have hFom : FgoodOm Pr p R Nprev j t x = Def46.FgOm R p.N Z j t x := by rfl
  have hFtth : Pres2.realTh R.X p.N (Ftilde Pr p R Nprev j) t x =
      realTrig R.X p.N (Def46.FtTh R p.N Z j) t x := rfl
  have hFtom : Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j) t x =
      realTrig R.X p.N (Def46.FtOmTrig R p.N Z j) t x :=
    (realTrig_omToTrig R.X p.N (Ftilde Pr p R Nprev j) (Def46.FtOmTrig R p.N Z j) t x).2
  have hθD : DifferentiableAt ℝ (thetaUpTo Pr p R Nprev j t) x := by
    rw [← hsumTh]; exact (differentiable_realTh R.X p.N _ t hX fun l q ↦ (hDS j l q).1) x
  have hωD : DifferentiableAt ℝ (omegaUpTo Pr p R Nprev j t) x := by
    rw [← hsumOm]; exact (differentiable_realOm R.X p.N _ t hX fun l q ↦ (hDS j l q).2) x
  have hOmD : DifferentiableAt ℝ (B.Om t) x := by
    obtain ⟨-, -, hOmp, -, -, -, -⟩ := piece_smooth_auxBg hwf
    exact ((hOmp.1 t ht).differentiable (by simp)) x
  constructor
  · rw [hpiece]
    refine hDθ.congr_deriv ?_
    rw [hHth, ← hpiece, ← hZj, idTh, hFth, hFtth, hsumTh, hvel,
      (advect_add_sub_mul (biotSavart (Pres2.realOm R.X p.N (Z j) t)) (hTh x) hθD).1,
      (advect_add_sub_vel (B.U t) (velUpTo Pr p R Nprev J₀ t) _ x).1]
    simp only [Def46.uEx]
    ring
  · rw [hpiece]
    refine hDω.congr_deriv ?_
    rw [hHom, ← hpiece, ← hZj, idOm, hFom, hFtom, hsumOm, hvel,
      (advect_add_sub_mul (biotSavart (Pres2.realOm R.X p.N (Z j) t)) hOmD hωD).1,
      (advect_add_sub_vel (B.U t) (velUpTo Pr p R Nprev J₀ t) _ x).1]
    simp only [Def46.uEx]
    ring

/-- Above a threshold, every piece, every partial sum and the background have differentiable
temperature and vorticity at each time of the stage. -/
private theorem thetaUpTo_solves_auxD (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ∀ t ∈ Icc B.tIn B.τ, (∀ i, Differentiable ℝ (Pres2.realTh R.X p.N (piece Pr p R Nprev i) t) ∧
          Differentiable ℝ (Pres2.realOm R.X p.N (piece Pr p R Nprev i) t)) ∧
        (∀ n, Differentiable ℝ (thetaUpTo Pr p R Nprev n t) ∧
          Differentiable ℝ (omegaUpTo Pr p R Nprev n t)) ∧
        Differentiable ℝ (B.Th t) ∧ Differentiable ℝ (B.Om t) := by
  obtain ⟨N0, hMain⟩ := piece_smooth_auxMain Pr β Cg
  refine ⟨N0, fun p hβ hN κ B R K Nprev hG hS t ht ↦ ?_⟩
  obtain ⟨-, -, -, -, hFam⟩ := hMain p hβ hN R K Nprev hG hS
  have hX : Differentiable ℝ (R.X t) := Analysis.R10_propagator_aux1 (R.Xt t)
  have hpc : ∀ i, Differentiable ℝ (Pres2.realTh R.X p.N (piece Pr p R Nprev i) t) ∧
      Differentiable ℝ (Pres2.realOm R.X p.N (piece Pr p R Nprev i) t) := by
    intro i
    have h := hFam i i
    exact ⟨differentiable_realTh R.X p.N _ t hX fun l q ↦
        ((h l q).1.1 t ht).differentiable (by simp),
      differentiable_realOm R.X p.N _ t hX fun l q ↦
        ((h l q).2.1 t ht).differentiable (by simp)⟩
  obtain ⟨hThp, -, hOmp, -, -, -, -⟩ := piece_smooth_auxBg hS.wf
  refine ⟨hpc, fun n ↦ ⟨?_, ?_⟩, (hThp.1 t ht).differentiable (by simp),
      (hOmp.1 t ht).differentiable (by simp)⟩
  · have : thetaUpTo Pr p R Nprev n t = fun y ↦ ∑ j ∈ Finset.range n,
        Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t y := rfl
    rw [this]; exact Differentiable.fun_sum fun j _ ↦ (hpc (j + 1)).1
  · have : omegaUpTo Pr p R Nprev n t = fun y ↦ ∑ j ∈ Finset.range n,
        Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t y := rfl
    rw [this]; exact Differentiable.fun_sum fun j _ ↦ (hpc (j + 1)).2

/-- Lemma 4.7(i). Above a threshold, for every `j₀ ≥ 1` the partial sum of the first `j₀` pieces
solves `∂ₜθ = F_θ - (U + u)·∇θ - u·∇Th` and `∂ₜω = F_ω + κ ∂₀θ - (U + u)·∇ω - u·∇Om` exactly on the
stage, with `u` its Biot–Savart velocity and the forces `forceThUpTo`, `forceOmUpTo`. -/
theorem thetaUpTo_solves (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → PotentialTheoryR2 →
      ∀ j₀, 1 ≤ j₀ → ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
        HasDerivWithinAt (fun s ↦ thetaUpTo Pr p R Nprev j₀ s x)
          (forceThUpTo Pr p R Nprev j₀ t x
            - advect (fun y ↦ B.U t y + velUpTo Pr p R Nprev j₀ t y) (thetaUpTo Pr p R Nprev j₀ t) x
            - advect (velUpTo Pr p R Nprev j₀ t) (B.Th t) x) (Icc B.tIn B.τ) t ∧
        HasDerivWithinAt (fun s ↦ omegaUpTo Pr p R Nprev j₀ s x)
          (forceOmUpTo Pr p R Nprev j₀ t x + κ * pd 0 (thetaUpTo Pr p R Nprev j₀ t) x
            - advect (fun y ↦ B.U t y + velUpTo Pr p R Nprev j₀ t y) (omegaUpTo Pr p R Nprev j₀ t) x
            - advect (velUpTo Pr p R Nprev j₀ t) (B.Om t) x) (Icc B.tIn B.τ) t := by
  obtain ⟨Nb, hb⟩ := thetaUpTo_one_solves Pr β Cg
  obtain ⟨Ns, hs⟩ := thetaUpTo_solves_step Pr β Cg
  obtain ⟨Nd, hd⟩ := thetaUpTo_solves_auxD Pr β Cg
  refine ⟨max Nb (max Ns Nd), fun p hβ hN κ B R K Nprev hG hS hP j₀ hj₀ t ht x ↦ ?_⟩
  have hNb : Nb ≤ p.N := (le_max_left _ _).trans hN
  have hNs : Ns ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNd : Nd ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨hpc, hup, hTh, hOm⟩ := hd p hβ hNd R K Nprev hG hS t ht
  induction j₀, hj₀ using Nat.le_induction with
  | base => exact hb p hβ hNb R K Nprev hG hS t ht x
  | succ J hJ ih =>
      obtain ⟨ihθ, ihω⟩ := ih
      obtain ⟨stθ, stω⟩ := hs p hβ hNs R K Nprev hG hS hP J hJ t ht x
      have eθ : ∀ s, thetaUpTo Pr p R Nprev (J + 1) s x =
          thetaUpTo Pr p R Nprev J s x + Pres2.realTh R.X p.N (piece Pr p R Nprev (J + 1)) s x := by
        intro s; simp [thetaUpTo, Finset.sum_range_succ]
      have eω : ∀ s, omegaUpTo Pr p R Nprev (J + 1) s x =
          omegaUpTo Pr p R Nprev J s x + Pres2.realOm R.X p.N (piece Pr p R Nprev (J + 1)) s x := by
        intro s; simp [omegaUpTo, Finset.sum_range_succ]
      have eθf : thetaUpTo Pr p R Nprev (J + 1) t =
          fun y ↦ thetaUpTo Pr p R Nprev J t y +
            Pres2.realTh R.X p.N (piece Pr p R Nprev (J + 1)) t y := by
        funext y; simp [thetaUpTo, Finset.sum_range_succ]
      have eωf : omegaUpTo Pr p R Nprev (J + 1) t =
          fun y ↦ omegaUpTo Pr p R Nprev J t y +
            Pres2.realOm R.X p.N (piece Pr p R Nprev (J + 1)) t y := by
        funext y; simp [omegaUpTo, Finset.sum_range_succ]
      have ev : velUpTo Pr p R Nprev (J + 1) t = fun y ↦ velUpTo Pr p R Nprev J t y +
          biotSavart (Pres2.realOm R.X p.N (piece Pr p R Nprev (J + 1)) t) y := by
        funext y; simp [velUpTo, Finset.sum_range_succ]
      have eFθ : forceThUpTo Pr p R Nprev (J + 1) t x = forceThUpTo Pr p R Nprev J t x +
          FgoodTh Pr p R Nprev (J + 1) t x +
            Pres2.realTh R.X p.N (Ftilde Pr p R Nprev (J + 1)) t x -
          Pres2.realTh R.X p.N (Ftilde Pr p R Nprev J) t x := by
        simp only [forceThUpTo, Finset.sum_range_succ]; ring
      have eFω : forceOmUpTo Pr p R Nprev (J + 1) t x = forceOmUpTo Pr p R Nprev J t x +
          FgoodOm Pr p R Nprev (J + 1) t x +
            Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (J + 1)) t x -
          Pres2.realOm R.X p.N (Ftilde Pr p R Nprev J) t x := by
        simp only [forceOmUpTo, Finset.sum_range_succ]; ring
      set U := B.U t
      set vJ := velUpTo Pr p R Nprev J t
      set uN := biotSavart (Pres2.realOm R.X p.N (piece Pr p R Nprev (J + 1)) t)
      set θJ := thetaUpTo Pr p R Nprev J t
      set θN := Pres2.realTh R.X p.N (piece Pr p R Nprev (J + 1)) t
      set wJ := omegaUpTo Pr p R Nprev J t
      set wN := Pres2.realOm R.X p.N (piece Pr p R Nprev (J + 1)) t
      have hθJ : DifferentiableAt ℝ θJ x := (hup J).1 x
      have hθN : DifferentiableAt ℝ θN x := (hpc (J + 1)).1 x
      have hwJ : DifferentiableAt ℝ wJ x := (hup J).2 x
      have hwN : DifferentiableAt ℝ wN x := (hpc (J + 1)).2 x
      constructor
      · have hsum := ihθ.add stθ
        have hfun : (fun s ↦ thetaUpTo Pr p R Nprev (J + 1) s x) =
            fun s ↦ thetaUpTo Pr p R Nprev J s x +
              Pres2.realTh R.X p.N (piece Pr p R Nprev (J + 1)) s x :=
          funext eθ
        rw [hfun]
        refine hsum.congr_deriv ?_
        have hpdθ : ∀ i, pd i (thetaUpTo Pr p R Nprev (J + 1) t) x = pd i θJ x + pd i θN x :=
          fun i ↦ by rw [eθf]; exact pd_add hθJ hθN i
        have hpdS : ∀ i, pd i (fun y ↦ B.Th t y + thetaUpTo Pr p R Nprev (J + 1) t y) x =
            pd i (B.Th t) x + pd i (thetaUpTo Pr p R Nprev (J + 1) t) x :=
          fun i ↦ pd_add (hTh x) ((hup (J + 1)).1 x) i
        have hvx : ∀ i : Fin 2, velUpTo Pr p R Nprev (J + 1) t x i = vJ x i + uN x i := fun i ↦ by
          cas
        simp only [advect, PiLp.add_apply, hpdS, hpdθ, hvx, eFθ]
        ring
      · have hsum := ihω.add stω
        have hfun : (fun s ↦ omegaUpTo Pr p R Nprev (J + 1) s x) =
            fun s ↦ omegaUpTo Pr p R Nprev J s x +
              Pres2.realOm R.X p.N (piece Pr p R Nprev (J + 1)) s x :=
          funext eω
        rw [hfun]
        refine hsum.congr_deriv ?_
        have hpdθ : ∀ i, pd i (thetaUpTo Pr p R Nprev (J + 1) t) x = pd i θJ x + pd i θN x :=
          fun i ↦ by rw [eθf]; exact pd_add hθJ hθN i
        have hpdω : ∀ i, pd i (omegaUpTo Pr p R Nprev (J + 1) t) x = pd i wJ x + pd i wN x :=
          fun i ↦ by rw [eωf]; exact pd_add hwJ hwN i
        have hpdS : ∀ i, pd i (fun y ↦ B.Om t y + omegaUpTo Pr p R Nprev (J + 1) t y) x =
            pd i (B.Om t) x + pd i (omegaUpTo Pr p R Nprev (J + 1) t) x :=
          fun i ↦ pd_add (hOm x) ((hup (J + 1)).2 x) i
        have hvx : ∀ i : Fin 2, velUpTo Pr p R Nprev (J + 1) t x i = vJ x i + uN x i := fun i ↦ by
          cas
        simp only [advect, PiLp.add_apply, hpdS, hpdθ, hpdω, hvx, eFω]
        ring

/-- The exact equation for background plus layer. If the background solves the forced Boussinesq
equations with forces `FoldTh`, `FoldOm`, then the background plus the first `j₀` pieces solves them
with the old forces plus `forceThUpTo` and `forceOmUpTo`, including the layer's own advection. -/
theorem add_thetaUpTo_solves (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ)
        (FoldTh FoldOm : ℝ → R2 → ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
        HasDerivWithinAt (fun s ↦ B.Th s x) (FoldTh t x - advect (B.U t) (B.Th t) x)
          (Icc B.tIn B.τ) t ∧
        HasDerivWithinAt (fun s ↦ B.Om s x)
          (FoldOm t x + κ * pd 0 (B.Th t) x - advect (B.U t) (B.Om t) x) (Icc B.tIn B.τ) t) →
      ∀ j₀, 1 ≤ j₀ → ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
        HasDerivWithinAt (fun s ↦ B.Th s x + thetaUpTo Pr p R Nprev j₀ s x)
          (FoldTh t x + forceThUpTo Pr p R Nprev j₀ t x
            - advect (fun y ↦ B.U t y + velUpTo Pr p R Nprev j₀ t y)
                (fun y ↦ B.Th t y + thetaUpTo Pr p R Nprev j₀ t y) x) (Icc B.tIn B.τ) t ∧
        HasDerivWithinAt (fun s ↦ B.Om s x + omegaUpTo Pr p R Nprev j₀ s x)
          (FoldOm t x + forceOmUpTo Pr p R Nprev j₀ t x
            + κ * pd 0 (fun y ↦ B.Th t y + thetaUpTo Pr p R Nprev j₀ t y) x
            - advect (fun y ↦ B.U t y + velUpTo Pr p R Nprev j₀ t y)
                (fun y ↦ B.Om t y + omegaUpTo Pr p R Nprev j₀ t y) x) (Icc B.tIn B.τ) t := by
  obtain ⟨Ni, hi⟩ := thetaUpTo_solves Pr β Cg
  obtain ⟨Nd, hd⟩ := thetaUpTo_solves_auxD Pr β Cg
  refine ⟨max Ni Nd, fun p hβ hN κ B R K Nprev FoldTh FoldOm hG hS hP hbg j₀ hj₀ t ht x ↦ ?_⟩
  have hNi : Ni ≤ p.N := (le_max_left _ _).trans hN
  have hNd : Nd ≤ p.N := (le_max_right _ _).trans hN
  obtain ⟨-, hup, hTh, hOm⟩ := hd p hβ hNd R K Nprev hG hS t ht
  obtain ⟨hθ, hω⟩ := hi p hβ hNi R K Nprev hG hS hP j₀ hj₀ t ht x
  obtain ⟨bθ, bω⟩ := hbg t ht x
  have hpdT : ∀ i, pd i (fun y ↦ B.Th t y + thetaUpTo Pr p R Nprev j₀ t y) x =
      pd i (B.Th t) x + pd i (thetaUpTo Pr p R Nprev j₀ t) x :=
    fun i ↦ pd_add (hTh x) ((hup j₀).1 x) i
  have hpdO : ∀ i, pd i (fun y ↦ B.Om t y + omegaUpTo Pr p R Nprev j₀ t y) x =
      pd i (B.Om t) x + pd i (omegaUpTo Pr p R Nprev j₀ t) x :=
    fun i ↦ pd_add (hOm x) ((hup j₀).2 x) i
  constructor
  · refine (bθ.add hθ).congr_deriv ?_
    simp only [advect, PiLp.add_apply, hpdT]
    ring
  · refine (bω.add hω).congr_deriv ?_
    simp only [advect, PiLp.add_apply, hpdT, hpdO]
    ring

end Layer
end BoussinesqBlowup
