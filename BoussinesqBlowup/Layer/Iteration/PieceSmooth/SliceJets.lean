/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.PresentationCalculus
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.TangentCone.Prod

public import BoussinesqBlowup.Layer.Iteration.Support

/-!
# Smooth slices with jointly continuous jets

The building blocks of the smoothness of the pieces, in the class of time-dependent functions whose
slices are smooth in space and whose space derivatives are jointly continuous in time and space.
The class is closed under quotients and Taylor polynomials, and it contains the phase, the wave
vector and the fields of a well formed background (`piece_smooth_auxX`, `piece_smooth_auxBg`). The
parametrix amplitudes, the local and frozen velocities, the torques and the solution operator of a
`LayerKin` (`LayerKin.contDiff_continuousOn_jets_solOp`) keep the class, and so does each term of
the error `Def46.Ft` passed on by a piece.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

variable {κ : ℝ} {M : ℕ} {B : Background}

/-- A function jointly smooth on `[a, b] × ℝ²` has smooth slices with jointly continuous jets: each
`F t` is smooth and every space derivative is continuous in `(t, x)`. -/
theorem piece_smooth_auxJoint {a b : ℝ} (hab : a < b) {F : ℝ → R2 → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ)) :
    ((∀ tt ∈ Icc a b, ContDiff ℝ (⊤ : ℕ∞) ((F) tt)) ∧ ∀ w : List (Fin 2),
      ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w ((F) qz.1) qz.2) (Icc a b ×ˢ univ)) := by
  have hS : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have key : ∀ w : List (Fin 2), ∃ G : ℝ × R2 → ℝ, ContDiffOn ℝ ∞ G (Icc a b ×ˢ univ) ∧
      ∀ t ∈ Icc a b, ∀ x, iteratedPartialDeriv w (F t) x = G (t, x) := by
    intro w
    induction w with
    | nil => exact ⟨fun z ↦ F z.1 z.2, hF, fun t _ x ↦ rfl⟩
    | cons i w ih =>
        obtain ⟨G, hG, hGe⟩ := ih
        refine ⟨fun z ↦ fderivWithin ℝ G (Icc a b ×ˢ univ) z ((0 : ℝ), e i), ?_, ?_⟩
        · exact (hG.fderivWithin hS (m := ∞) (by simp)).clm_apply contDiffOn_const
        · intro t ht x
          have hfun : iteratedPartialDeriv w (F t) = fun y ↦ G (t, y) := funext fun y ↦ hGe t ht y
          change fderiv ℝ (iteratedPartialDeriv w (F t)) x (EuclideanSpace.single i (1 : ℝ)) =
              fderivWithin ℝ G (Icc a b ×ˢ univ) (t, x) (0, e i)
          rw [hfun]
          have hd : DifferentiableWithinAt ℝ G (Icc a b ×ˢ univ) (t, x) :=
            (hG.differentiableOn (by simp)) (t, x) ⟨ht, mem_univ _⟩
          have hι : HasFDerivWithinAt (fun y : R2 ↦ ((t, y) : ℝ × R2))
              (ContinuousLinearMap.inr ℝ ℝ R2) univ x :=
            ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
          have hc : HasFDerivAt (fun y : R2 ↦ G (t, y))
              ((fderivWithin ℝ G (Icc a b ×ˢ univ) (t, x)).comp
                (ContinuousLinearMap.inr ℝ ℝ R2)) x :=
            hasFDerivWithinAt_univ.mp (hd.hasFDerivWithinAt.comp x hι (fun y _ ↦ ⟨ht, mem_univ _⟩))
          rw [hc.fderiv]
          rfl
  constructor
  · intro t ht
    exact hF.comp_contDiff (contDiff_prodMk_right t) fun x ↦ ⟨ht, mem_univ _⟩
  · intro w
    obtain ⟨G, hG, hGe⟩ := key w
    exact hG.continuousOn.congr fun q hq ↦ hGe q.1 (mem_prod.1 hq).1 q.2

/-- A quotient `f/D` of functions with smooth slices and jointly continuous jets, with `D` never
zero, has smooth slices with jointly continuous jets. -/
private theorem piece_smooth_auxDiv {A : Set ℝ} {f D : ℝ → R2 → ℝ}
    (hf : ((∀ tt ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((f) tt)) ∧ ∀ w : List (Fin 2),
      ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((f) qz.1) qz.2) (A ×ˢ univ)))
    (hD : ((∀ tt ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((D) tt)) ∧ ∀ w : List (Fin 2),
      ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((D) qz.1) qz.2) (A ×ˢ univ)))
    (hD0 : ∀ t ∈ A, ∀ x, D t x ≠ 0) :
      ((∀ tt ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((fun t x ↦ f t x / D t x) tt)) ∧ ∀ w : List (Fin 2),
        ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((fun t x ↦ f t x / D t x) qz.1) qz.2) (A ×ˢ univ)) := by
  have key : ∀ w : List (Fin 2), ∃ F : ℝ → R2 → ℝ, ((∀ tt ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((F) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w ((F) qz.1) qz.2) (A ×ˢ univ)) ∧
      ∀ t ∈ A, iteratedPartialDeriv w (fun x ↦ f t x / D t x) = fun x ↦
        F t x / D t x ^ (w.length + 1) := by
    intro w
    induction w with
    | nil => exact ⟨f, hf, fun t _ ↦ by funext x; simp [iteratedPartialDeriv_word]⟩
    | cons i w ih =>
        obtain ⟨F, hF, hFe⟩ := ih
        refine ⟨fun t x ↦ ∂[i] (F t) x * D t x - ((w.length : ℝ) + 1) * F t x * ∂[i] (D t) x,
          ?_, ?_⟩
        · have h1 := Analysis.Reg_auxD_mul (Analysis.Reg_auxD_pderiv i hF) hD
          have h2 :=
            Analysis.Reg_auxD_mul (Analysis.Reg_auxD_smul
              (continuousOn_const (c := (w.length : ℝ) + 1)) hF)
            (Analysis.Reg_auxD_pderiv i hD)
          exact Analysis.Reg_auxD_sub h1 h2
        · intro t ht
          rw [iteratedPartialDeriv_cons, hFe t ht]
          funext x
          have hFd : DifferentiableAt ℝ (F t) x :=
            ((hF.1 t ht).differentiable (by simp)).differentiableAt
          have hDd : DifferentiableAt ℝ (D t) x :=
            ((hD.1 t ht).differentiable (by simp)).differentiableAt
          have hDx : D t x ≠ 0 := hD0 t ht x
          have hP0 : ∀ y, D t y ^ (w.length + 1) ≠ 0 := fun y ↦ pow_ne_zero _ (hD0 t ht y)
          have hpow := hDd.hasFDerivAt.pow (w.length + 1)
          have hinv := (hasFDerivAt_inv (𝕜 := ℝ) (hP0 x)).comp x hpow
          have hmul := hFd.hasFDerivAt.mul hinv
          have hfun : (fun y ↦ F t y / D t y ^ (w.length + 1)) =
              F t * ((fun y : ℝ ↦ y⁻¹) ∘ fun y ↦ D t y ^ (w.length + 1)) :=
            funext fun y ↦ by simp [div_eq_mul_inv]
          change fderiv ℝ (fun y ↦ F t y / D t y ^ (w.length + 1)) x
              (EuclideanSpace.single i (1 : ℝ)) =
            (fderiv ℝ (F t) x (EuclideanSpace.single i (1 : ℝ)) * D t x - ((w.length : ℝ) + 1) *
              F t x * fderiv ℝ (D t) x (EuclideanSpace.single i (1 : ℝ))) /
              D t x ^ (w.length + 1 + 1)
          rw [hfun, hmul.fderiv]
          simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Function.comp_apply]
          field_simp
          ring
  constructor
  · intro t ht
    exact (hf.1 t ht).div (hD.1 t ht) (hD0 t ht)
  · intro w
    obtain ⟨F, hF, hFe⟩ := key w
    have hc : ContinuousOn (fun q : ℝ × R2 ↦ F q.1 q.2 / D q.1 q.2 ^ (w.length + 1))
        (A ×ˢ univ) := by
      have hF0 := hF.2 []
      have hD0' := hD.2 []
      simp only [iteratedPartialDeriv_word] at hF0 hD0'
      exact hF0.div (hD0'.pow _) fun q hq ↦ pow_ne_zero _ (hD0 q.1 (mem_prod.1 hq).1 q.2)
    refine hc.congr fun q hq ↦ ?_
    change iteratedPartialDeriv w (fun x ↦ f q.1 x / D q.1 x) q.2 =
        F q.1 q.2 / D q.1 q.2 ^ (w.length + 1)
    rw [hFe q.1 (mem_prod.1 hq).1]

/-- Real and imaginary parts of a complex partial derivative are the partial derivatives of the real
and imaginary parts. -/
theorem piece_smooth_auxReIm {a : R2 → ℂ} {x : R2} (ha : DifferentiableAt ℝ a x) (i : Fin 2) :
    (pdC i a x).re = pd i (fun y ↦ (a y).re) x ∧ (pdC i a x).im = pd i (fun y ↦ (a y).im) x := by
  have h1 := (Complex.reCLM.hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  have h2 := (Complex.imCLM.hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  constructor
  · change (fderiv ℝ a x (e i)).re = fderiv ℝ (fun y ↦ (a y).re) x (e i)
    rw [show (fun y ↦ (a y).re) = (⇑Complex.reCLM ∘ a) from rfl, h1]
    rfl
  · change (fderiv ℝ a x (e i)).im = fderiv ℝ (fun y ↦ (a y).im) x (e i)
    rw [show (fun y ↦ (a y).im) = (⇑Complex.imCLM ∘ a) from rfl, h2]
    rfl

/-- The phase polynomials `R.Xt` are continuous in time on the stage. -/
theorem piece_smooth_auxXt (R : RecipeKin κ M B) : ContinuousOn R.Xt (Icc B.tIn B.τ) :=
  fun s hs ↦ (R.phase.solves s hs).continuousWithinAt

/-- The phase `R.X` has smooth slices with jointly continuous jets on the stage. -/
theorem piece_smooth_auxX (R : RecipeKin κ M B) :
    ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((fun t x ↦ R.X t x) tt)) ∧ ∀ w : List (Fin 2),
      ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((fun t x ↦ R.X t x) qz.1) qz.2)
      (Icc B.tIn B.τ ×ˢ univ)) := by
  have hXt := piece_smooth_auxXt R
  have hXij : ∀ ij : Analysis.Idx M, ContinuousOn (fun t ↦ R.Xt t ij) (Icc B.tIn B.τ) := fun ij ↦
    (continuous_apply ij).comp_continuousOn hXt
  have hXf : ∀ t, R.X t = fun x ↦ ∑ ij : Analysis.Idx M,
      (R.Xt t ij / ((Nat.factorial (ij.val.1 : ℕ) : ℝ) * (Nat.factorial (ij.val.2 : ℕ) : ℝ))) *
        Analysis.monom ij.val.1 ij.val.2 x := by
    intro t; funext x
    simp only [RecipeKin.X, Analysis.Poly.eval, Analysis.monom]
    exact Finset.sum_congr rfl fun ij _ ↦ by ring
  have h := Analysis.Reg_auxD_sum (A := Icc B.tIn B.τ) (Finset.univ : Finset (Analysis.Idx M))
    (F := fun ij t x ↦
      (R.Xt t ij / ((Nat.factorial (ij.val.1 : ℕ) : ℝ) * (Nat.factorial (ij.val.2 : ℕ) : ℝ))) *
      Analysis.monom ij.val.1 ij.val.2 x)
    (fun ij _ ↦ Analysis.Reg_auxD_smul ((hXij ij).div_const _)
      (Analysis.Reg_auxD_xonly (Analysis.monom_contDiff _ _)))
  exact Analysis.Reg_auxD_congr (fun t _ ↦ hXf t) h

/-- The wave vector `R.xiN` is continuous in time on the stage. -/
theorem piece_smooth_auxxiN (R : RecipeKin κ M B) :
    ContinuousOn (fun t ↦ R.xiN t) (Icc B.tIn B.τ) := by
  have hXt := piece_smooth_auxXt R
  have hc : ∀ i j : ℕ, ContinuousOn (fun t ↦ (R.Xt t).coeff i j) (Icc B.tIn B.τ) := by
    intro i j
    by_cases h : i + j ≤ M
    · simp only [Analysis.Poly.coeff, dite_eq_left h];
          exact (continuous_apply _).comp_continuousOn hXt
    · simp only [Analysis.Poly.coeff, dite_eq_right h]; exact continuousOn_const
  have he : ∀ t, R.xiN t = ((R.Xt t).coeff 1 0) • e 0 + ((R.Xt t).coeff 0 1) • e 1 := by
    intro t
    ext i
    fin_cases i <;> simp [RecipeKin.xiN, Layer.xiN, Analysis.Poly.linVec, e]
  have h : ContinuousOn (fun t ↦ ((R.Xt t).coeff 1 0) • e 0 + ((R.Xt t).coeff 0 1) • e 1)
      (Icc B.tIn B.τ) :=
    ((hc 1 0).smul (continuousOn_const (c := e 0))).add
      ((hc 0 1).smul (continuousOn_const (c := e 1)))
  exact h.congr fun t _ ↦ he t

/-- Taylor polynomials at the origin keep smooth slices with jointly continuous jets. -/
private theorem piece_smooth_auxTaylor {A : Set ℝ} {F : ℝ → R2 → ℝ}
    (hF : ((∀ tt ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((F) tt)) ∧ ∀ w : List (Fin 2),
      ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((F) qz.1) qz.2) (A ×ˢ univ)))
    (k : ℕ) :
    ((∀ tt ∈ A, ContDiff ℝ (⊤ : ℕ∞) ((fun (t : ℝ) (x : R2) ↦ Analysis.taylorTrunc k (F t) x) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w ((fun (t : ℝ) (x : R2) ↦ Analysis.taylorTrunc k (F t) x) qz.1) qz.2)
      (A ×ˢ univ)) := by
  have hm : ∀ j i : ℕ, ContinuousOn (fun t ↦ Analysis.mixedPartial j i (F t) 0) A := by
    intro j i
    have h := hF.2 (List.replicate j (0 : Fin 2) ++ List.replicate i 1)
    exact h.comp (f := fun t : ℝ ↦ (t, (0 : R2)))
        ((continuous_id.prodMk continuous_const).continuousOn)
      (fun t ht ↦ mk_mem_prod ht (mem_univ _))
  have hterm :
      ∀ i j : ℕ,
      ((∀ tt ∈ A, ContDiff ℝ (⊤ : ℕ∞)
        ((fun (t : ℝ) (x : R2) ↦ (x 0) ^ j * (x 1) ^ (i - j) /
          ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
          Analysis.mixedPartial j (i - j) (F t) 0) tt)) ∧ ∀ w : List (Fin 2),
      ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w ((fun (t : ℝ) (x : R2) ↦
          (x 0) ^ j * (x 1) ^ (i - j) / ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
          Analysis.mixedPartial j (i - j) (F t) 0) qz.1) qz.2) (A ×ˢ univ)) := by
    intro i j
    have h1 : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : R2 ↦ (x 0) ^ j * (x 1) ^ (i - j) /
          ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ))) :=
      (Analysis.monom_contDiff j (i - j)).div_const _
    have h2 := Analysis.Reg_auxD_mul (Analysis.Reg_auxD_xonly (A := A) h1)
        (Analysis.Reg_auxD_const (hm j (i - j)))
    exact h2
  have hinner :
      ∀ i : ℕ,
      ((∀ tt ∈ A, ContDiff ℝ (⊤ : ℕ∞)
        ((fun (t : ℝ) (x : R2) ↦ ∑ j ∈ Finset.range (i + 1),
          (x 0) ^ j * (x 1) ^ (i - j) / ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
          Analysis.mixedPartial j (i - j) (F t) 0) tt)) ∧ ∀ w : List (Fin 2),
      ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w ((fun (t : ℝ) (x : R2) ↦ ∑ j ∈ Finset.range (i + 1),
          (x 0) ^ j * (x 1) ^ (i - j) / ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
          Analysis.mixedPartial j (i - j) (F t) 0) qz.1) qz.2) (A ×ˢ univ)) :=
    fun i ↦ Analysis.Reg_auxD_sum (Finset.range (i + 1)) (fun j _ ↦ hterm i j)
  have h := Analysis.Reg_auxD_sum (Finset.range (k + 1)) (fun i _ ↦ hinner i)
  refine Analysis.Reg_auxD_congr (fun t _ ↦ ?_) h
  funext x
  simp only [Analysis.taylorTrunc]

/-- For a well formed background, the temperature, velocity, vorticity and all their Taylor
polynomials have smooth slices with jointly continuous jets on the stage. -/
theorem piece_smooth_auxBg (hwf : B.WellFormed) :
    ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((B.Th) tt)) ∧ ∀ w : List (Fin 2),
      ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((B.Th) qz.1) qz.2)
      (Icc B.tIn B.τ ×ˢ univ)) ∧
      (∀ i : Fin 2, ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((fun t x ↦ B.U t x i) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((fun t x ↦ B.U t x i) qz.1) qz.2) (Icc B.tIn B.τ ×ˢ univ))) ∧
    ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((B.Om) tt)) ∧ ∀ w : List (Fin 2),
      ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((B.Om) qz.1) qz.2)
      (Icc B.tIn B.τ ×ˢ univ)) ∧
    (∀ k : ℕ, ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((fun t x ↦ B.PMTh k t x) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w ((fun t x ↦ B.PMTh k t x) qz.1) qz.2) (Icc B.tIn B.τ ×ˢ univ))) ∧
    (∀ (k : ℕ) (i : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((fun t x ↦ B.PMU k t x i) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((fun t x ↦ B.PMU k t x i) qz.1) qz.2) (Icc B.tIn B.τ ×ˢ univ))) ∧
    (∀ k : ℕ, ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((fun t x ↦ B.PMOm k t x) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w ((fun t x ↦ B.PMOm k t x) qz.1) qz.2) (Icc B.tIn B.τ ×ˢ univ))) ∧
    (∀ i : Fin 2, ContinuousOn (fun t ↦ B.G t i) (Icc B.tIn B.τ)) := by
  have hTh : ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((B.Th) tt)) ∧ ∀ w : List (Fin 2),
      ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((B.Th) qz.1) qz.2)
      (Icc B.tIn B.τ ×ˢ univ)) := piece_smooth_auxJoint hwf.tIn_lt hwf.smoothTh
  have hU : ∀ i : Fin 2, ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((fun t x ↦ B.U t x i) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w ((fun t x ↦ B.U t x i) qz.1) qz.2) (Icc B.tIn B.τ ×ˢ univ)) := by
    intro i
    have hUi : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 i) (Icc B.tIn B.τ ×ˢ univ) :=
      ((EuclideanSpace.proj i).contDiff.comp_contDiffOn hwf.smoothU).congr fun z _ ↦ by rfl
    exact piece_smooth_auxJoint hwf.tIn_lt hUi
  have hOm : ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((B.Om) tt)) ∧ ∀ w : List (Fin 2),
      ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((B.Om) qz.1) qz.2)
      (Icc B.tIn B.τ ×ˢ univ)) := by
    have h := Analysis.Reg_auxD_sub (Analysis.Reg_auxD_pderiv 0 (hU 1))
        (Analysis.Reg_auxD_pderiv 1 (hU 0))
    refine Analysis.Reg_auxD_congr (fun t ht ↦ ?_) h
    funext x
    exact hwf.Om_eq t ht x
  have hG : ∀ i : Fin 2, ContinuousOn (fun t ↦ B.G t i) (Icc B.tIn B.τ) := by
    have hp : ∀ j : Fin 2, ContinuousOn (fun t ↦ pd j (B.Th t) 0) (Icc B.tIn B.τ) := fun j ↦
      (hTh.2 [j]).comp (f := fun t : ℝ ↦ (t, (0 : R2)))
        ((continuous_id.prodMk continuous_const).continuousOn)
        (fun t ht ↦ mk_mem_prod ht (mem_univ _))
    intro i
    have hfun : (fun t ↦ B.G t i) = fun t ↦ pd i (B.Th t) 0 := by
      funext t
      fin_cases i <;> simp [Background.G, e]
    rw [hfun]
    exact hp i
  refine ⟨hTh, hU, hOm, fun k ↦ piece_smooth_auxTaylor hTh k, fun k i ↦ ?_, fun k ↦
      piece_smooth_auxTaylor hOm k, hG⟩
  fin_cases i
  · exact Analysis.Reg_auxD_congr (fun t _ ↦ by
    funext x; simp [Background.PMU, Analysis.taylorTruncVec])
      (piece_smooth_auxTaylor (hU 0) k)
  · exact Analysis.Reg_auxD_congr (fun t _ ↦ by
    funext x; simp [Background.PMU, Analysis.taylorTruncVec])
      (piece_smooth_auxTaylor (hU 1) k)

/-- The flow propagator `Φ` and the amplitude propagator `R̂` are jointly continuous on the square
of the stage. -/
theorem piece_smooth_auxProps (R : RecipeKin κ M B) (hwf : B.WellFormed) (hA : 1 ≤ B.Aflat)
    (hξ : ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖) :
    ContinuousOn (fun p : ℝ × ℝ ↦ R.Phi p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ R.Rhat p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) := by
  have hDc := continuousOn_D _ hwf
  obtain ⟨_, -, -, -, -, -, hG⟩ := piece_smooth_auxBg hwf
  have hxi := piece_smooth_auxxiN R
  have hXt := piece_smooth_auxXt R
  have hc : ∀ i j : ℕ, ContinuousOn (fun t ↦ (R.Xt t).coeff i j) (Icc B.tIn B.τ) := by
    intro i j
    by_cases h : i + j ≤ M
    · simp only [Analysis.Poly.coeff, dite_eq_left h];
          exact (continuous_apply _).comp_continuousOn hXt
    · simp only [Analysis.Poly.coeff, dite_eq_right h]; exact continuousOn_const
  have hb : ContinuousOn (fun t ↦ bCoef R.Xt t) (Icc B.tIn B.τ) :=
    (hc 1 0).congr fun t _ ↦ by simp [bCoef, Layer.xiN, Analysis.Poly.linVec]
  have hGv : ContinuousOn (fun t ↦ B.G t) (Icc B.tIn B.τ) := by
    have he : ∀ t, B.G t = (B.G t 0) • e 0 + (B.G t 1) • e 1 := by
      intro t; ext i; fin_cases i <;> simp [e]
    have h : ContinuousOn (fun t ↦ (B.G t 0) • e 0 + (B.G t 1) • e 1) (Icc B.tIn B.τ) :=
      ((hG 0).smul (continuousOn_const (c := e 0))).add
        ((hG 1).smul (continuousOn_const (c := e 1)))
    exact h.congr fun t _ ↦ he t
  have hxi' : ContinuousOn (fun t ↦ Layer.xiN R.Xt t) (Icc B.tIn B.τ) := hxi
  have hperp : ContinuousOn (fun t ↦ perp (Layer.xiN R.Xt t)) (Icc B.tIn B.τ) := by
    have h : ContinuousOn (fun t ↦ (-((R.Xt t).coeff 0 1)) • e 0 + ((R.Xt t).coeff 1 0) • e 1)
        (Icc B.tIn B.τ) :=
      ((hc 0 1).neg.smul (continuousOn_const (c := e 0))).add
        ((hc 1 0).smul (continuousOn_const (c := e 1)))
    exact h.congr fun t _ ↦ by simp [perp, Layer.xiN, Analysis.Poly.linVec]
  have ha : ContinuousOn (fun t ↦ aCoef B R.Xt t) (Icc B.tIn B.τ) := by
    have h :=
      ((hperp.inner hGv).neg).div ((hxi'.norm.pow 2).mul (continuousOn_const (c := B.Aflat)))
      (fun t ht ↦ by
        have h1 : 0 < ‖Layer.xiN R.Xt t‖ := lt_of_lt_of_le (by positivity) (hξ t ht)
        exact mul_ne_zero (pow_ne_zero _ h1.ne') (ne_of_gt (by linarith)))
    exact h
  have hgen : ContinuousOn (fun t ↦ B.sigma κ • ampGen (aCoef B R.Xt t) (bCoef R.Xt t))
      (Icc B.tIn B.τ) := by
    obtain ⟨L, hL⟩ : ∃ L : ℝ × ℝ →ₗ[ℝ] (R2 →L[ℝ] R2), ∀ q, L q = ampGen q.1 q.2 :=
      ⟨{ toFun := fun q ↦ ampGen q.1 q.2,
         map_add' := fun q q' ↦ by ext v i; simp [ampGen]; ring,
         map_smul' := fun c q ↦ by ext v i; simp [ampGen]; ring }, fun q ↦ rfl⟩
    have hamp : Continuous fun q : ℝ × ℝ ↦ ampGen q.1 q.2 :=
      L.continuous_of_finiteDimensional.congr fun q ↦ hL q
    exact (hamp.comp_continuousOn (ha.prodMk hb)).const_smul (B.sigma κ)
  exact ⟨linPropagator_jointly_continuous _ _ _ hDc R.Phi R.flow,
    linPropagator_jointly_continuous _ _ _ hgen R.Rhat R.prop⟩

/-- For `β > 0` there is a threshold above which `(log N) ^ Cg ((log N) ^ Cg N ^ (-2β))² ≤ 1/8`. -/
theorem piece_smooth_auxThr (β Cg : ℝ) (hβ : 0 < β) :
    ∃ Nthr : ℝ, ∀ N : ℝ, Nthr ≤ N → Real.exp 1 ≤ N →
      Real.log N ^ Cg * (Real.log N ^ Cg * N ^ (-(2 * β))) ^ 2 ≤ 1 / 8 := by
  have ho := isLittleO_log_rpow_rpow_atTop (3 * Cg) (by linarith : 0 < 4 * β)
  have hev := ho.bound (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N0, fun N hN hNe ↦ ?_⟩
  have hN1 : 1 < N := lt_of_lt_of_le (by have := Real.add_one_lt_exp (one_ne_zero); linarith) hNe
  have hN0' : 0 < N := by linarith
  have hlog : 0 < Real.log N := Real.log_pos hN1
  have h := hN0 N hN
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hN0'.le _)] at h
  have h2 : (Real.log N ^ Cg) ^ 2 = Real.log N ^ (2 * Cg) := by cas
  have h3 : (N ^ (-(2 * β))) ^ 2 = (N ^ (4 * β))⁻¹ := by cas
  have h4 : Real.log N ^ Cg * Real.log N ^ (2 * Cg) = Real.log N ^ (3 * Cg) := by
    rw [← Real.rpow_add hlog]; congr 1; ring
  have e1 : Real.log N ^ Cg * (Real.log N ^ Cg * N ^ (-(2 * β))) ^ 2 =
      Real.log N ^ (3 * Cg) * (N ^ (4 * β))⁻¹ := by grind
  rw [e1, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hN0' _)]
  linarith

/-- Under `HX` with `CX ℓ'² ≤ 1/8`, the phase has nonvanishing gradient, `|∇X|² > 0`, on the ball of
radius `2ℓ'`. -/
theorem piece_smooth_auxGradSq {X : R2 → ℝ} {γ CX ℓ' : ℝ} {M : ℕ} (hX : HX X M γ CX ℓ')
    (hsmall : CX * ℓ' ^ 2 ≤ 1 / 8) :
    ∀ x ∈ Metric.ball (0 : R2) (2 * ℓ'), 0 < gradSq X x := by
  intro x hx
  have h1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖fderiv ℝ X 0‖ := hX.grad_lower
  have h2 : ‖fderiv ℝ X x - fderiv ℝ X 0‖ ≤ CX * ℓ' ^ 2 := hX.grad_dev x hx
  have h3 : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
  have h4 : (3 : ℝ) / 8 ≤ ‖fderiv ℝ X x‖ := by
    have := norm_sub_norm_le (fderiv ℝ X 0) (fderiv ℝ X x)
    rw [← norm_neg, neg_sub] at h2
    linarith
  by_contra hle
  push Not at hle
  have hsq : gradSq X x = 0 := le_antisymm hle (by unfold gradSq; positivity)
  have h0 : pd 0 X x = 0 ∧ pd 1 X x = 0 := by
    unfold gradSq at hsq
    constructor <;> nlinarith [sq_nonneg (pd 0 X x), sq_nonneg (pd 1 X x)]
  have hop := Analysis.opNorm_le_two_mul_of_basis (fderiv ℝ X x) (M := 0) le_rfl
    (by rw [show EuclideanSpace.single 0 (1 : ℝ) = e 0 from rfl, show (fderiv ℝ X x) (e 0) =
         pd 0 X x from rfl, h0.1, abs_zero])
    (by rw [show EuclideanSpace.single 1 (1 : ℝ) = e 1 from rfl, show (fderiv ℝ X x) (e 1) =
         pd 1 X x from rfl, h0.2, abs_zero])
  linarith

/-- The real and imaginary parts of `parT N φ a` in terms of second derivatives and gradients of the
real and imaginary parts of `a`. -/
private theorem piece_smooth_auxParT {a : R2 → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (N : ℝ)
    (φ : R2 → ℝ) (x : R2) :
    (parT N φ a x).re =
      (pd 0 (pd 0 (fun y ↦ (a y).re)) x + pd 1 (pd 1 (fun y ↦ (a y).re)) x)
        - 2 * N * (pd 0 φ x * pd 0 (fun y ↦ (a y).im) x + pd 1 φ x * pd 1 (fun y ↦ (a y).im) x)
        - N * (a x).im * lap φ x ∧
    (parT N φ a x).im =
      (pd 0 (pd 0 (fun y ↦ (a y).im)) x + pd 1 (pd 1 (fun y ↦ (a y).im)) x)
        + 2 * N * (pd 0 φ x * pd 0 (fun y ↦ (a y).re) x + pd 1 φ x * pd 1 (fun y ↦ (a y).re) x)
        + N * (a x).re * lap φ x := by
  have hd : Differentiable ℝ a := ha.differentiable (by simp)
  have hpd : ∀ j, Differentiable ℝ (pdC j a) :=
    fun j ↦ (contDiff_pdC ha j).differentiable (by simp)
  have r1 : ∀ j y, (pdC j a y).re = pd j (fun y ↦ (a y).re) y :=
    fun j y ↦ (piece_smooth_auxReIm (hd y) j).1
  have i1 : ∀ j y, (pdC j a y).im = pd j (fun y ↦ (a y).im) y :=
    fun j y ↦ (piece_smooth_auxReIm (hd y) j).2
  have r2 : ∀ i j, (pdC i (pdC j a) x).re = pd i (pd j (fun y ↦ (a y).re)) x := by
    intro i j
    rw [(piece_smooth_auxReIm ((hpd j) x) i).1]
    congr 1
    funext y
    exact r1 j y
  have i2 : ∀ i j, (pdC i (pdC j a) x).im = pd i (pd j (fun y ↦ (a y).im)) x := by
    intro i j
    rw [(piece_smooth_auxReIm ((hpd j) x) i).2]
    congr 1
    funext y
    exact i1 j y
  unfold parT lapC
  constructor
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, r1, i1, r2, Complex.re_ofNat, Complex.im_ofNat]
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, r1, i1, i2, Complex.re_ofNat, Complex.im_ofNat]
    ring

/-- `parT N φ a` is smooth for smooth `a` and `φ`. -/
private theorem piece_smooth_auxParTsmooth {a : R2 → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (N : ℝ) {φ : R2 → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : ContDiff ℝ (⊤ : ℕ∞) (parT N φ a) := by
  have hc : ∀ {g : R2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (g y : ℂ)) :=
    fun hg ↦ Complex.ofRealCLM.contDiff.comp hg
  have hp : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (pd i φ) := fun i ↦ contDiff_top_iteratedPartialDeriv hφ [i]
  have hl : ContDiff ℝ (⊤ : ℕ∞) (lap φ) :=
    (contDiff_top_iteratedPartialDeriv hφ [0, 0]).add (contDiff_top_iteratedPartialDeriv hφ [1, 1])
  have h1 : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (pdC i a) := fun i ↦ contDiff_pdC ha i
  have h2 : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (pdC i (pdC j a)) :=
    fun i j ↦ contDiff_pdC (h1 j) i
  change ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (pdC 0 (pdC 0 a) x + pdC 1 (pdC 1 a) x) +
    2 * Complex.I * N * ((pd 0 φ x : ℂ) * pdC 0 a x + (pd 1 φ x : ℂ) * pdC 1 a x) +
    Complex.I * N * a x * (lap φ x : ℂ))
  exact (((h2 0 0).add (h2 1 1)).add
      (contDiff_const.mul (((hc (hp 0)).mul (h1 0)).add ((hc (hp 1)).mul (h1 1))))).add
    ((contDiff_const.mul ha).mul (hc hl))

/-- The parametrix amplitudes `parA` and the envelope velocity `uMenvC` of a supported amplitude
stay in any class of time-dependent functions closed under the ring operations, constant multiples,
spatial derivatives, finite sums and division by a nonvanishing function. -/
theorem parA_uMenvC_of_closed (I : Set ℝ) (Q : (ℝ → R2 → ℝ) → Prop)
    (hcongr : ∀ {F G : ℝ → R2 → ℝ}, (∀ t ∈ I, F t = G t) → Q G → Q F)
    (hslice : ∀ {F : ℝ → R2 → ℝ}, Q F → ∀ t ∈ I, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (hxonly : ∀ {φ : R2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → Q fun _ x ↦ φ x) (hzero : Q fun _ _ ↦ 0)
    (hadd : ∀ {F G : ℝ → R2 → ℝ}, Q F → Q G → Q fun t x ↦ F t x + G t x)
    (hsub : ∀ {F G : ℝ → R2 → ℝ}, Q F → Q G → Q fun t x ↦ F t x - G t x)
    (hmul : ∀ {F G : ℝ → R2 → ℝ}, Q F → Q G → Q fun t x ↦ F t x * G t x)
    (hneg : ∀ {F : ℝ → R2 → ℝ}, Q F → Q fun t x ↦ -F t x)
    (hsmul : ∀ (c : ℝ) {F : ℝ → R2 → ℝ}, Q F → Q fun t x ↦ c * F t x)
    (hdiv : ∀ {F D : ℝ → R2 → ℝ}, Q F → Q D → (∀ t ∈ I, ∀ x, D t x ≠ 0) → Q fun t x ↦ F t x / D t x)
    (hderiv : ∀ (i : Fin 2) {F : ℝ → R2 → ℝ}, Q F → Q fun t x ↦ pd i (F t) x)
    (hsum : ∀ (s : Finset ℕ) {F : ℕ → ℝ → R2 → ℝ}, (∀ k ∈ s, Q (F k)) →
      Q fun t x ↦ ∑ k ∈ s, F k t x)
    (X : ℝ → R2 → ℝ) (hX : Q X) (N : ℝ) (hN : N ≠ 0) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ t ∈ I, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < gradSq (X t) x)
    {g : ℝ → R2 → ℝ} (hg : Q g) (hgs : ∀ t ∈ I, ∀ x ∉ Metric.closedBall (0 : R2) r, g t x = 0)
    (l : ℕ) (hl : 1 ≤ l) (K : ℕ) :
    (∀ k, Q (fun t x ↦ (parA N (fun y ↦ (l : ℝ) * X t y) (g t) k x).re) ∧
      Q (fun t x ↦ (parA N (fun y ↦ (l : ℝ) * X t y) (g t) k x).im) ∧
      ∀ t ∈ I, ContDiff ℝ (⊤ : ℕ∞) (parA N (fun y ↦ (l : ℝ) * X t y) (g t) k)) ∧
    (∀ i : Fin 2, Q (fun t x ↦ (uMenvC K N (fun y ↦ (l : ℝ) * X t y) (g t) i x).re) ∧
      Q (fun t x ↦ (uMenvC K N (fun y ↦ (l : ℝ) * X t y) (g t) i x).im)) := by
  have hφ : Q (fun t y ↦ (l : ℝ) * X t y) := hsmul (l : ℝ) hX
  have hp : ∀ i : Fin 2, Q (fun t x ↦ pd i (fun y ↦ (l : ℝ) * X t y) x) := fun i ↦ hderiv i hφ
  have hlap : Q (fun t x ↦ lap (fun y ↦ (l : ℝ) * X t y) x) :=
    hadd (hderiv 0 (hp 0)) (hderiv 1 (hp 1))
  have hgsq : Q (fun t x ↦ N ^ 2 * gradSq (fun y ↦ (l : ℝ) * X t y) x) := by
    have h := hsmul (N ^ 2) (hadd (hmul (hp 0) (hp 0)) (hmul (hp 1) (hp 1)))
    refine hcongr (fun t _ ↦ ?_) h
    funext x
    simp only [gradSq, sq]
  have hpd : ∀ t ∈ I, ∀ (i : Fin 2) (x : R2), pd i (fun y ↦ (l : ℝ) * X t y) x =
      (l : ℝ) * pd i (X t) x := by
    intro t ht i x
    have hd : DifferentiableAt ℝ (X t) x :=
      ((hslice hX t ht).differentiable (by simp)).differentiableAt
    change fderiv ℝ (fun y ↦ (l : ℝ) * X t y) x (e i) = (l : ℝ) * fderiv ℝ (X t) x (e i)
    rw [(hd.hasFDerivAt.const_mul (l : ℝ)).fderiv]
    simp [smul_eq_mul]
  have hposφ : ∀ t ∈ I, ∀ x ∈ Metric.ball (0 : R2) (2 * r),
      0 < N ^ 2 * gradSq (fun y ↦ (l : ℝ) * X t y) x := by
    intro t ht x hx
    have h1 := hpos t ht x hx
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
    unfold gradSq at h1 ⊢
    rw [hpd t ht 0 x, hpd t ht 1 x]
    have : 0 < N ^ 2 := by positivity
    nlinarith [mul_pos this (mul_pos (mul_pos hl0 hl0) h1)]
  let χ : ContDiffBump (0 : R2) := ⟨r, 3 * r / 2, hr, by linarith⟩
  have hχ1 : ∀ x ∈ Metric.closedBall (0 : R2) r, χ x = 1 := fun x hx ↦ χ.one_of_mem_closedBall hx
  have hχ0 : ∀ x, x ∉ Metric.ball (0 : R2) (2 * r) → χ x = 0 := fun x hx ↦
    χ.zero_of_le_dist
      (by rw [Metric.mem_ball] at hx; change 3 * r / 2 ≤ dist x 0; linarith [not_lt.mp hx])
  have hDn : Q (fun t x ↦ χ x * (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * X t y) x) + (1 - χ x)) :=
    hadd (hmul (hxonly χ.contDiff) hgsq) (hxonly (contDiff_const.sub χ.contDiff))
  have hDn0 : ∀ t ∈ I, ∀ x,
      χ x * (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * X t y) x) + (1 - χ x) ≠ 0 := by
    intro t ht x
    by_cases hx : x ∈ Metric.ball (0 : R2) (2 * r)
    · have ha := hposφ t ht x hx
      by_cases hc : χ x = 0
      · rw [hc]; norm_num
      · have hcp : 0 < χ x := lt_of_le_of_ne χ.nonneg (Ne.symm hc)
        have hc1 : χ x ≤ 1 := χ.le_one
        nlinarith [mul_pos hcp ha]
    · rw [hχ0 x hx]; norm_num
  have hDeq : ∀ t (x : R2), x ∈ Metric.closedBall (0 : R2) r →
      N ^ 2 * gradSq (fun y ↦ (l : ℝ) * X t y) x =
        χ x * (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * X t y) x) + (1 - χ x) := by
    intro t x hx; rw [hχ1 x hx]; ring
  have hK : IsClosed (Metric.closedBall (0 : R2) r) := Metric.isClosed_closedBall
  have main : ∀ k, Q (fun t x ↦ (parA N (fun y ↦ (l : ℝ) * X t y) (g t) k x).re) ∧
      Q (fun t x ↦ (parA N (fun y ↦ (l : ℝ) * X t y) (g t) k x).im) ∧
      ∀ t ∈ I, ContDiff ℝ (⊤ : ℕ∞) (parA N (fun y ↦ (l : ℝ) * X t y) (g t) k) := by
    intro k
    induction k with
    | zero =>
        have e0 : ∀ t ∈ I, parA N (fun y ↦ (l : ℝ) * X t y) (g t) 0 =
            fun x ↦
              ((-(g t x /
                (χ x * (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * X t y) x) + (1 - χ x))) : ℝ) : ℂ) := by
          intro t ht
          funext x
          simp only [parA]
          by_cases hx : x ∈ Metric.closedBall (0 : R2) r
          · rw [← hDeq t x hx]; push_cast; ring
          · rw [hgs t ht x hx]; simp
        have hq := hneg (hdiv hg hDn hDn0)
        refine ⟨hcongr (fun t ht ↦ ?_) hq, hcongr (fun t ht ↦ ?_) (hzero),
          fun t ht ↦ ?_⟩
        · beta_reduce; funext x; rw [e0 t ht]; beta_reduce; rw [Complex.ofReal_re]
        · funext x; rw [e0 t ht]; beta_reduce; rw [Complex.ofReal_im]
        · rw [e0 t ht]
          exact Complex.ofRealCLM.contDiff.comp
              (((hslice hg t ht).div (hslice hDn t ht) (hDn0 t ht)).neg)
    | succ k ih =>
        obtain ⟨hre, him, hcd⟩ := ih
        have hvan : ∀ t ∈ I, ∀ x ∉ Metric.closedBall (0 : R2) r,
            parT N (fun y ↦ (l : ℝ) * X t y) (parA N (fun y ↦ (l : ℝ) * X t y) (g t) k) x = 0 := by
          intro t ht x hx
          have h0 := parA_eq_zero_off hK (hgs t ht) N (fun y ↦ (l : ℝ) * X t y)
          have h1 : ∀ i, ∀ x ∉ Metric.closedBall (0 : R2) r,
              pdC i (parA N (fun y ↦ (l : ℝ) * X t y) (g t) k) x = 0 := fun i x hx ↦ by
            change fderiv ℝ _ x (e i) = 0
            rw [fderiv_eq_zero_of_eq_zero_off hK (h0 k) x hx]; simp
          have h2 : ∀ i j, ∀ x ∉ Metric.closedBall (0 : R2) r,
              pdC i (pdC j (parA N (fun y ↦ (l : ℝ) * X t y) (g t) k)) x = 0 := fun i j x hx ↦ by
            change fderiv ℝ _ x (e i) = 0
            rw [fderiv_eq_zero_of_eq_zero_off hK (h1 j) x hx]; simp
          simp [parT, lapC, h0 k x hx, h1 0 x hx, h1 1 x hx, h2 0 0 x hx, h2 1 1 x hx]
        have e1 : ∀ t ∈ I, parA N (fun y ↦ (l : ℝ) * X t y) (g t) (k + 1) = fun x ↦
            parT N (fun y ↦ (l : ℝ) * X t y) (parA N (fun y ↦ (l : ℝ) * X t y) (g t) k) x /
              ((χ x * (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * X t y) x) + (1 - χ x) : ℝ) : ℂ) := by
          intro t ht
          funext x
          simp only [parA]
          by_cases hx : x ∈ Metric.closedBall (0 : R2) r
          · rw [← hDeq t x hx]
          · rw [hvan t ht x hx]; simp
        have hReT := hsub (hsub (hadd (hderiv 0 (hderiv 0 hre)) (hderiv 1 (hderiv 1 hre)))
          (hsmul (2 * N) (hadd (hmul (hp 0) (hderiv 0 him)) (hmul (hp 1) (hderiv 1 him)))))
          (hmul (hsmul N him) hlap)
        have hImT := hadd (hadd (hadd (hderiv 0 (hderiv 0 him)) (hderiv 1 (hderiv 1 him)))
          (hsmul (2 * N) (hadd (hmul (hp 0) (hderiv 0 hre)) (hmul (hp 1) (hderiv 1 hre)))))
          (hmul (hsmul N hre) hlap)
        have hReQ := hdiv hReT hDn hDn0
        have hImQ := hdiv hImT hDn hDn0
        refine ⟨hcongr (fun t ht ↦ ?_) hReQ, hcongr (fun t ht ↦ ?_) hImQ, fun t ht ↦ ?_⟩
        · beta_reduce
          funext x
          rw [e1 t ht]
          simp only [Complex.div_ofReal_re]
          rw [(piece_smooth_auxParT (hcd t ht) N (fun y ↦ (l : ℝ) * X t y) x).1]
        · beta_reduce
          funext x
          rw [e1 t ht]
          simp only [Complex.div_ofReal_im]
          rw [(piece_smooth_auxParT (hcd t ht) N (fun y ↦ (l : ℝ) * X t y) x).2]
        · rw [e1 t ht]
          have hcast : ContDiff ℝ (⊤ : ℕ∞)
              (fun x ↦
                ((χ x * (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * X t y) x) + (1 - χ x) : ℝ) : ℂ)) :=
            Complex.ofRealCLM.contDiff.comp (hslice hDn t ht)
          simp only [div_eq_mul_inv]
          exact (piece_smooth_auxParTsmooth (hcd t ht) N (hslice hφ t ht)).mul
            (hcast.inv fun x ↦ by exact_mod_cast hDn0 t ht x)
  refine ⟨main, fun i ↦ ?_⟩
  have hAre : Q (fun t x ↦ (parAK N (fun y ↦ (l : ℝ) * X t y) (g t) K x).re) := by
    have h := hsum (Finset.range (K + 1)) (fun k _ ↦ (main k).1)
    refine hcongr (fun t _ ↦ ?_) h
    funext x; simp [parAK, Complex.re_sum]
  have hAim : Q (fun t x ↦ (parAK N (fun y ↦ (l : ℝ) * X t y) (g t) K x).im) := by
    have h := hsum (Finset.range (K + 1)) (fun k _ ↦ (main k).2.1)
    refine hcongr (fun t _ ↦ ?_) h
    funext x; simp [parAK, Complex.im_sum]
  have hAcd : ∀ t ∈ I, ContDiff ℝ (⊤ : ℕ∞) (parAK N (fun y ↦ (l : ℝ) * X t y) (g t) K) := by
    intro t ht
    unfold parAK
    exact ContDiff.sum fun k _ ↦ (main k).2.2 t ht
  have hAd : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ (parAK N (fun y ↦ (l : ℝ) * X t y) (g t) K) x :=
    fun t ht x ↦ ((hAcd t ht).differentiable (by simp)).differentiableAt
  constructor
  · have h := hsub (hderiv i hAre) (hsmul N (hmul (hp i) hAim))
    refine hcongr (fun t ht ↦ ?_) h
    funext x
    show (uMenvC K N (fun y ↦ (l : ℝ) * X t y) (g t) i x).re =
      pd i (fun x ↦ (parAK N (fun y ↦ (l : ℝ) * X t y) (g t) K x).re) x -
        N * (pd i (fun y ↦ (l : ℝ) * X t y) x * (parAK N (fun y ↦ (l : ℝ) * X t y) (g t) K x).im)
    unfold uMenvC
    rw [Complex.add_re, (piece_smooth_auxReIm (hAd t ht x) i).1]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
    ring
  · have h := hadd (hderiv i hAim) (hsmul N (hmul (hp i) hAre))
    refine hcongr (fun t ht ↦ ?_) h
    funext x
    show (uMenvC K N (fun y ↦ (l : ℝ) * X t y) (g t) i x).im =
      pd i (fun x ↦ (parAK N (fun y ↦ (l : ℝ) * X t y) (g t) K x).im) x +
        N * (pd i (fun y ↦ (l : ℝ) * X t y) x * (parAK N (fun y ↦ (l : ℝ) * X t y) (g t) K x).re)
    unfold uMenvC
    rw [Complex.add_im, (piece_smooth_auxReIm (hAd t ht x) i).2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- For an envelope `g` with smooth slices and jointly continuous jets, supported in the closed ball
of radius `r` where the phase gradient does not vanish, the amplitudes `parA` and the velocity
envelope of harmonic `l ≥ 1` have the same regularity. -/
theorem piece_smooth_auxPar (R : RecipeKin κ M B) (N : ℝ) (hN : N ≠ 0) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < gradSq (R.X t) x)
    {g : ℝ → R2 → ℝ} (hg : ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((g) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((g) qz.1) qz.2)
      (Icc B.tIn B.τ ×ˢ univ)))
    (hgs : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) r, g t x = 0)
    (l : ℕ) (hl : 1 ≤ l) (K : ℕ) :
    (∀ k,
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
        ((fun t x ↦ (parA N (fun y ↦ (l : ℝ) * R.X t y) (g t) k x).re) tt)) ∧ ∀ w : List (Fin 2),
      ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w ((fun t x ↦ (parA N (fun y ↦ (l : ℝ) * R.X t y) (g t) k x).re) qz.1)
        qz.2) (Icc B.tIn B.τ ×ˢ univ)) ∧
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
        ((fun t x ↦ (parA N (fun y ↦ (l : ℝ) * R.X t y) (g t) k x).im) tt)) ∧ ∀ w : List (Fin 2),
        ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((fun t x ↦
            (parA N (fun y ↦ (l : ℝ) * R.X t y) (g t) k x).im) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ)) ∧
      ∀ t ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (parA N (fun y ↦ (l : ℝ) * R.X t y) (g t) k)) ∧
    (∀ i : Fin 2,
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
        ((fun t x ↦ (uMenvC K N (fun y ↦ (l : ℝ) * R.X t y) (g t) i x).re) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w ((fun t x ↦
          (uMenvC K N (fun y ↦ (l : ℝ) * R.X t y) (g t) i x).re) qz.1) qz.2)
      (Icc B.tIn B.τ ×ˢ univ)) ∧
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
        ((fun t x ↦ (uMenvC K N (fun y ↦ (l : ℝ) * R.X t y) (g t) i x).im) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((fun t x ↦
            (uMenvC K N (fun y ↦ (l : ℝ) * R.X t y) (g t) i x).im) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) := by
  exact parA_uMenvC_of_closed (Icc B.tIn B.τ) (fun F ↦
      (∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (F tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w (F qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))
    Analysis.Reg_auxD_congr (fun h ↦ h.1) Analysis.Reg_auxD_xonly (Analysis.Reg_auxD_zero2 _)
      Analysis.Reg_auxD_add
    Analysis.Reg_auxD_sub Analysis.Reg_auxD_mul Analysis.Reg_auxD_neg (fun _ _ h ↦
      Analysis.Reg_auxD_smul continuousOn_const h)
    piece_smooth_auxDiv (fun i _ h ↦ Analysis.Reg_auxD_pderiv i h) (fun s _ h ↦
      Analysis.Reg_auxD_sum s h) R.X
    (piece_smooth_auxX R) N hN hr hpos hg hgs l hl K

/-- The local velocity `uMpres` of a presentation vanishes on harmonic 0. -/
theorem piece_smooth_auxUM0 (M : ℕ) (X : ℝ → R2 → ℝ) (N : ℝ) (P : Analysis.Pres) (m : Fin 2) :
    (∀ (q : Fin 2) (t : ℝ), (uMpres M X N P m).g 0 q t = fun _ ↦ 0) := by
  intro q t
  funext x
  have hφ : (fun y : R2 ↦ ((0 : ℕ) : ℝ) * X t y) = fun _ ↦ (0 : ℝ) := by funext y; simp
  have hgs : ∀ y : R2, gradSq (fun _ : R2 ↦ (0 : ℝ)) y = 0 := fun y ↦ by simp [gradSq, pd]
  have hA : ∀ (g : R2 → ℝ) (k : ℕ), parA N (fun _ : R2 ↦ (0 : ℝ)) g k = fun _ ↦ 0 := by
    intro g k
    induction k with
    | zero => funext y; simp [parA, hgs y]
    | succ k ih => funext y; simp [parA, ih, hgs y]
  have hAK : ∀ g : R2 → ℝ, parAK N (fun _ : R2 ↦ (0 : ℝ)) g M = fun _ ↦ 0 := by
    intro g; funext y; unfold parAK; exact Finset.sum_eq_zero fun k _ ↦ by rw [hA g k]
  have hW : ∀ (g : R2 → ℝ) (i : Fin 2), uMenvC M N (fun _ : R2 ↦ (0 : ℝ)) g i x = 0 := by
    intro g i
    unfold uMenvC pdC
    rw [hAK g]
    simp
  have hk : ∀ s : Fin 2, uMpacket M N (fun _ : R2 ↦ (0 : ℝ)) (P.g 0 s t) m x = (0, 0) := by
    intro s
    unfold uMpacket
    split_ifs <;> simp [hW]
  change (∑ s : Fin 2, requad s
      (uMpacket M N (fun y : R2 ↦ ((0 : ℕ) : ℝ) * X t y) (P.g 0 s t) m x).1
      (uMpacket M N (fun y : R2 ↦ ((0 : ℕ) : ℝ) * X t y) (P.g 0 s t) m x).2 q) = 0
  rw [hφ, Fin.sum_univ_two, hk 0, hk 1]
  fin_cases q <;> simp [requad]

/-- `omToTrig` keeps smooth slices with jointly continuous jets. -/
private theorem piece_smooth_auxOT {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2), ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((P).g l sl) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w (((P).g l sl) qz.1) qz.2) (Icc B.tIn B.τ ×ˢ univ)))) :
    (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((omToTrig P).g l sl) tt)) ∧ ∀ w : List (Fin 2),
        ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w (((omToTrig P).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) := by
  intro l sl
  fin_cases sl
  · exact Analysis.Reg_auxD_congr (fun t _ ↦ by funext x; simp [omToTrig])
        (Analysis.Reg_auxD_neg (h l 1))
  · exact Analysis.Reg_auxD_congr (fun t _ ↦ by funext x; simp [omToTrig]) (h l 0)

/-- `trigToOm` keeps smooth slices with jointly continuous jets. -/
theorem piece_smooth_auxTO {Q : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2), ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Q).g l sl) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w (((Q).g l sl) qz.1) qz.2) (Icc B.tIn B.τ ×ˢ univ)))) :
    (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((trigToOm Q).g l sl) tt)) ∧ ∀ w : List (Fin 2),
        ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w (((trigToOm Q).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) := by
  intro l sl
  fin_cases sl
  · exact Analysis.Reg_auxD_congr (fun t _ ↦ by funext x; simp [trigToOm]) (h l 1)
  · exact Analysis.Reg_auxD_congr (fun t _ ↦ by funext x; simp [trigToOm])
        (Analysis.Reg_auxD_neg (h l 0))

/-- `presGradCoeff i` keeps smooth slices with jointly continuous jets. -/
private theorem piece_smooth_auxPGC {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2), ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((P).g l sl) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w (((P).g l sl) qz.1) qz.2) (Icc B.tIn B.τ ×ˢ univ)))) (i : Fin 2) :
    (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((presGradCoeff i P).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((presGradCoeff i P).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) :=
  fun l sl ↦ Analysis.Reg_auxD_pderiv i (h l sl)

/-- `presGrad R.X N i` keeps smooth slices with jointly continuous jets. -/
private theorem piece_smooth_auxPG (R : RecipeKin κ M B) (N : ℝ) {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2), ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((P).g l sl) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w (((P).g l sl) qz.1) qz.2) (Icc B.tIn B.τ ×ˢ univ)))) (i : Fin 2) :
    (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((presGrad R.X N i P).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((presGrad R.X N i P).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) := by
  have hX := piece_smooth_auxX R
  intro l sl
  have hc := Analysis.Reg_auxD_smul (continuousOn_const (c := N * (l : ℝ)))
      (Analysis.Reg_auxD_pderiv i hX)
  fin_cases sl
  · exact Analysis.Reg_auxD_congr (fun t _ ↦ by funext x; simp [presGrad]; rfl)
      (Analysis.Reg_auxD_sub (Analysis.Reg_auxD_pderiv i (h l 0))
        (Analysis.Reg_auxD_mul (h l 1) hc))
  · exact Analysis.Reg_auxD_congr (fun t _ ↦ by funext x; simp [presGrad]; rfl)
      (Analysis.Reg_auxD_add (Analysis.Reg_auxD_pderiv i (h l 1))
        (Analysis.Reg_auxD_mul (h l 0) hc))

/-- For a presentation with smooth slices and jointly continuous jets, supported in the closed ball
of radius `r` where the phase gradient does not vanish, the local velocity `uMpres` has the same
regularity. -/
theorem piece_smooth_auxUMp (R : RecipeKin κ M B) (N : ℝ) (hN : N ≠ 0) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < gradSq (R.X t) x)
    (K : ℕ) {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2), ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((P).g l sl) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w (((P).g l sl) qz.1) qz.2) (Icc B.tIn B.τ ×ˢ univ))))
    (hs : (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
      ∀ x ∉ Metric.closedBall (0 : R2) r, (P).g l sl t x = 0)) (m : Fin 2) :
    (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((uMpres K R.X N P m).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((uMpres K R.X N P m).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) := by
  intro l sl
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact Analysis.Reg_auxD_congr (fun t _ ↦ piece_smooth_auxUM0 K R.X N P m sl t)
        (Analysis.Reg_auxD_zero2 _)
  · have hW0 := (piece_smooth_auxPar R N hN hr hpos (h l 0)
        (fun t ht x hx ↦ hs t ht l 0 x hx) l hl K).2
    have hW1 :=
      (piece_smooth_auxPar R N hN hr hpos (h l 1) (fun t ht x hx ↦ hs t ht l 1 x hx) l hl K).2
    fin_cases m <;> fin_cases sl
    · exact Analysis.Reg_auxD_congr (fun t _ ↦ by
      funext x; simp [uMpres, uMpacket, requad, Fin.sum_univ_two])
        (Analysis.Reg_auxD_add (hW0 1).2 (hW1 1).1)
    · exact Analysis.Reg_auxD_congr (fun t _ ↦ by
      funext x; simp [uMpres, uMpacket, requad, Fin.sum_univ_two])
        (Analysis.Reg_auxD_add (Analysis.Reg_auxD_neg (hW0 1).1) (hW1 1).2)
    · exact Analysis.Reg_auxD_congr (fun t _ ↦ by
      funext x; simp [uMpres, uMpacket, requad, Fin.sum_univ_two]; ring)
        (Analysis.Reg_auxD_sub (Analysis.Reg_auxD_neg (hW0 0).2) (hW1 0).1)
    · exact Analysis.Reg_auxD_congr (fun t _ ↦ by
      funext x; simp [uMpres, uMpacket, requad, Fin.sum_univ_two]; ring)
        (Analysis.Reg_auxD_sub (hW0 0).1 (hW1 0).2)

/-- When the wave vector stays away from zero, the frozen velocity `uFrPres` keeps smooth slices
with jointly continuous jets. -/
private theorem piece_smooth_auxUFr (R : RecipeKin κ M B) (N : ℝ) (hN : N ≠ 0)
    (hξ : ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖)
    {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2), ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((P).g l sl) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w (((P).g l sl) qz.1) qz.2) (Icc B.tIn B.τ ×ˢ univ)))) (m : Fin 2) :
    (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((uFrPres (R.xi N) P m).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((uFrPres (R.xi N) P m).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) := by
  have hperp : Continuous (perp : R2 → R2) := by
    unfold perp
    exact (((EuclideanSpace.proj (1 : Fin 2)).continuous.neg.smul
        (continuous_const (y := e 0)))).add
      (((EuclideanSpace.proj (0 : Fin 2)).continuous).smul (continuous_const (y := e 1)))
  have hxi := piece_smooth_auxxiN R
  intro l sl
  have hc : ContinuousOn (fun t ↦ perp ((l : ℝ) • R.xi N t) m / ‖(l : ℝ) • R.xi N t‖ ^ 2)
      (Icc B.tIn B.τ) := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun t _ ↦ ?_
      simp
    · have hv : ContinuousOn (fun t ↦ (l : ℝ) • R.xi N t) (Icc B.tIn B.τ) := by
        unfold RecipeKin.xi
        exact (hxi.const_smul N).const_smul (l : ℝ)
      refine (((EuclideanSpace.proj m).continuous.comp_continuousOn
          (hperp.comp_continuousOn hv))).div
        (hv.norm.pow 2) fun t ht ↦ ?_
      have h1 : 0 < ‖R.xiN t‖ := lt_of_lt_of_le (by positivity) (hξ t ht)
      have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
      unfold RecipeKin.xi
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0]
      exact pow_ne_zero _ (mul_ne_zero hl0.ne' (mul_ne_zero (abs_ne_zero.mpr hN) h1.ne'))
  have hk := Analysis.Reg_auxD_smul hc (h l sl)
  refine Analysis.Reg_auxD_congr (fun t _ ↦ ?_) hk
  funext x
  change (∑ q : Fin 2, requad q (P.g l q t x * perp ((l : ℝ) • R.xi N t) m /
      ‖(l : ℝ) • R.xi N t‖ ^ 2) 0 sl) =
    perp ((l : ℝ) • R.xi N t) m / ‖(l : ℝ) • R.xi N t‖ ^ 2 * P.g l sl t x
  rw [Fin.sum_univ_two]
  fin_cases sl <;> simp only [requad, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      ↓reduceIte, one_ne_zero] <;> ring

/-- The curvature torque `FtOm_torqueCurv` keeps smooth slices with jointly continuous jets. -/
private theorem piece_smooth_auxTqC (R : RecipeKin κ M B) (N : ℝ) {Z : ℕ → Pres2} {j : ℕ}
    (h : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((Z j).th).g l sl) tt)) ∧ ∀ w : List (Fin 2),
        ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((((Z j).th).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ)))) :
    (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtOm_torqueCurv R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtOm_torqueCurv R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) := by
  have hX := piece_smooth_auxX R
  have hp0 : ContinuousOn (fun t ↦ iteratedPartialDeriv [0] (fun x ↦ R.X t x) 0) (Icc B.tIn B.τ) :=
    (hX.2 [0]).comp (f := fun t : ℝ ↦ (t, (0 : R2)))
      ((continuous_id.prodMk continuous_const).continuousOn)
      (fun t ht ↦ mk_mem_prod ht (mem_univ _))
  have hpe : ∀ t, iteratedPartialDeriv [0] (fun x ↦ R.X t x) 0 = pd 0 (R.X t) 0 := fun t ↦ rfl
  have hpe2 : ∀ t x, ∂[0] (fun x ↦ R.X t x) x = pd 0 (R.X t) x := fun t x ↦ rfl
  have hfac := fun l : ℕ ↦
    Analysis.Reg_auxD_smul (continuousOn_const (c := N * (l : ℝ)))
      (Analysis.Reg_auxD_sub (Analysis.Reg_auxD_pderiv 0 hX) (Analysis.Reg_auxD_const hp0))
  intro l sl
  fin_cases sl
  · refine Analysis.Reg_auxD_congr (fun t _ ↦ ?_)
      (Analysis.Reg_auxD_smul (continuousOn_const (c := κ))
        (Analysis.Reg_auxD_mul (h l 1) (hfac l)))
    beta_reduce
    funext x
    change (∑ q : Fin 2, requad q 0
      (-(κ * ((Z j).th.g l q t x * (N * l * (pd 0 (R.X t) x - pd 0 (R.X t) 0))))) 0) = _
    rw [Fin.sum_univ_two, hpe t, hpe2 t x]
    simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  · refine Analysis.Reg_auxD_congr (fun t _ ↦ ?_)
      (Analysis.Reg_auxD_neg (Analysis.Reg_auxD_smul (continuousOn_const (c := κ))
        (Analysis.Reg_auxD_mul (h l 0) (hfac l))))
    beta_reduce
    funext x
    change (∑ q : Fin 2, requad q 0
      (-(κ * ((Z j).th.g l q t x * (N * l * (pd 0 (R.X t) x - pd 0 (R.X t) 0))))) 1) = _
    rw [Fin.sum_univ_two, hpe t, hpe2 t x]
    simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]
    ring

/-- The envelope torque `FtOm_torqueEnv` keeps smooth slices with jointly continuous jets. -/
private theorem piece_smooth_auxTqE (R : RecipeKin κ M B) (N : ℝ) {Z : ℕ → Pres2} {j : ℕ}
    (h : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((Z j).th).g l sl) tt)) ∧ ∀ w : List (Fin 2),
        ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((((Z j).th).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ)))) :
    (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtOm_torqueEnv R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtOm_torqueEnv R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) := by
  intro l sl
  fin_cases sl
  · refine Analysis.Reg_auxD_congr (fun t _ ↦ ?_)
      (Analysis.Reg_auxD_neg (Analysis.Reg_auxD_smul (continuousOn_const (c := κ))
        (Analysis.Reg_auxD_pderiv 0 (h l 0))))
    funext x
    change (∑ q : Fin 2, requad q (-(κ * pd 0 ((Z j).th.g l q t) x)) 0 0) =
        -(κ * pd 0 ((Z j).th.g l 0 t) x)
    rw [Fin.sum_univ_two]
    simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  · refine Analysis.Reg_auxD_congr (fun t _ ↦ ?_)
      (Analysis.Reg_auxD_neg (Analysis.Reg_auxD_smul (continuousOn_const (c := κ))
        (Analysis.Reg_auxD_pderiv 0 (h l 1))))
    funext x
    change (∑ q : Fin 2, requad q (-(κ * pd 0 ((Z j).th.g l q t) x)) 0 1) =
        -(κ * pd 0 ((Z j).th.g l 1 t) x)
    rw [Fin.sum_univ_two]
    simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]
    ring

/-- `Analysis.linMap` of the matrix of a linear map `T` is `T`. -/
theorem piece_smooth_auxLinMap (T : R2 →L[ℝ] R2) (x : R2) :
    Analysis.linMap (fun i j ↦ T (e j) i) x = T x := by
  have hx : x = x 0 • e 0 + x 1 • e 1 := by ext k; fin_cases k <;> simp [e]
  conv_rhs => rw [hx]
  rw [map_add, map_smul, map_smul]
  ext i
  fin_cases i <;> simp [Analysis.linMap, e] <;> ring

/-- The solution operator of a `LayerKin` keeps smooth slices with jointly continuous jets. -/
theorem LayerKin.contDiff_continuousOn_jets_solOp (K : LayerKin) (N : ℝ)
    (hΦ : ContinuousOn (fun p : ℝ × ℝ ↦ K.Phi p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
    (hRh : ContinuousOn (fun p : ℝ × ℝ ↦ K.Rhat p.1 p.2) (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
    {H : Pres2} (l : ℕ) (q : Fin 2)
    (hth : (∀ tt ∈ Icc K.B.tIn K.B.τ, ContDiff ℝ (⊤ : ℕ∞) (H.th.coef l q tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w (H.th.coef l q qz.1) qz.2)
        (Icc K.B.tIn K.B.τ ×ˢ univ))
    (hom : (∀ tt ∈ Icc K.B.tIn K.B.τ, ContDiff ℝ (⊤ : ℕ∞) (H.om.coef l q tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w (H.om.coef l q qz.1) qz.2)
        (Icc K.B.tIn K.B.τ ×ˢ univ)) :
    ((∀ tt ∈ Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ, ContDiff ℝ (⊤ : ℕ∞)
        ((fun (p : ℝ × ℝ) x ↦ (K.solOp N p.2 H).th.g l q p.1 x) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : (ℝ × ℝ) × R2 ↦
        iteratedPartialDeriv w ((fun (p : ℝ × ℝ) x ↦ (K.solOp N p.2 H).th.g l q p.1 x) qz.1) qz.2)
        ((Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) ×ˢ univ)) ∧
    ((∀ tt ∈ Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ, ContDiff ℝ (⊤ : ℕ∞)
        ((fun (p : ℝ × ℝ) x ↦ (K.solOp N p.2 H).om.g l q p.1 x) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : (ℝ × ℝ) × R2 ↦
        iteratedPartialDeriv w ((fun (p : ℝ × ℝ) x ↦ (K.solOp N p.2 H).om.g l q p.1 x) qz.1) qz.2)
        ((Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) ×ˢ univ)) := by
  have hZ : ∀ i j : Fin 2, ContinuousOn (fun p : ℝ × ℝ ↦ (K.Phi p.2 p.1) (e j) i)
      (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) := by
    intro i j
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ K.Phi p.2 p.1)
        (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
      hΦ.comp (continuousOn_snd.prodMk continuousOn_fst) fun p hp ↦
        ⟨(mem_prod.1 hp).2, (mem_prod.1 hp).1⟩
    exact (EuclideanSpace.proj i).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ R2 (e j)).continuous.comp_continuousOn h1)
  have hRe : ∀ i j : Fin 2, ContinuousOn (fun p : ℝ × ℝ ↦ (K.Rhat p.1 p.2) (e j) i)
      (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ) :=
    fun i j ↦ (EuclideanSpace.proj i).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ R2 (e j)).continuous.comp_continuousOn hRh)
  have hcθ := Analysis.Reg_auxD_comp (Z := fun p : ℝ × ℝ ↦ fun i j ↦ (K.Phi p.2 p.1) (e j) i)
    (Analysis.Reg_auxD_param (continuousOn_snd : ContinuousOn (Prod.snd : ℝ × ℝ → ℝ)
      (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
      (fun p hp ↦ (mem_prod.1 hp).2) hth) hZ
  have hcω := Analysis.Reg_auxD_comp (Z := fun p : ℝ × ℝ ↦ fun i j ↦ (K.Phi p.2 p.1) (e j) i)
    (Analysis.Reg_auxD_param (continuousOn_snd : ContinuousOn (Prod.snd : ℝ × ℝ → ℝ)
      (Icc K.B.tIn K.B.τ ×ˢ Icc K.B.tIn K.B.τ))
      (fun p hp ↦ (mem_prod.1 hp).2) hom) hZ
  have hexp : ∀ (p : ℝ × ℝ) (x : R2) (k : Fin 2),
      (K.Rhat p.1 p.2 ((H.th.coef l q p.2 (K.backLabel p.1 p.2 x)) • e 0 +
        (H.om.coef l q p.2 (K.backLabel p.1 p.2 x) / (K.B.nu K.κ N * l)) • e 1)) k =
      (K.Rhat p.1 p.2) (e 0) k *
        H.th.coef l q p.2 (Analysis.linMap (fun i j ↦ (K.Phi p.2 p.1) (e j) i) x) +
      (K.Rhat p.1 p.2) (e 1) k *
        (H.om.coef l q p.2 (Analysis.linMap (fun i j ↦ (K.Phi p.2 p.1) (e j) i) x) /
          (K.B.nu K.κ N * l)) := by
    intro p x k
    rw [piece_smooth_auxLinMap, map_add, map_smul, map_smul]
    show ((H.th.coef l q p.2 (K.backLabel p.1 p.2 x)) • (K.Rhat p.1 p.2) (e 0) +
      (H.om.coef l q p.2 (K.backLabel p.1 p.2 x) / (K.B.nu K.κ N * l)) •
        (K.Rhat p.1 p.2) (e 1)) k = _
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, LayerKin.backLabel]
    ring
  constructor
  · have h := Analysis.Reg_auxD_add (Analysis.Reg_auxD_smul (hRe 0 0) hcθ)
      (Analysis.Reg_auxD_smul (hRe 0 1) (Analysis.Reg_auxD_divc (K.B.nu K.κ N * l) hcω))
    refine Analysis.Reg_auxD_congr (fun p _ ↦ ?_) h
    funext x
    simp only [LayerKin.solOp, LayerKin.solOpPair]
    exact hexp p x 0
  · have h := Analysis.Reg_auxD_smul ((continuousOn_const (c := K.B.nu K.κ N * l)))
      (Analysis.Reg_auxD_add (Analysis.Reg_auxD_smul (hRe 1 0) hcθ)
        (Analysis.Reg_auxD_smul (hRe 1 1) (Analysis.Reg_auxD_divc (K.B.nu K.κ N * l) hcω)))
    refine Analysis.Reg_auxD_congr (fun p _ ↦ ?_) h
    funext x
    simp only [LayerKin.solOp, LayerKin.solOpPair]
    rw [hexp p x 1]

/-- With jointly continuous propagators, the evolution `solOp R N s P` of a presentation with smooth
slices and jointly continuous jets has the same regularity as a function of `(t, s, x)`. -/
theorem piece_smooth_auxSol (R : RecipeKin κ M B) (N : ℝ)
    (hΦ : ContinuousOn (fun p : ℝ × ℝ ↦ R.Phi p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (hRh : ContinuousOn (fun p : ℝ × ℝ ↦ R.Rhat p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    {P : Pres2}
    (hth : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((P.th).g l sl) tt)) ∧ ∀ w : List (Fin 2),
        ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w (((P.th).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))))
    (hom : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((P.om).g l sl) tt)) ∧ ∀ w : List (Fin 2),
        ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w (((P.om).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ)))) (l : ℕ) (q : Fin 2) :
    ((∀ tt ∈ Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ,
      ContDiff ℝ (⊤ : ℕ∞) ((fun (p : ℝ × ℝ) x ↦ (solOp R N p.2 P).th.g l q p.1 x) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : (ℝ × ℝ) × R2 ↦
        iteratedPartialDeriv w ((fun (p : ℝ × ℝ) x ↦ (solOp R N p.2 P).th.g l q p.1 x) qz.1) qz.2)
      ((Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) ×ˢ univ)) ∧
    ((∀ tt ∈ Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ,
      ContDiff ℝ (⊤ : ℕ∞) ((fun (p : ℝ × ℝ) x ↦ (solOp R N p.2 P).om.g l q p.1 x) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : (ℝ × ℝ) × R2 ↦
        iteratedPartialDeriv w ((fun (p : ℝ × ℝ) x ↦ (solOp R N p.2 P).om.g l q p.1 x) qz.1) qz.2)
      ((Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) ×ˢ univ)) :=
  R.layerKin.contDiff_continuousOn_jets_solOp N hΦ hRh l q (Analysis.Reg_auxD_P_coef hth l q)
    (Analysis.Reg_auxD_P_coef hom l q)

/-- The Duhamel piece of a source with smooth slices and jointly continuous jets, supported in a
fixed ball, has the same regularity, when the flow is bounded by `γ`. -/
theorem piece_smooth_auxDuh (R : RecipeKin κ M B) (N : ℝ) (hwf : B.WellFormed) {γ : ℝ}
    (hdef : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, ‖R.Phi t s‖ ≤ γ)
    (hΦ : ContinuousOn (fun p : ℝ × ℝ ↦ R.Phi p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (hRh : ContinuousOn (fun p : ℝ × ℝ ↦ R.Rhat p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    {H : Pres2}
    (hth : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((H.th).g l sl) tt)) ∧ ∀ w : List (Fin 2),
        ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w (((H.th).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))))
    (hom : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((H.om).g l sl) tt)) ∧ ∀ w : List (Fin 2),
        ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w (((H.om).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ)))) {r : ℝ}
    (hs : (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
      (H.th).g l sl t x = 0) ∧ (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
      ∀ x ∉ Metric.closedBall (0 : R2) r, (H.om).g l sl t x = 0)) (l : ℕ) (q : Fin 2) :
    ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((duhamel R N H).th.g l q) tt)) ∧
      ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w (((duhamel R N H).th.g l q) qz.1) qz.2) (Icc B.tIn B.τ ×ˢ univ)) ∧
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((duhamel R N H).om.g l q) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((duhamel R N H).om.g l q) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ)) := by
  have hDc := continuousOn_D _ hwf
  obtain ⟨hKθ, hKω⟩ := piece_smooth_auxSol R N hΦ hRh hth hom l q
  have hvan : ∀ t ∈ Icc B.tIn B.τ, ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) (γ * r),
      (solOp R N s H).th.g l q t x = 0 ∧ (solOp R N s H).om.g l q t x = 0 := by
    intro t ht s hs' x hx
    have hy : R.backLabel t s x ∉ Metric.closedBall (0 : R2) r := by
      intro hy
      apply hx
      rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      have hinv : R.Phi t s (R.Phi s t x) = x := by
        have h := linPropagator_inv (fun t ↦ B.D t) B.tIn B.τ hDc R.Phi R.flow s hs' t ht
        simpa using DFunLike.congr_fun h x
      have hγ : 0 ≤ γ := (norm_nonneg _).trans (hdef s hs' t ht)
      calc ‖x‖ = ‖R.Phi t s (R.Phi s t x)‖ := by rw [hinv]
        _ ≤ ‖R.Phi t s‖ * ‖R.Phi s t x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ γ * r := mul_le_mul (hdef s hs' t ht) hy (norm_nonneg _) hγ
    have h1 : H.th.coef l q s (R.backLabel t s x) = 0 := by
      unfold Analysis.Pres.coef; split_ifs; exacts [hs.1 s hs' l q _ hy, rfl]
    have h2 : H.om.coef l q s (R.backLabel t s x) = 0 := by
      unfold Analysis.Pres.coef; split_ifs; exacts [hs.2 s hs' l q _ hy, rfl]
    simp only [solOp, solOpPair]
    rw [h1, h2]
    simp
  have key : ∀ (K : ℝ → ℝ → R2 → ℝ),
      ((∀ tt ∈ Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ,
        ContDiff ℝ (⊤ : ℕ∞) ((fun (p : ℝ × ℝ) x ↦ K p.1 p.2 x) tt)) ∧ ∀ w : List (Fin 2),
        ContinuousOn (fun qz : (ℝ × ℝ) × R2 ↦
          iteratedPartialDeriv w ((fun (p : ℝ × ℝ) x ↦ K p.1 p.2 x) qz.1) qz.2)
        ((Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) ×ˢ univ)) →
      (∀ t ∈ Icc B.tIn B.τ, ∀ s ∈ Icc B.tIn B.τ,
        ∀ x ∉ Metric.closedBall (0 : R2) (γ * r), K t s x = 0) →
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((fun t x ↦ ∫ s in B.tIn..t, K t s x) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((fun t x ↦ ∫ s in B.tIn..t, K t s x) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ)) := by
    intro K hK2 hK0
    have hK1 : ∀ t ∈ Icc B.tIn B.τ,
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((fun s x ↦ K t s x) tt)) ∧ ∀ w : List (Fin 2),
          ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((fun s x ↦ K t s x) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ)) := fun t ht ↦
      Analysis.Reg_auxD_param (g := fun (pp : ℝ × ℝ) x ↦ K pp.1 pp.2 x)
        ((continuousOn_const.prodMk continuousOn_id : ContinuousOn
          (fun s : ℝ ↦ (t, s)) (Icc B.tIn B.τ)))
        (fun s hs' ↦ mk_mem_prod ht hs') hK2
    have hbd : ∀ t ∈ Icc B.tIn B.τ, ∀ w : List (Fin 2), ∃ Mb : ℝ, ∀ s ∈ Icc B.tIn B.τ, ∀ x,
        |iteratedPartialDeriv w (K t s) x| ≤ Mb :=
      fun t ht ↦ Analysis.Reg_auxD_bound_of_supp (hK1 t ht) fun s hs' ↦
        closure_minimal (fun x hx ↦ by_contra fun hx' ↦ hx (hK0 t ht s hs' x hx'))
          Metric.isClosed_closedBall
    constructor
    · intro t ht
      rw [contDiff_infty]
      intro n
      exact Analysis.Reg_auxD_int_smooth B.tIn B.τ n (K t) (hK1 t ht) (hbd t ht) t ht
    · intro w
      have e : ∀ qq ∈ Icc B.tIn B.τ ×ˢ (univ : Set R2),
          iteratedPartialDeriv w ((fun t x ↦ ∫ s in B.tIn..t, K t s x) qq.1) qq.2 =
          ∫ s in B.tIn..qq.1, iteratedPartialDeriv w (K qq.1 s) qq.2 := by
        intro qq hq
        have ht := (mem_prod.1 hq).1
        change iteratedPartialDeriv w (fun x ↦ ∫ s in B.tIn..qq.1, K qq.1 s x) qq.2 = _
        rw [Analysis.Reg_auxD_int_iter B.tIn B.τ (hK1 qq.1 ht) (hbd qq.1 ht) ht w]
      refine ContinuousOn.congr ?_ e
      have hF : ContinuousOn (fun rr : ℝ × ℝ × R2 ↦ iteratedPartialDeriv w (K rr.1 rr.2.1) rr.2.2)
          (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ ×ˢ univ) := by
        have hψ : Continuous (fun rr : ℝ × ℝ × R2 ↦ ((rr.1, rr.2.1), rr.2.2)) :=
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd)
        exact ContinuousOn.comp (g := fun qq : (ℝ × ℝ) × R2 ↦
            iteratedPartialDeriv w ((fun (p : ℝ × ℝ) x ↦ K p.1 p.2 x) qq.1) qq.2)
          (f := fun rr : ℝ × ℝ × R2 ↦ ((rr.1, rr.2.1), rr.2.2)) (hK2.2 w) hψ.continuousOn
          fun rr hr ↦
            mk_mem_prod (mk_mem_prod (mem_prod.1 hr).1 (mem_prod.1 (mem_prod.1 hr).2).1)
            (mem_univ _)
      exact Analysis.continuousOn_intervalIntegral_param B.tIn B.τ (fun t s x ↦
          iteratedPartialDeriv w (K t s) x) hF
  constructor
  · exact key (fun t s x ↦ (solOp R N s H).th.g l q t x) hKθ (fun t ht s hs' x hx ↦
        (hvan t ht s hs' x hx).1)
  · exact key (fun t s x ↦ (solOp R N s H).om.g l q t x) hKω (fun t ht s hs' x hx ↦
        (hvan t ht s hs' x hx).2)

/-- The partial sums `Def46.sumTo Z n` of pieces with smooth slices and jointly continuous jets,
supported in the closed ball of radius `r`, have smooth slices and jointly continuous jets and
vanish outside that ball. -/
private theorem piece_smooth_auxSumTo {r : ℝ}
    {Z : ℕ → Pres2} (hZ : ∀ i,
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((Z i).th).g l sl) tt)) ∧ ∀ w : List (Fin 2),
          ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((((Z i).th).g l sl) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((Z i).om).g l sl) tt)) ∧ ∀ w : List (Fin 2),
          ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((((Z i).om).g l sl) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ))))
    (hZs : ∀ i, (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
      ((Z i).th).g l sl t x = 0) ∧
      (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
        ((Z i).om).g l sl t x = 0))
    (n : ℕ) :
    ((∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((Def46.sumTo Z n).th).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((((Def46.sumTo Z n).th).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) ∧
    (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((Def46.sumTo Z n).om).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((((Def46.sumTo Z n).om).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ)))) ∧
    ((∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
      ((Def46.sumTo Z n).th).g l sl t x = 0) ∧
      (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
        ((Def46.sumTo Z n).om).g l sl t x = 0)) := by
  induction n with
  | zero =>
      exact ⟨⟨fun _ _ ↦ Analysis.Reg_auxD_zero2 _, fun _ _ ↦ Analysis.Reg_auxD_zero2 _⟩,
        fun t _ l sl x _ ↦ rfl, fun t _ l sl x _ ↦ rfl⟩
  | succ n ih =>
      refine ⟨⟨Analysis.Reg_auxD_P_add ih.1.1 (hZ (n + 1)).1,
          Analysis.Reg_auxD_P_add ih.1.2 (hZ (n + 1)).2⟩,
        fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · exact pres_add_eq_zero_off (fun l sl x hx ↦ ih.2.1 t ht l sl x hx) (fun l sl x hx ↦
            (hZs (n + 1)).1 t ht l sl x hx)
      · exact pres_add_eq_zero_off (fun l sl x hx ↦ ih.2.2 t ht l sl x hx) (fun l sl x hx ↦
            (hZs (n + 1)).2 t ht l sl x hx)

/-- Each term of the error `Def46.Ft` passed on by piece `j` has smooth slices with jointly
continuous jets, when all pieces have them and are supported in the closed ball of radius `r` where
the phase gradient does not vanish. -/
theorem piece_smooth_auxFtParts (R : RecipeKin κ M B) (N : ℝ) (hN : N ≠ 0)
    (hwf : B.WellFormed)
    {r : ℝ} (hr : 0 < r)
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < gradSq (R.X t) x)
    (hξ : ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖)
    {Z : ℕ → Pres2} (hZ : ∀ i,
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((Z i).th).g l sl) tt)) ∧ ∀ w : List (Fin 2),
          ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((((Z i).th).g l sl) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((((Z i).om).g l sl) tt)) ∧ ∀ w : List (Fin 2),
          ContinuousOn (fun qz : ℝ × R2 ↦ iteratedPartialDeriv w ((((Z i).om).g l sl) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ))))
    (hZs : ∀ i, (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
      ((Z i).th).g l sl t x = 0) ∧
      (∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
        ((Z i).om).g l sl t x = 0)) (j : ℕ) :
    (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtTh_quad R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtTh_quad R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtTh_taylor R N Z j).g l sl) tt)) ∧
          ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
            iteratedPartialDeriv w (((Def46.FtTh_taylor R N Z j).g l sl) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtTh_frozen R N Z j).g l sl) tt)) ∧
          ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
            iteratedPartialDeriv w (((Def46.FtTh_frozen R N Z j).g l sl) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ))) ∧
    (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtTh_transport R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtTh_transport R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtOm_quad R N Z j).g l sl) tt)) ∧
          ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
            iteratedPartialDeriv w (((Def46.FtOm_quad R N Z j).g l sl) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtOm_taylor R N Z j).g l sl) tt)) ∧
          ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
            iteratedPartialDeriv w (((Def46.FtOm_taylor R N Z j).g l sl) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ))) ∧
    (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtOm_transport R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtOm_transport R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtOm_torqueCurv R N Z j).g l sl) tt)) ∧
          ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
            iteratedPartialDeriv w (((Def46.FtOm_torqueCurv R N Z j).g l sl) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ))) ∧
      (∀ (l : ℕ) (sl : Fin 2),
        ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtOm_torqueEnv R N Z j).g l sl) tt)) ∧
          ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
            iteratedPartialDeriv w (((Def46.FtOm_torqueEnv R N Z j).g l sl) qz.1) qz.2)
          (Icc B.tIn B.τ ×ˢ univ))) := by
  obtain ⟨-, -, -, hPMTh, hPMU, hPMOm, hG⟩ := piece_smooth_auxBg hwf
  have hS := piece_smooth_auxSumTo hZ hZs
  have hUMj : ∀ m, (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((uMpres M R.X N (Z j).om m).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((uMpres M R.X N (Z j).om m).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) := fun m ↦
    piece_smooth_auxUMp R N hN hr hpos M (hZ j).2 (hZs j).2 m
  have hUMs : ∀ m, (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
        (((uMpres M R.X N (Def46.sumTo Z (j - 1)).om m).g l sl) tt)) ∧ ∀ w : List (Fin 2),
      ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w (((uMpres M R.X N (Def46.sumTo Z (j - 1)).om m).g l sl) qz.1) qz.2)
      (Icc B.tIn B.τ ×ˢ univ))) := fun m ↦
    piece_smooth_auxUMp R N hN hr hpos M (hS (j - 1)).1.2 (hS (j - 1)).2.2 m
  have ha1 :
      ∀ i : Fin 2,
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞)
        ((fun t x ↦ pd i (B.PMTh M t) x - pd i (B.PMTh 1 t) x) tt)) ∧ ∀ w : List (Fin 2),
      ContinuousOn (fun qz : ℝ × R2 ↦
        iteratedPartialDeriv w ((fun t x ↦ pd i (B.PMTh M t) x - pd i (B.PMTh 1 t) x) qz.1) qz.2)
      (Icc B.tIn B.τ ×ˢ univ)) := fun i ↦
    Analysis.Reg_auxD_sub (Analysis.Reg_auxD_pderiv i (hPMTh M))
      (Analysis.Reg_auxD_pderiv i (hPMTh 1))
  have ha2 :
      ∀ i : Fin 2, ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((fun t (_ : R2) ↦ B.G t i) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((fun t (_ : R2) ↦ B.G t i) qz.1) qz.2) (Icc B.tIn B.τ ×ˢ univ)) :=
    fun i ↦ Analysis.Reg_auxD_const (hG i)
  have ha3 :
      ∀ i : Fin 2,
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((fun t x ↦ B.PMU M t x i - B.PMU 1 t x i) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((fun t x ↦ B.PMU M t x i - B.PMU 1 t x i) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ)) := fun i ↦
    Analysis.Reg_auxD_sub (hPMU M i) (hPMU 1 i)
  have ha4 :
      ∀ i : Fin 2,
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) ((fun t x ↦ pd i (B.PMOm M t) x) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w ((fun t x ↦ pd i (B.PMOm M t) x) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ)) := fun i ↦ Analysis.Reg_auxD_pderiv i (hPMOm M)
  have hq : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.quadTh R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.quadTh R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) :=
    Analysis.Reg_auxD_P_add (Analysis.Reg_auxD_P_dot (fun m ↦ hUMj m) (fun m ↦
      piece_smooth_auxPG R N (hS j).1.1 m))
      (Analysis.Reg_auxD_P_dot (fun m ↦ hUMs m) (fun m ↦ piece_smooth_auxPG R N (hZ j).1 m))
  have hT1 : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtTh_quad R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtTh_quad R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) := Analysis.Reg_auxD_P_Ppos hq
  have hT2 : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtTh_taylor R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtTh_taylor R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) :=
    Analysis.Reg_auxD_P_add (Analysis.Reg_auxD_P_smulFun (ha1 0) (hUMj 0))
      (Analysis.Reg_auxD_P_smulFun (ha1 1) (hUMj 1))
  have hT3 : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtTh_frozen R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtTh_frozen R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) :=
    Analysis.Reg_auxD_P_add
      (Analysis.Reg_auxD_P_smulFun (ha2 0) (Analysis.Reg_auxD_P_add (hUMj 0)
        (Analysis.Reg_auxD_P_neg (piece_smooth_auxUFr R N hN hξ (hZ j).2 0))))
      (Analysis.Reg_auxD_P_smulFun (ha2 1) (Analysis.Reg_auxD_P_add (hUMj 1)
        (Analysis.Reg_auxD_P_neg (piece_smooth_auxUFr R N hN hξ (hZ j).2 1))))
  have hT4 : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtTh_transport R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtTh_transport R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) :=
    Analysis.Reg_auxD_P_add (Analysis.Reg_auxD_P_smulFun (ha3 0) (piece_smooth_auxPGC (hZ j).1 0))
      (Analysis.Reg_auxD_P_smulFun (ha3 1) (piece_smooth_auxPGC (hZ j).1 1))
  have hqO : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.quadOm R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.quadOm R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) :=
    Analysis.Reg_auxD_P_add
      (Analysis.Reg_auxD_P_dot (fun m ↦ hUMj m) (fun m ↦
        piece_smooth_auxPG R N (piece_smooth_auxOT (hS j).1.2) m))
      (Analysis.Reg_auxD_P_dot (fun m ↦ hUMs m) (fun m ↦
        piece_smooth_auxPG R N (piece_smooth_auxOT (hZ j).2) m))
  have hO1 : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtOm_quad R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtOm_quad R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) := Analysis.Reg_auxD_P_Ppos hqO
  have hO2 : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtOm_taylor R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtOm_taylor R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) :=
    Analysis.Reg_auxD_P_add (Analysis.Reg_auxD_P_smulFun (ha4 0) (hUMj 0))
      (Analysis.Reg_auxD_P_smulFun (ha4 1) (hUMj 1))
  have hO3 : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtOm_transport R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtOm_transport R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) :=
    Analysis.Reg_auxD_P_add (Analysis.Reg_auxD_P_smulFun (ha3 0)
      (piece_smooth_auxPGC (piece_smooth_auxOT (hZ j).2) 0))
      (Analysis.Reg_auxD_P_smulFun (ha3 1) (piece_smooth_auxPGC (piece_smooth_auxOT (hZ j).2) 1))
  have hO4 : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtOm_torqueCurv R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtOm_torqueCurv R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) := piece_smooth_auxTqC R N (hZ j).1
  have hO5 : (∀ (l : ℕ) (sl : Fin 2),
      ((∀ tt ∈ Icc B.tIn B.τ, ContDiff ℝ (⊤ : ℕ∞) (((Def46.FtOm_torqueEnv R N Z j).g l sl) tt)) ∧
        ∀ w : List (Fin 2), ContinuousOn (fun qz : ℝ × R2 ↦
          iteratedPartialDeriv w (((Def46.FtOm_torqueEnv R N Z j).g l sl) qz.1) qz.2)
        (Icc B.tIn B.τ ×ˢ univ))) := piece_smooth_auxTqE R N (hZ j).1
  exact ⟨hT1, hT2, hT3, hT4, hO1, hO2, hO3, hO4, hO5⟩

end Layer
end BoussinesqBlowup
