/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.PresentationCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

public import BoussinesqBlowup.Original.Layer.Iteration.PieceSmooth

/-!
# Parity of the pieces

Every piece `j ≥ 1` and every passed on error lies in the parity class `Pres2.InParityClass`
(`pieces_parity_env`), so the temperature of every piece is odd and its vorticity even
(`layer_pieces_parity`). The proof tracks a parity pattern through the operations that build a
piece: presentation gradients, products, the local and frozen velocities, the torques, `solOp`
and Duhamel integrals. It also defines the partial sums `thetaUpTo`, `omegaUpTo`, `velUpTo` and
their forces `forceThUpTo`, `forceOmUpTo`, with the rules for advection used in the exact equation.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

variable {κ : ℝ} {M : ℕ} {B : Background}

/-- The parity class of a presentation at time `t`: on every harmonic the slot 0 coefficients of
temperature and vorticity are even and the slot 1 coefficients odd. With an odd phase this makes the
realised temperature odd and the realised vorticity even. -/
private def Pres2.InParityClass (P : Pres2) (t : ℝ) : Prop :=
  ∀ l : ℕ, Analysis.IsEven (P.th.g l 0 t) ∧ Analysis.IsOdd (P.th.g l 1 t) ∧
    Analysis.IsEven (P.om.g l 0 t) ∧ Analysis.IsOdd (P.om.g l 1 t)

/-- If `f(-y) = L (f y)` for a linear map `L`, then `Df(-x) v = -L (Df(x) v)`. -/
private theorem pieces_parity_env_auxTw {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] F) {f : R2 → F} (h : ∀ y, f (-y) = L (f y)) (x v : R2) :
    fderiv ℝ f (-x) v = -(L (fderiv ℝ f x v)) := by
  have hf : ∀ z, f z = L (f (-z)) := fun z ↦ by simpa using h (-z)
  have hn : ∀ z : R2, HasFDerivAt (fun z : R2 ↦ -z) (-ContinuousLinearMap.id ℝ R2) z :=
    fun z ↦ (hasFDerivAt_id z).neg
  by_cases hd : DifferentiableAt ℝ f x
  · have hfx : HasFDerivAt f (fderiv ℝ f x) (-(-x)) := by rw [neg_neg]; exact hd.hasFDerivAt
    have h1 := L.hasFDerivAt.comp (-x) (hfx.comp (-x) (hn (-x)))
    have h2 := h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ hf z)
    rw [h2.fderiv]
    simp
  · have hd' : ¬DifferentiableAt ℝ f (-x) := by
      intro h2
      apply hd
      have h3 := L.differentiableAt.comp x (h2.comp x (hn x).differentiableAt)
      exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ hf z)
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd']
    simp

/-- If `f(-y) = ε f(y)`, each partial derivative satisfies `∂ᵢf(-y) = -ε ∂ᵢf(y)`. -/
theorem pd_comp_neg_of_parity {f : R2 → ℝ} {ε : ℝ} (h : ∀ y, f (-y) = ε * f y) (i : Fin 2) :
    (∀ y, pd i f (-y) = (-ε) * pd i f y) ∧ (∀ y, ∂[i] f (-y) = (-ε) * ∂[i] f y) := by
  have key : ∀ y v, fderiv ℝ f (-y) v = -((ε • ContinuousLinearMap.id ℝ ℝ) (fderiv ℝ f y v)) :=
    pieces_parity_env_auxTw (ε • ContinuousLinearMap.id ℝ ℝ) (fun y ↦ by simp [h y])
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · unfold pd
    rw [key]
    simp
  · unfold PDE.partialDeriv
    rw [key]
    simp

/-- Complex version: if `a(-y) = ε conj (a y)`, then `∂ᵢa(-y) = -ε conj (∂ᵢa y)`. -/
private theorem pieces_parity_env_auxC {a : R2 → ℂ} {ε : ℝ}
    (h : ∀ y, a (-y) = (ε : ℂ) * (starRingEnd ℂ) (a y)) (i : Fin 2) :
    ∀ y, pdC i a (-y) = ((-ε : ℝ) : ℂ) * (starRingEnd ℂ) (pdC i a y) := by
  have key : ∀ y v, fderiv ℝ a (-y) v =
      -((ε • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) (fderiv ℝ a y v)) :=
    pieces_parity_env_auxTw (ε • (Complex.conjCLE : ℂ →L[ℝ] ℂ))
      (fun y ↦ by simp [h y, Complex.real_smul])
  intro y
  unfold pdC
  rw [key]
  simp [Complex.real_smul]

/-- If `g(-y) = ε g(y)`, a derivative of order `|w|` has parity `(-1) ^ |w| ε`. -/
theorem iteratedPartialDeriv_comp_neg_of_parity {g : R2 → ℝ} {ε : ℝ} (h : ∀ y, g (-y) = ε * g y) :
    ∀ (w : List (Fin 2)) (y : R2),
      iteratedPartialDeriv w g (-y) = ((-1) ^ w.length * ε) * iteratedPartialDeriv w g y
  | [], y => by simp [iteratedPartialDeriv_word, h y]
  | i :: w, y => by
      have ih : ∀ y, iteratedPartialDeriv w g (-y) =
          ((-1) ^ w.length * ε) * iteratedPartialDeriv w g y :=
        iteratedPartialDeriv_comp_neg_of_parity h w
      rw [iteratedPartialDeriv_cons, (pd_comp_neg_of_parity ih i).2 y, List.length_cons, pow_succ]
      ring

/-- Taylor polynomials at the origin keep the parity: `g(-y) = ε g(y)` gives
`jet_k g(-y) = ε jet_k g(y)`. -/
theorem taylorTrunc_comp_neg_of_parity {g : R2 → ℝ} {ε : ℝ} (h : ∀ y, g (-y) = ε * g y) (k : ℕ) :
    ∀ y, Analysis.taylorTrunc k g (-y) = ε * Analysis.taylorTrunc k g y := by
  intro y
  unfold Analysis.taylorTrunc
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have key : Analysis.mixedPartial j (i - j) g 0 =
      (-1) ^ i * ε * Analysis.mixedPartial j (i - j) g 0 := by
    have := iteratedPartialDeriv_comp_neg_of_parity h (List.replicate j (0 : Fin 2) ++
        List.replicate (i - j) 1) 0
    rw [neg_zero] at this
    simpa [Analysis.mixedPartial, Nat.add_sub_cancel' hji] using this
  have key2 : (-1 : ℝ) ^ i * Analysis.mixedPartial j (i - j) g 0 =
      ε * Analysis.mixedPartial j (i - j) g 0 := by
    have h1 : ((-1 : ℝ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc (-1 : ℝ) ^ i * Analysis.mixedPartial j (i - j) g 0
        = (-1) ^ i * ((-1) ^ i * ε * Analysis.mixedPartial j (i - j) g 0) := by rw [← key]
      _ = ((-1) ^ i) ^ 2 * (ε * Analysis.mixedPartial j (i - j) g 0) := by ring
      _ = ε * Analysis.mixedPartial j (i - j) g 0 := by rw [h1, one_mul]
  have hpow : ((-y) 0) ^ j * ((-y) 1) ^ (i - j) = (-1) ^ i * ((y 0) ^ j * (y 1) ^ (i - j)) := by
    rw [PiLp.neg_apply, PiLp.neg_apply, neg_pow, neg_pow (y 1)]
    calc (-1) ^ j * y 0 ^ j * ((-1) ^ (i - j) * y 1 ^ (i - j))
        = ((-1) ^ j * (-1) ^ (i - j)) * (y 0 ^ j * y 1 ^ (i - j)) := by ring
      _ = (-1) ^ i * (y 0 ^ j * y 1 ^ (i - j)) := by rw [← pow_add, Nat.add_sub_cancel' hji]
  rw [hpow]
  calc (-1) ^ i * (y 0 ^ j * y 1 ^ (i - j)) / (↑j.factorial * ↑(i - j).factorial) *
        Analysis.mixedPartial j (i - j) g 0
      = (y 0 ^ j * y 1 ^ (i - j)) / (↑j.factorial * ↑(i - j).factorial) *
        ((-1) ^ i * Analysis.mixedPartial j (i - j) g 0) := by ring
    _ = _ := by rw [key2]; ring

/-- For an odd phase, `parT` preserves the conjugate parity `a(-y) = ε conj (a y)`. -/
private theorem pieces_parity_env_auxParT {N : ℝ} {φl : R2 → ℝ} (hφ : ∀ y, φl (-y) = (-1) * φl y)
    {a : R2 → ℂ} {ε : ℝ} (ha : ∀ y, a (-y) = (ε : ℂ) * (starRingEnd ℂ) (a y)) :
    ∀ y, parT N φl a (-y) = (ε : ℂ) * (starRingEnd ℂ) (parT N φl a y) := by
  intro y
  have hp : ∀ i y, pd i φl (-y) = 1 * pd i φl y := fun i y ↦ by
    rw [(pd_comp_neg_of_parity hφ i).1 y]; ring
  have hlap : lap φl (-y) = (-1) * lap φl y := by
    unfold lap
    rw [(pd_comp_neg_of_parity (hp 0) 0).1 y, (pd_comp_neg_of_parity (hp 1) 1).1 y]
    ring
  have hpa : ∀ i y, pdC i a (-y) = ((-ε : ℝ) : ℂ) * (starRingEnd ℂ) (pdC i a y) :=
    fun i ↦ pieces_parity_env_auxC ha i
  have hlapC : lapC a (-y) = (ε : ℂ) * (starRingEnd ℂ) (lapC a y) := by
    unfold lapC
    rw [pieces_parity_env_auxC (hpa 0) 0 y, pieces_parity_env_auxC (hpa 1) 1 y]
    simp only [map_add, neg_neg]
    ring
  unfold parT
  rw [hlapC, hpa 0 y, hpa 1 y, hp 0 y, hp 1 y, hlap, ha y]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

/-- For an odd phase and `g(-y) = ε g(y)`, every amplitude `parA k` satisfies
`a(-y) = ε conj (a y)`. -/
private theorem pieces_parity_env_auxParA {N : ℝ} {φl : R2 → ℝ} (hφ : ∀ y, φl (-y) = (-1) * φl y)
    {g : R2 → ℝ} {ε : ℝ} (hg : ∀ y, g (-y) = ε * g y) :
    ∀ (k : ℕ) (y : R2), parA N φl g k (-y) = (ε : ℂ) * (starRingEnd ℂ) (parA N φl g k y) := by
  have hgs : ∀ y, gradSq φl (-y) = gradSq φl y := fun y ↦ by
    unfold gradSq
    rw [(pd_comp_neg_of_parity hφ 0).1 y, (pd_comp_neg_of_parity hφ 1).1 y]
    ring
  intro k
  induction k with
  | zero =>
      intro y
      simp only [parA]
      rw [hgs, hg y]
      simp only [map_neg, map_div₀, Complex.conj_ofReal]
      push_cast
      ring
  | succ k ih =>
      intro y
      simp only [parA]
      rw [hgs, pieces_parity_env_auxParT hφ ih y]
      simp only [map_div₀, Complex.conj_ofReal]
      ring

/-- For an odd phase and `g(-y) = ε g(y)`, the truncated amplitude `parAK` has conjugate parity `ε`
and the complex envelope of the local velocity `uMenvC` has conjugate parity `-ε`. -/
private theorem pieces_parity_env_auxW {N : ℝ} {φl : R2 → ℝ} (hφ : ∀ y, φl (-y) = (-1) * φl y)
    {g : R2 → ℝ} {ε : ℝ} (hg : ∀ y, g (-y) = ε * g y) (M : ℕ) :
    (∀ y, parAK N φl g M (-y) = (ε : ℂ) * (starRingEnd ℂ) (parAK N φl g M y)) ∧
      ∀ (i : Fin 2) (y : R2),
        uMenvC M N φl g i (-y) = ((-ε : ℝ) : ℂ) * (starRingEnd ℂ) (uMenvC M N φl g i y) := by
  have hA : ∀ y, parAK N φl g M (-y) = (ε : ℂ) * (starRingEnd ℂ) (parAK N φl g M y) := by
    intro y
    unfold parAK
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ pieces_parity_env_auxParA hφ hg k y
  refine ⟨hA, fun i y ↦ ?_⟩
  unfold uMenvC
  rw [pieces_parity_env_auxC hA i y, hA y, (pd_comp_neg_of_parity hφ i).1 y]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- For an odd phase and `g(-y) = ε g(y)`, the first entry of `uMpacket` has parity `ε` and the
second `-ε`. -/
private theorem pieces_parity_env_auxPacket {N : ℝ} {φl : R2 → ℝ} (hφ : ∀ y, φl (-y) = (-1) * φl y)
    {g : R2 → ℝ} {ε : ℝ} (hg : ∀ y, g (-y) = ε * g y) (M : ℕ) (m : Fin 2) (y : R2) :
    (uMpacket M N φl g m (-y)).1 = ε * (uMpacket M N φl g m y).1 ∧
      (uMpacket M N φl g m (-y)).2 = (-ε) * (uMpacket M N φl g m y).2 := by
  have hW := (pieces_parity_env_auxW hφ hg M (N := N)).2
  unfold uMpacket
  fin_cases m
  · simp only [Fin.zero_eta, Fin.isValue, ite_true]
    rw [hW 1 y]
    simp [Complex.mul_re, Complex.mul_im]
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false]
    rw [hW 0 y]
    simp [Complex.mul_re, Complex.mul_im]

/-- `omToTrig` flips the sign of the parity pattern `g l s t (-y) = σ (-1) ^ s g l s t y`. -/
theorem omToTrig_parity {P : Analysis.Pres} {t σ : ℝ}
    (h : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (P).g l sl t y)) :
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), (omToTrig P).g l sl t (-y) =
      (-σ) * (-1) ^ (sl : ℕ) * (omToTrig P).g l sl t y) := by
  intro l s y
  fin_cases s
  · change -P.g l 1 t (-y) = -σ * (-1) ^ ((0 : Fin 2) : ℕ) * -P.g l 1 t y
    rw [h l 1 y]
    simp
  · change P.g l 0 t (-y) = -σ * (-1) ^ ((1 : Fin 2) : ℕ) * P.g l 0 t y
    rw [h l 0 y]
    simp

/-- `trigToOm` flips the sign of the parity pattern. -/
theorem trigToOm_parity {Q : Analysis.Pres} {t σ : ℝ}
    (h : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Q).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (Q).g l sl t y)) :
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), (trigToOm Q).g l sl t (-y) =
      (-σ) * (-1) ^ (sl : ℕ) * (trigToOm Q).g l sl t y) := by
  intro l s y
  fin_cases s
  · change Q.g l 1 t (-y) = -σ * (-1) ^ ((0 : Fin 2) : ℕ) * Q.g l 1 t y
    rw [h l 1 y]
    simp
  · change -Q.g l 0 t (-y) = -σ * (-1) ^ ((1 : Fin 2) : ℕ) * -Q.g l 0 t y
    rw [h l 0 y]
    simp

/-- `presGradCoeff i` flips the sign of the parity pattern. -/
theorem presGradCoeff_parity {P : Analysis.Pres} {t σ : ℝ}
    (h : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (P).g l sl t y)) (i : Fin 2) :
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), (presGradCoeff i P).g l sl t (-y) =
      (-σ) * (-1) ^ (sl : ℕ) * (presGradCoeff i P).g l sl t y) := by
  intro l s y
  change pd i (P.g l s t) (-y) = -σ * (-1) ^ (s : ℕ) * pd i (P.g l s t) y
  rw [(pd_comp_neg_of_parity (ε := σ * (-1) ^ (s : ℕ)) (fun y ↦ by rw [h l s y]) i).1 y]
  ring

/-- For an odd phase, `presGrad X N i` flips the sign of the parity pattern. -/
theorem presGrad_parity {X : ℝ → R2 → ℝ} {N t σ : ℝ} (hX : Analysis.IsOdd (X t))
    {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (P).g l sl t y)) (i : Fin 2) :
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), (presGrad X N i P).g l sl t (-y) =
      (-σ) * (-1) ^ (sl : ℕ) * (presGrad X N i P).g l sl t y) := by
  have hX' : ∀ y, X t (-y) = (-1) * X t y := fun y ↦ by rw [hX y]; ring
  have hdX : ∀ y, pd i (X t) (-y) = pd i (X t) y := fun y ↦ by
    rw [(pd_comp_neg_of_parity hX' i).1 y]; ring
  have hd : ∀ (l : ℕ) (sl : Fin 2) (y : R2), pd i (P.g l sl t) (-y) =
      -σ * (-1) ^ (sl : ℕ) * pd i (P.g l sl t) y := by
    intro l s y
    rw [(pd_comp_neg_of_parity (ε := σ * (-1) ^ (s : ℕ)) (fun y ↦ by rw [h l s y]) i).1 y]
    ring
  intro l s y
  fin_cases s
  · change pd i (P.g l 0 t) (-y) - P.g l 1 t (-y) * (N * l * pd i (X t) (-y)) =
      -σ * (-1) ^ ((0 : Fin 2) : ℕ) * (pd i (P.g l 0 t) y - P.g l 1 t y * (N * l * pd i (X t) y))
    rw [hd l 0 y, h l 1 y, hdX y]
    simp
    ring
  · change pd i (P.g l 1 t) (-y) + P.g l 0 t (-y) * (N * l * pd i (X t) (-y)) =
      -σ * (-1) ^ ((1 : Fin 2) : ℕ) * (pd i (P.g l 1 t) y + P.g l 0 t y * (N * l * pd i (X t) y))
    rw [hd l 1 y, h l 0 y, hdX y]
    simp
    ring

/-- Multiplying by a function of parity `τ` multiplies the sign of the parity pattern by `τ`. -/
theorem pres_smulFun_parity {a : ℝ → R2 → ℝ} {t τ : ℝ} (ha : ∀ y, a t (-y) = τ * a t y)
    {P : Analysis.Pres} {σ : ℝ}
    (h : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (P).g l sl t y)) :
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Analysis.Pres.smulFun a P).g l sl t (-y) =
      (τ * σ) * (-1) ^ (sl : ℕ) * (Analysis.Pres.smulFun a P).g l sl t y) := by
  intro l s y
  change a t (-y) * P.g l s t (-y) = τ * σ * (-1) ^ (s : ℕ) * (a t y * P.g l s t y)
  rw [ha y, h l s y]
  ring

/-- `Ppos` keeps the parity pattern. -/
theorem pres_Ppos_parity {P : Analysis.Pres} {t σ : ℝ}
    (h : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (P).g l sl t y)) :
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Analysis.Pres.Ppos P).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (Analysis.Pres.Ppos P).g l sl t y) := by
  intro l s y
  change (if l = 0 then (0 : ℝ) else P.g l s t (-y)) =
      σ * (-1) ^ (s : ℕ) * (if l = 0 then (0 : ℝ) else P.g l s t y)
  split_ifs
  · ring
  · exact h l s y

/-- Negation keeps the parity pattern. -/
theorem pres_neg_parity {P : Analysis.Pres} {t σ : ℝ}
    (h : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (P).g l sl t y)) :
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Analysis.Pres.neg P).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (Analysis.Pres.neg P).g l sl t y) := by
  intro l s y
  change -P.g l s t (-y) = σ * (-1) ^ (s : ℕ) * -P.g l s t y
  rw [h l s y]
  ring

/-- The truncated coefficients `coef` keep the parity pattern of `g`. -/
theorem pres_coef_parity {P : Analysis.Pres} {t σ : ℝ}
    (h : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (P).g l sl t y)) :
    ∀ (l : ℕ) (sl : Fin 2) (y : R2), P.coef l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * P.coef l sl t y := by
  intro l s y
  unfold Analysis.Pres.coef
  split_ifs
  · exact h l s y
  · ring

/-- A sum of two presentations with parity pattern `σ` has parity pattern `σ`. -/
theorem pres_add_parity {P Q : Analysis.Pres} {t σ : ℝ}
    (hP : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (P).g l sl t y))
    (hQ : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Q).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (Q).g l sl t y)) :
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Analysis.Pres.add P Q).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (Analysis.Pres.add P Q).g l sl t y) := by
  intro l s y
  change P.coef l s t (-y) + Q.coef l s t (-y) =
      σ * (-1) ^ (s : ℕ) * (P.coef l s t y + Q.coef l s t y)
  rw [pres_coef_parity hP l s y, pres_coef_parity hQ l s y]
  ring

/-- The zero presentation has every parity pattern. -/
theorem pres_zero_parity (t σ : ℝ) :
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Analysis.Pres.zero).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (Analysis.Pres.zero).g l sl t y) := by
  intro l s y
  change (0 : ℝ) = σ * (-1) ^ (s : ℕ) * 0
  ring

/-- A finite sum of presentations with parity pattern `1` in both temperature and vorticity has
parity pattern `1`. -/
theorem pres2_sum_parity {F : ℕ → Pres2} {t : ℝ}
    (h : ∀ i, (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((F i).th).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * ((F i).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((F i).om).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * ((F i).om).g l sl t y)) :
    ∀ n, (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Pres2.sum F n).th).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * ((Pres2.sum F n).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Pres2.sum F n).om).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * ((Pres2.sum F n).om).g l sl t y)
  | 0 => ⟨pres_zero_parity t 1, pres_zero_parity t 1⟩
  | n + 1 => ⟨pres_add_parity (pres2_sum_parity h n).1 (h n).1,
      pres_add_parity (pres2_sum_parity h n).2 (h n).2⟩

/-- The product of presentations with patterns `σ₁` and `σ₂` has pattern `-(σ₁ σ₂)`. -/
private theorem pieces_parity_env_auxMul {P Q : Analysis.Pres} {t σ₁ σ₂ : ℝ}
    (hP : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P).g l sl t (-y) =
      σ₁ * (-1) ^ (sl : ℕ) * (P).g l sl t y))
    (hQ : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Q).g l sl t (-y) =
      σ₂ * (-1) ^ (sl : ℕ) * (Q).g l sl t y)) :
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Analysis.Pres.mul P Q).g l sl t (-y) =
      (-(σ₁ * σ₂)) * (-1) ^ (sl : ℕ) * (Analysis.Pres.mul P Q).g l sl t y) := by
  have hP0 : ∀ l' y, P.g l' 0 t (-y) = σ₁ * P.g l' 0 t y := fun l' y ↦ by rw [hP l' 0 y]; simp
  have hP1 : ∀ l' y, P.g l' 1 t (-y) = -σ₁ * P.g l' 1 t y := fun l' y ↦ by rw [hP l' 1 y]; simp
  have hQ0 : ∀ l' y, Q.g l' 0 t (-y) = σ₂ * Q.g l' 0 t y := fun l' y ↦ by rw [hQ l' 0 y]; simp
  have hQ1 : ∀ l' y, Q.g l' 1 t (-y) = -σ₂ * Q.g l' 1 t y := fun l' y ↦ by rw [hQ l' 1 y]; simp
  intro l s y
  fin_cases s
  · simp only [Analysis.Pres.mul, Fin.zero_eta, Fin.isValue, ite_true, pow_zero, mul_one]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
    rw [hP0, hP1, hQ0, hQ1]
    split_ifs <;> ring
  · simp only [Analysis.Pres.mul, Fin.mk_one, Fin.isValue, one_ne_zero, ite_false, pow_one]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
    rw [hP0, hP1, hQ0, hQ1]
    split_ifs <;> ring

/-- The dot product of vector presentations with patterns `σ₁` and `σ₂` has pattern `-(σ₁ σ₂)`. -/
theorem pres_dot_parity {U V : Fin 2 → Analysis.Pres} {t σ₁ σ₂ : ℝ}
    (hU : ∀ m, (∀ (l : ℕ) (sl : Fin 2) (y : R2), (U m).g l sl t (-y) =
      σ₁ * (-1) ^ (sl : ℕ) * (U m).g l sl t y))
      (hV : ∀ m, (∀ (l : ℕ) (sl : Fin 2) (y : R2), (V m).g l sl t (-y) =
        σ₂ * (-1) ^ (sl : ℕ) * (V m).g l sl t y)) :
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Analysis.Pres.dot U V).g l sl t (-y) =
      (-(σ₁ * σ₂)) * (-1) ^ (sl : ℕ) * (Analysis.Pres.dot U V).g l sl t y) :=
  pres_add_parity (pieces_parity_env_auxMul (hU 0) (hV 0))
    (pieces_parity_env_auxMul (hU 1) (hV 1))

/-- For an odd phase, the local velocity `uMpres` keeps the parity pattern of the presentation. -/
theorem uMpres_parity {X : ℝ → R2 → ℝ} {N t σ : ℝ} (M : ℕ) (hX : Analysis.IsOdd (X t))
    {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (P).g l sl t y)) (m : Fin 2) :
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), (uMpres M X N P m).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (uMpres M X N P m).g l sl t y) := by
  intro l s y
  have hφ : ∀ y, (fun y ↦ (l : ℝ) * X t y) (-y) = (-1) * (fun y ↦ (l : ℝ) * X t y) y := fun y ↦ by
    change (l : ℝ) * X t (-y) = -1 * ((l : ℝ) * X t y)
    rw [hX y]
    ring
  have hk := fun q : Fin 2 ↦
    pieces_parity_env_auxPacket (N := N) (φl := fun y ↦ (l : ℝ) * X t y) hφ
      (g := P.g l q t) (ε := σ * (-1) ^ (q : ℕ)) (fun y ↦ h l q y) M m y
  change (∑ q : Fin 2, requad q (uMpacket M N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) m (-y)).1
      (uMpacket M N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) m (-y)).2 s) =
    σ * (-1) ^ (s : ℕ) * ∑ q : Fin 2,
      requad q (uMpacket M N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) m y).1
      (uMpacket M N (fun y ↦ (l : ℝ) * X t y) (P.g l q t) m y).2 s
  rw [Fin.sum_univ_two, Fin.sum_univ_two, (hk 0).1, (hk 0).2, (hk 1).1, (hk 1).2]
  fin_cases s <;> simp [requad] <;> ring

/-- The frozen velocity `uFrPres` keeps the parity pattern of the presentation. -/
theorem uFrPres_parity {ξ : ℝ → R2} {t σ : ℝ} {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (P).g l sl t y))
    (m : Fin 2) : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (uFrPres ξ P m).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (uFrPres ξ P m).g l sl t y) := by
  intro l s y
  change (∑ q : Fin 2, requad q
      (P.g l q t (-y) * perp ((l : ℝ) • ξ t) m / ‖(l : ℝ) • ξ t‖ ^ 2) 0 s) =
    σ * (-1) ^ (s : ℕ) * ∑ q : Fin 2,
      requad q (P.g l q t y * perp ((l : ℝ) • ξ t) m / ‖(l : ℝ) • ξ t‖ ^ 2) 0 s
  rw [Fin.sum_univ_two, Fin.sum_univ_two, h l 0 y, h l 1 y]
  fin_cases s <;> simp [requad] <;> ring

/-- Rewriting the sign of a parity pattern along an equality `σ = σ'`. -/
theorem parity_congr {Q : Analysis.Pres} {t σ σ' : ℝ}
    (h : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Q).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * (Q).g l sl t y)) (hσ : σ = σ') :
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Q).g l sl t (-y) =
      σ' * (-1) ^ (sl : ℕ) * (Q).g l sl t y) := by
  grind

/-- For an odd phase, the curvature torque `FtOm_torqueCurv` has the parity pattern `-σ` when the
temperature of piece `j` has pattern `σ`. -/
private theorem pieces_parity_env_auxTqC {R : RecipeKin κ M B} {N t σ : ℝ}
    (hX : Analysis.IsOdd (R.X t))
    {Z : ℕ → Pres2} {j : ℕ} (h : (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Z j).th).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * ((Z j).th).g l sl t y)) :
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Def46.FtOm_torqueCurv R N Z j).g l sl t (-y) =
      (-σ) * (-1) ^ (sl : ℕ) * (Def46.FtOm_torqueCurv R N Z j).g l sl t y) := by
  have hX' : ∀ y, R.X t (-y) = (-1) * R.X t y := fun y ↦ by rw [hX y]; ring
  intro l s y
  have hdX : pd 0 (R.X t) (-y) = pd 0 (R.X t) y := by
    rw [(pd_comp_neg_of_parity hX' 0).1 y]; ring
  change (∑ q : Fin 2, requad q 0
      (-(κ * ((Z j).th.g l q t (-y) * (N * l * (pd 0 (R.X t) (-y) - pd 0 (R.X t) 0))))) s) =
    -σ * (-1) ^ (s : ℕ) * ∑ q : Fin 2, requad q 0
      (-(κ * ((Z j).th.g l q t y * (N * l * (pd 0 (R.X t) y - pd 0 (R.X t) 0))))) s
  rw [Fin.sum_univ_two, Fin.sum_univ_two, h l 0 y, h l 1 y, hdX]
  fin_cases s <;> simp [requad] <;> ring

/-- The envelope torque `FtOm_torqueEnv` has the parity pattern `-σ` when the temperature of piece
`j` has pattern `σ`. -/
private theorem pieces_parity_env_auxTqE {R : RecipeKin κ M B} {N t σ : ℝ}
    {Z : ℕ → Pres2} {j : ℕ} (h : (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Z j).th).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * ((Z j).th).g l sl t y)) :
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Def46.FtOm_torqueEnv R N Z j).g l sl t (-y) =
      (-σ) * (-1) ^ (sl : ℕ) * (Def46.FtOm_torqueEnv R N Z j).g l sl t y) := by
  intro l s y
  have hd : ∀ q : Fin 2, pd 0 ((Z j).th.g l q t) (-y) =
      -σ * (-1) ^ (q : ℕ) * pd 0 ((Z j).th.g l q t) y := by
    intro q
    rw [(pd_comp_neg_of_parity (ε := σ * (-1) ^ (q : ℕ)) (fun y ↦ by rw [h l q y]) 0).1 y]
    ring
  change (∑ q : Fin 2, requad q (-(κ * pd 0 ((Z j).th.g l q t) (-y))) 0 s) =
    -σ * (-1) ^ (s : ℕ) * ∑ q : Fin 2, requad q (-(κ * pd 0 ((Z j).th.g l q t) y)) 0 s
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hd 0, hd 1]
  fin_cases s <;> simp [requad] <;> ring

/-- Evolution by `solOp` keeps the parity pattern, since the linear flow commutes with `x ↦ -x`. -/
private theorem pieces_parity_env_auxSol (R : RecipeKin κ M B) (N s : ℝ) {P : Pres2} {σ : ℝ}
    (hth : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P.th).g l sl s (-y) =
      σ * (-1) ^ (sl : ℕ) * (P.th).g l sl s y))
      (hom : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P.om).g l sl s (-y) =
        σ * (-1) ^ (sl : ℕ) * (P.om).g l sl s y)) (t : ℝ) :
    ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((solOp R N s P).th).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * ((solOp R N s P).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((solOp R N s P).om).g l sl t (-y) =
        σ * (-1) ^ (sl : ℕ) * ((solOp R N s P).om).g l sl t y)) := by
  have hb : ∀ y, R.backLabel t s (-y) = -R.backLabel t s y := fun y ↦ by
    change R.Phi s t (-y) = -R.Phi s t y
    exact map_neg _ _
  have key : ∀ (l : ℕ) (q : Fin 2) (y : R2),
      (P.th.coef l q s (R.backLabel t s (-y))) • e 0 +
          (P.om.coef l q s (R.backLabel t s (-y)) / (B.nu κ N * l)) • e 1 =
        (σ * (-1) ^ (q : ℕ)) • ((P.th.coef l q s (R.backLabel t s y)) • e 0 +
          (P.om.coef l q s (R.backLabel t s y) / (B.nu κ N * l)) • e 1) := by
    intro l q y
    rw [hb, pres_coef_parity hth l q _, pres_coef_parity hom l q _, smul_add,
      smul_smul, smul_smul, mul_div_assoc]
  constructor
  · intro l q y
    simp only [solOp, solOpPair]
    rw [key l q y, ContinuousLinearMap.map_smul, PiLp.smul_apply, smul_eq_mul]
  · intro l q y
    simp only [solOp, solOpPair]
    rw [key l q y, ContinuousLinearMap.map_smul, PiLp.smul_apply, smul_eq_mul]
    ring

/-- A Duhamel piece of a source with parity pattern `σ` on the whole stage has parity pattern
`σ`. -/
private theorem pieces_parity_env_auxDuh (R : RecipeKin κ M B) (N : ℝ) {H : Pres2} {σ : ℝ}
    (h : ∀ s ∈ Icc B.tIn B.τ,
      ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((H).th).g l sl s (-y) =
        σ * (-1) ^ (sl : ℕ) * ((H).th).g l sl s y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((H).om).g l sl s (-y) =
        σ * (-1) ^ (sl : ℕ) * ((H).om).g l sl s y)))
    {t : ℝ} (ht : t ∈ Icc B.tIn B.τ) :
    ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((duhamel R N H).th).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * ((duhamel R N H).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((duhamel R N H).om).g l sl t (-y) =
        σ * (-1) ^ (sl : ℕ) * ((duhamel R N H).om).g l sl t y)) := by
  have hsub : ∀ s ∈ uIcc B.tIn t, s ∈ Icc B.tIn B.τ := fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  constructor
  · intro l q y
    change (∫ s in B.tIn..t, (solOp R N s H).th.g l q t (-y)) =
      σ * (-1) ^ (q : ℕ) * ∫ s in B.tIn..t, (solOp R N s H).th.g l q t y
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    exact (pieces_parity_env_auxSol R N s (h s (hsub s hs)).1 (h s (hsub s hs)).2 t).1 l q y
  · intro l q y
    change (∫ s in B.tIn..t, (solOp R N s H).om.g l q t (-y)) =
      σ * (-1) ^ (q : ℕ) * ∫ s in B.tIn..t, (solOp R N s H).om.g l q t y
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    exact (pieces_parity_env_auxSol R N s (h s (hsub s hs)).1 (h s (hsub s hs)).2 t).2 l q y

/-- Multiplying by a function of time keeps the parity pattern. -/
theorem pres2_smulTime_parity (w : ℝ → ℝ) {P : Pres2} {t σ : ℝ}
    (h : ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((P).th).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * ((P).th).g l sl t y) ∧
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((P).om).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * ((P).om).g l sl t y))) :
    ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Pres2.smulTime w P).th).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * ((Pres2.smulTime w P).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Pres2.smulTime w P).om).g l sl t (-y) =
        σ * (-1) ^ (sl : ℕ) * ((Pres2.smulTime w P).om).g l sl t y)) := by
  constructor
  · intro l s y
    change w t * P.th.g l s t (-y) = σ * (-1) ^ (s : ℕ) * (w t * P.th.g l s t y)
    rw [h.1 l s y]
    ring
  · intro l s y
    change w t * P.om.g l s t (-y) = σ * (-1) ^ (s : ℕ) * (w t * P.om.g l s t y)
    rw [h.2 l s y]
    ring

/-- Negation of a `Pres2` keeps the parity pattern. -/
theorem pres2_neg_parity {P : Pres2} {t σ : ℝ}
    (h : ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((P).th).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * ((P).th).g l sl t y) ∧
    (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((P).om).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * ((P).om).g l sl t y))) :
    ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Pres2.neg P).th).g l sl t (-y) =
      σ * (-1) ^ (sl : ℕ) * ((Pres2.neg P).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Pres2.neg P).om).g l sl t (-y) =
        σ * (-1) ^ (sl : ℕ) * ((Pres2.neg P).om).g l sl t y)) :=
  ⟨pres_neg_parity h.1, pres_neg_parity h.2⟩

/-- For an even seed profile `f`, the seed mode has parity pattern `1`. -/
theorem seedMode_parity {Pr : Profiles} (hf : Analysis.IsEven Pr.f)
    (p : LayerParams) (t : ℝ) :
    ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((seedMode Pr p).th).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * ((seedMode Pr p).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((seedMode Pr p).om).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * ((seedMode Pr p).om).g l sl t y)) := by
  constructor
  · intro l s y
    change (if l = 1 ∧ s = 0 then -(p.thetaSeed * Pr.f (p.ell⁻¹ • -y)) else 0) =
      1 * (-1) ^ (s : ℕ) * (if l = 1 ∧ s = 0 then -(p.thetaSeed * Pr.f (p.ell⁻¹ • y)) else 0)
    split_ifs with hc
    · obtain ⟨-, rfl⟩ := hc
      rw [smul_neg, hf]
      simp
    · ring
  · exact pres_zero_parity t 1

/-- For a well formed background, the Taylor polynomials have the parities of an odd temperature and
velocity and an even vorticity: `∂ᵢ jet_k Th` is even, `jet_k U` odd and `∂ᵢ jet_k Om` odd. -/
theorem background_jet_parity (hwf : B.WellFormed) {t : ℝ} (ht : t ∈ Icc B.tIn B.τ) :
    (∀ (k : ℕ) (i : Fin 2) (y : R2), pd i (B.PMTh k t) (-y) = pd i (B.PMTh k t) y) ∧
    (∀ (k : ℕ) (i : Fin 2) (y : R2), B.PMU k t (-y) i = -(B.PMU k t y i)) ∧
    (∀ (k : ℕ) (i : Fin 2) (y : R2), pd i (B.PMOm k t) (-y) = -(pd i (B.PMOm k t) y)) := by
  have hTh : ∀ y, B.Th t (-y) = (-1) * B.Th t y := fun y ↦ by rw [hwf.oddTh t ht y]; ring
  have hU : ∀ (i : Fin 2) (y : R2), B.U t (-y) i = (-1) * B.U t y i := by
    intro i y
    rw [hwf.oddU t ht y, PiLp.neg_apply]
    ring
  have hOm : ∀ y, B.Om t (-y) = 1 * B.Om t y := by
    intro y
    rw [hwf.Om_eq t ht (-y), hwf.Om_eq t ht y]
    unfold curl2
    rw [(pd_comp_neg_of_parity (f := fun y ↦ B.U t y 1) (hU 1) 0).1 y,
      (pd_comp_neg_of_parity (f := fun y ↦ B.U t y 0) (hU 0) 1).1 y]
    ring
  refine ⟨fun k i y ↦ ?_, fun k i y ↦ ?_, fun k i y ↦ ?_⟩
  · unfold Background.PMTh
    rw [(pd_comp_neg_of_parity (taylorTrunc_comp_neg_of_parity hTh k) i).1 y]
    ring
  · have h0 := taylorTrunc_comp_neg_of_parity (g := fun y ↦ B.U t y 0) (hU 0) k y
    have h1 := taylorTrunc_comp_neg_of_parity (g := fun y ↦ B.U t y 1) (hU 1) k y
    fin_cases i <;> simp [Background.PMU, Analysis.taylorTruncVec, h0, h1]
  · unfold Background.PMOm
    rw [(pd_comp_neg_of_parity (taylorTrunc_comp_neg_of_parity hOm k) i).1 y]
    ring

/-- For an odd phase, if all pieces have parity pattern `1`, the error `Def46.Ft` passed on by piece
`j` has parity pattern `1`. -/
private theorem pieces_parity_env_auxFt (R : RecipeKin κ M B) (N : ℝ) (hwf : B.WellFormed) {t : ℝ}
    (ht : t ∈ Icc B.tIn B.τ) (hX : Analysis.IsOdd (R.X t)) {Z : ℕ → Pres2}
    (hZ : ∀ i, ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Z i).th).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * ((Z i).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Z i).om).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * ((Z i).om).g l sl t y))) (j : ℕ) :
    ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Def46.Ft R N Z j).th).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * ((Def46.Ft R N Z j).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Def46.Ft R N Z j).om).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * ((Def46.Ft R N Z j).om).g l sl t y)) := by
  obtain ⟨hPMTh, hPMU, hPMOm⟩ := background_jet_parity hwf ht
  have hS :
      ∀ n, ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Def46.sumTo Z n).th).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * ((Def46.sumTo Z n).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Def46.sumTo Z n).om).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * ((Def46.sumTo Z n).om).g l sl t y)) :=
    fun n ↦ pres2_sum_parity (F := fun i ↦ Z (i + 1)) (fun i ↦ hZ (i + 1)) n
  have hUMj : ∀ m, (∀ (l : ℕ) (sl : Fin 2) (y : R2), (uMpres M R.X N (Z j).om m).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (uMpres M R.X N (Z j).om m).g l sl t y) :=
    fun m ↦ uMpres_parity M hX (hZ j).2 m
  have hUMs : ∀ m, (∀ (l : ℕ) (sl : Fin 2) (y : R2),
      (uMpres M R.X N (Def46.sumTo Z (j - 1)).om m).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (uMpres M R.X N (Def46.sumTo Z (j - 1)).om m).g l sl t y) :=
    fun m ↦ uMpres_parity M hX (hS (j - 1)).2 m
  have hq : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Def46.quadTh R N Z j).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (Def46.quadTh R N Z j).g l sl t y) :=
    parity_congr (pres_add_parity
      (pres_dot_parity hUMj (fun m ↦ presGrad_parity (N := N) hX (hS j).1 m))
      (pres_dot_parity hUMs (fun m ↦ presGrad_parity (N := N) hX (hZ j).1 m)))
      (by norm_num)
  have hT1 : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Def46.FtTh_quad R N Z j).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (Def46.FtTh_quad R N Z j).g l sl t y) := pres_Ppos_parity hq
  have hT2 : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Def46.FtTh_taylor R N Z j).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (Def46.FtTh_taylor R N Z j).g l sl t y) :=
    parity_congr (pres_add_parity
      (pres_smulFun_parity (a := fun t x ↦ pd 0 (B.PMTh M t) x - pd 0 (B.PMTh 1 t) x)
        (τ := 1)
        (fun y ↦ by grind) (hUMj 0))
      (pres_smulFun_parity (a := fun t x ↦ pd 1 (B.PMTh M t) x - pd 1 (B.PMTh 1 t) x)
        (τ := 1)
        (fun y ↦ by grind) (hUMj 1)))
      (by norm_num)
  have hT3 : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Def46.FtTh_frozen R N Z j).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (Def46.FtTh_frozen R N Z j).g l sl t y) :=
    parity_congr (pres_add_parity
      (pres_smulFun_parity (a := fun t _ ↦ B.G t 0) (τ := 1) (fun _ ↦ by ring)
        (pres_add_parity (hUMj 0)
          (pres_neg_parity (uFrPres_parity (ξ := R.xi N) (hZ j).2 0))))
      (pres_smulFun_parity (a := fun t _ ↦ B.G t 1) (τ := 1) (fun _ ↦ by ring)
        (pres_add_parity (hUMj 1)
          (pres_neg_parity (uFrPres_parity (ξ := R.xi N) (hZ j).2 1)))))
      (by norm_num)
  have hT4 : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Def46.FtTh_transport R N Z j).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (Def46.FtTh_transport R N Z j).g l sl t y) :=
    parity_congr (pres_add_parity
      (pres_smulFun_parity (a := fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0) (τ := -1)
        (fun y ↦ by grind)
        (presGradCoeff_parity (hZ j).1 0))
      (pres_smulFun_parity (a := fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1) (τ := -1)
        (fun y ↦ by grind)
        (presGradCoeff_parity (hZ j).1 1)))
      (by norm_num)
  have hTh : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Def46.FtTh R N Z j).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (Def46.FtTh R N Z j).g l sl t y) :=
    pres_add_parity
      (pres_add_parity (pres_add_parity hT1 hT2) hT3) hT4
  have hqO : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Def46.quadOm R N Z j).g l sl t (-y) =
      (-1) * (-1) ^ (sl : ℕ) * (Def46.quadOm R N Z j).g l sl t y) :=
    parity_congr (pres_add_parity
      (pres_dot_parity hUMj
        (fun m ↦ presGrad_parity (N := N) hX (omToTrig_parity (hS j).2) m))
      (pres_dot_parity hUMs
        (fun m ↦ presGrad_parity (N := N) hX (omToTrig_parity (hZ j).2) m)))
      (by norm_num)
  have hO1 : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Def46.FtOm_quad R N Z j).g l sl t (-y) =
      (-1) * (-1) ^ (sl : ℕ) * (Def46.FtOm_quad R N Z j).g l sl t y) :=
    pres_Ppos_parity hqO
  have hO2 : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Def46.FtOm_taylor R N Z j).g l sl t (-y) =
      (-1) * (-1) ^ (sl : ℕ) * (Def46.FtOm_taylor R N Z j).g l sl t y) :=
    parity_congr (pres_add_parity
      (pres_smulFun_parity (a := fun t x ↦ pd 0 (B.PMOm M t) x) (τ := -1)
        (fun y ↦ by grind) (hUMj 0))
      (pres_smulFun_parity (a := fun t x ↦ pd 1 (B.PMOm M t) x) (τ := -1)
        (fun y ↦ by grind) (hUMj 1)))
      (by norm_num)
  have hO3 : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Def46.FtOm_transport R N Z j).g l sl t (-y) =
      (-1) * (-1) ^ (sl : ℕ) * (Def46.FtOm_transport R N Z j).g l sl t y) :=
    parity_congr (pres_add_parity
      (pres_smulFun_parity (a := fun t x ↦ B.PMU M t x 0 - B.PMU 1 t x 0) (τ := -1)
        (fun y ↦ by grind)
        (presGradCoeff_parity (omToTrig_parity (hZ j).2) 0))
      (pres_smulFun_parity (a := fun t x ↦ B.PMU M t x 1 - B.PMU 1 t x 1) (τ := -1)
        (fun y ↦ by grind)
        (presGradCoeff_parity (omToTrig_parity (hZ j).2) 1)))
      (by norm_num)
  have hO4 : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Def46.FtOm_torqueCurv R N Z j).g l sl t (-y) =
      (-1) * (-1) ^ (sl : ℕ) * (Def46.FtOm_torqueCurv R N Z j).g l sl t y) :=
    pieces_parity_env_auxTqC hX (hZ j).1
  have hO5 : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Def46.FtOm_torqueEnv R N Z j).g l sl t (-y) =
      (-1) * (-1) ^ (sl : ℕ) * (Def46.FtOm_torqueEnv R N Z j).g l sl t y) :=
    pieces_parity_env_auxTqE (hZ j).1
  have hOm : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Def46.FtOmTrig R N Z j).g l sl t (-y) =
      (-1) * (-1) ^ (sl : ℕ) * (Def46.FtOmTrig R N Z j).g l sl t y) :=
    pres_add_parity (pres_add_parity (pres_add_parity
      (pres_add_parity hO1 hO2) hO3) hO4) hO5
  exact ⟨hTh, parity_congr (trigToOm_parity hOm) (by norm_num)⟩

/-- Every piece `j ≥ 1` and every passed on error `Ftilde j` lies in the parity class at every time
of the stage. Induction on the pieces from the even seed profile. -/
private theorem pieces_parity_env (Pr : Profiles) (p : LayerParams)
    (R : RecipeKin κ M B) (K : S4Const)
    (Nprev : ℝ) (hH : S4Hyp R p K) :
    ∀ j, 1 ≤ j → ∀ t ∈ Icc B.tIn B.τ,
      Pres2.InParityClass (piece Pr p R Nprev j) t ∧
      Pres2.InParityClass (Ftilde Pr p R Nprev j) t := by
  have hwf := hH.wf
  have hXodd : ∀ t ∈ Icc B.tIn B.τ, Analysis.IsOdd (R.X t) := fun t ht ↦ (hH.phaseHX t ht).odd
  have hf : Analysis.IsEven Pr.f := by
    intro x
    calc Pr.f (-x) = Pr.f (!₂[-(x 0), -(x 1)]) := by congr 1; ext i; fin_cases i <;> simp
      _ = Pr.f (!₂[-((!₂[x 0, -(x 1)] : R2) 0), (!₂[x 0, -(x 1)] : R2) 1]) := rfl
      _ = Pr.f (!₂[x 0, -(x 1)]) := Pr.hf.even1 _
      _ = Pr.f x := Pr.hf.even2 x
  have hFam : ∀ (j i : ℕ), ∀ s ∈ Icc B.tIn B.τ,
      ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((pieceFam Pr p R Nprev j i).th).g l sl s (-y) =
        1 * (-1) ^ (sl : ℕ) * ((pieceFam Pr p R Nprev j i).th).g l sl s y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((pieceFam Pr p R Nprev j i).om).g l sl s (-y) =
        1 * (-1) ^ (sl : ℕ) * ((pieceFam Pr p R Nprev j i).om).g l sl s y)) := by
    intro j
    induction j with
    | zero =>
        intro i s _
        exact ⟨pres_zero_parity s 1, pres_zero_parity s 1⟩
    | succ j ih =>
        intro i s hs
        simp only [pieceFam]
        split_ifs with h1 h2 h3
        · exact ih i s hs
        · exact pres2_smulTime_parity (ramp Pr B Nprev)
            (pieces_parity_env_auxSol R p.N B.tIn (seedMode_parity hf p B.tIn).1
              (seedMode_parity hf p B.tIn).2 s)
        · exact pieces_parity_env_auxDuh R p.N
            (fun s' hs' ↦ pres2_neg_parity
              (pieces_parity_env_auxFt R p.N hwf hs' (hXodd s' hs') (fun i ↦ ih i s' hs') j)) hs
        · exact ⟨pres_zero_parity s 1, pres_zero_parity s 1⟩
  intro j _ t ht
  have hP :
      ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((piece Pr p R Nprev j).th).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * ((piece Pr p R Nprev j).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((piece Pr p R Nprev j).om).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * ((piece Pr p R Nprev j).om).g l sl t y)) := hFam j j t ht
  have hF : ((∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Ftilde Pr p R Nprev j).th).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * ((Ftilde Pr p R Nprev j).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Ftilde Pr p R Nprev j).om).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * ((Ftilde Pr p R Nprev j).om).g l sl t y)) :=
    pieces_parity_env_auxFt R p.N hwf ht (hXodd t ht) (fun i ↦ hFam j i t ht) j
  refine ⟨fun l ↦ ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩,
    fun l ↦ ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · simpa using hP.1 l 0 y
  · simpa using hP.1 l 1 y
  · simpa using hP.2 l 0 y
  · simpa using hP.2 l 1 y
  · simpa using hF.1 l 0 y
  · simpa using hF.1 l 1 y
  · simpa using hF.2 l 0 y
  · simpa using hF.2 l 1 y

/-- For an odd phase, a presentation with parity pattern `1` has odd realised temperature and even
realised vorticity. -/
theorem realTh_odd_realOm_even {X : ℝ → R2 → ℝ} {N t : ℝ} (hX : Analysis.IsOdd (X t)) {P : Pres2}
    (hth : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P.th).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (P.th).g l sl t y))
      (hom : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P.om).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * (P.om).g l sl t y)) :
    Analysis.IsOdd (Pres2.realTh X N P t) ∧ Analysis.IsEven (Pres2.realOm X N P t) := by
  have h0 : ∀ l x, P.th.g l 0 t (-x) = P.th.g l 0 t x := fun l x ↦ by rw [hth l 0 x]; simp
  have h1 : ∀ l x, P.th.g l 1 t (-x) = -P.th.g l 1 t x := fun l x ↦ by rw [hth l 1 x]; simp
  have k0 : ∀ l x, P.om.g l 0 t (-x) = P.om.g l 0 t x := fun l x ↦ by rw [hom l 0 x]; simp
  have k1 : ∀ l x, P.om.g l 1 t (-x) = -P.om.g l 1 t x := fun l x ↦ by rw [hom l 1 x]; simp
  constructor
  · intro x
    unfold Pres2.realTh
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    fin_cases q <;>
      simp [Pres2.phase, Analysis.slotPhase, hX x, h0, h1, Real.sin_add_pi_div_two,
        Real.cos_neg, Real.sin_neg]
  · intro x
    unfold Pres2.realOm
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    fin_cases q <;>
      simp [Pres2.phase, Analysis.slotPhase, hX x, k0, k1, Real.cos_add_pi_div_two,
        Real.cos_neg, Real.sin_neg]

/-- The rotated gradient of an even function is odd. -/
theorem perpGrad_neg_of_even {ψ : R2 → ℝ} (hψ : ∀ z, ψ (-z) = 1 * ψ z) (x : R2) :
    perpGrad ψ (-x) = -perpGrad ψ x := by
  unfold perpGrad
  rw [(pd_comp_neg_of_parity hψ 1).1 x, (pd_comp_neg_of_parity hψ 0).1 x]
  module

/-- Advection by an odd field preserves the parity of the advected function. -/
private theorem pieces_parity_auxAdv {u : R2 → R2} {g : R2 → ℝ} {ε : ℝ} (hu : ∀ z, u (-z) = -u z)
    (hg : ∀ z, g (-z) = ε * g z) (x : R2) : advect u g (-x) = ε * advect u g x := by
  unfold advect
  rw [hu x, (pd_comp_neg_of_parity hg 0).1 x, (pd_comp_neg_of_parity hg 1).1 x,
      PiLp.neg_apply, PiLp.neg_apply]
  ring

/-- The Biot–Savart velocity of an even vorticity is odd. -/
theorem biotSavart_neg_of_even {ζ : R2 → ℝ} (hζ : Analysis.IsEven ζ) (x : R2) :
    biotSavart ζ (-x) = -biotSavart ζ x := by
  have hNP : ∀ z, newtonPotential ζ (-z) = 1 * newtonPotential ζ z := by
    intro z
    unfold newtonPotential
    rw [one_mul, ← integral_neg_eq_self (fun y ↦ Gfun (-z - y) * ζ y) volume]
    congr 1
    funext y
    rw [hζ y]
    unfold Gfun
    congr 2
    rw [show -z - -y = -(z - y) by abel, norm_neg]
  exact perpGrad_neg_of_even hNP x

/-- For an odd phase and an envelope of parity `(-1) ^ q`, the approximate stream function `psiK`
with slot phase `q` is even. -/
private theorem pieces_parity_auxPsi {N : ℝ} {φl : R2 → ℝ} (hφ : ∀ y, φl (-y) = (-1) * φl y)
    {g : R2 → ℝ} (K : ℕ) (q : Fin 2) (hg : ∀ y, g (-y) = (-1) ^ (q : ℕ) * g y) :
    ∀ z, psiK N φl (Analysis.slotPhase q) g K (-z) =
      1 * psiK N φl (Analysis.slotPhase q) g K z := by
  intro z
  obtain rfl | rfl : q = 0 ∨ q = 1 := by fin_cases q <;> simp
  · have hA := (pieces_parity_env_auxW (N := N) hφ hg K).1 z
    unfold psiK
    rw [hA, hφ z, one_mul]
    have he : Complex.exp (Complex.I * ((N * (-1 * φl z) + Analysis.slotPhase 0 : ℝ) : ℂ)) =
        (starRingEnd ℂ) (Complex.exp
          (Complex.I * ((N * φl z + Analysis.slotPhase 0 : ℝ) : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp [Analysis.slotPhase, Complex.conj_ofReal]
    rw [he]
    simp [← map_mul]
  · have hA := (pieces_parity_env_auxW (N := N) hφ hg K).1 z
    unfold psiK
    rw [hA, hφ z, one_mul]
    have he : Complex.exp (Complex.I * ((N * (-1 * φl z) + Analysis.slotPhase 1 : ℝ) : ℂ)) =
        -(starRingEnd ℂ) (Complex.exp
          (Complex.I * ((N * φl z + Analysis.slotPhase 1 : ℝ) : ℂ))) := by
      rw [← Complex.exp_conj]
      have h2 : (starRingEnd ℂ) (Complex.I * ((N * φl z + Analysis.slotPhase 1 : ℝ) : ℂ)) =
          Complex.I * ((N * (-1 * φl z) + Analysis.slotPhase 1 : ℝ) : ℂ) +
            (-Real.pi) * Complex.I := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Analysis.slotPhase,
            Fin.isValue, Fin.val_one,
          Nat.cast_one, one_mul]
        push_cast
        ring
      rw [h2, Complex.exp_add, Complex.exp_mul_I]
      simp [Complex.cos_neg, Complex.sin_neg]
    rw [he]
    simp [← map_mul]

/-- For an odd phase and a presentation with parity pattern `1`, the local velocity `uMfun` is
odd. -/
private theorem pieces_parity_auxU {X : ℝ → R2 → ℝ} {N t : ℝ} (K : ℕ) (hX : Analysis.IsOdd (X t))
    {P : Analysis.Pres}
    (h : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (P).g l sl t y)) (x : R2) : uMfun K X N P t (-x) =
      -uMfun K X N P t x := by
  unfold uMfun
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hφ : ∀ y, (fun y ↦ (l : ℝ) * X t y) (-y) = (-1) * (fun y ↦ (l : ℝ) * X t y) y := fun y ↦ by
    change (l : ℝ) * X t (-y) = -1 * ((l : ℝ) * X t y)
    rw [hX y]
    ring
  have hg : ∀ y, P.g l q t (-y) = (-1) ^ (q : ℕ) * P.g l q t y := fun y ↦ by rw [h l q y]; ring
  exact perpGrad_neg_of_even (pieces_parity_auxPsi (N := N)
      (φl := fun y ↦ (l : ℝ) * X t y) hφ K q hg) x

/-- For an odd phase, if all pieces have parity pattern `1`, the good forces of piece `j` are odd
for the temperature and even for the vorticity. -/
private theorem pieces_parity_auxFg (R : RecipeKin κ M B) (N : ℝ) (hwf : B.WellFormed) {t : ℝ}
    (ht : t ∈ Icc B.tIn B.τ) (hX : Analysis.IsOdd (R.X t)) {Z : ℕ → Pres2}
    (hZ : ∀ i, (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Z i).th).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * ((Z i).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Z i).om).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * ((Z i).om).g l sl t y)) (j : ℕ) :
    Analysis.IsOdd (Def46.FgTh R N Z j t) ∧ Analysis.IsEven (Def46.FgOm R N Z j t) := by
  obtain ⟨_, hPMU, _⟩ := background_jet_parity hwf ht
  have hS : ∀ n, (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Def46.sumTo Z n).th).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * ((Def46.sumTo Z n).th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((Def46.sumTo Z n).om).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * ((Def46.sumTo Z n).om).g l sl t y) :=
    fun n ↦ pres2_sum_parity (F := fun i ↦ Z (i + 1)) (fun i ↦ hZ (i + 1)) n
  have hUMj : ∀ m, (∀ (l : ℕ) (sl : Fin 2) (y : R2), (uMpres M R.X N (Z j).om m).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (uMpres M R.X N (Z j).om m).g l sl t y) :=
    fun m ↦ uMpres_parity M hX (hZ j).2 m
  have hUMs : ∀ m, (∀ (l : ℕ) (sl : Fin 2) (y : R2),
      (uMpres M R.X N (Def46.sumTo Z (j - 1)).om m).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (uMpres M R.X N (Def46.sumTo Z (j - 1)).om m).g l sl t y) :=
    fun m ↦ uMpres_parity M hX (hS (j - 1)).2 m
  have hq : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Def46.quadTh R N Z j).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (Def46.quadTh R N Z j).g l sl t y) :=
    parity_congr (pres_add_parity
      (pres_dot_parity hUMj (fun m ↦ presGrad_parity (N := N) hX (hS j).1 m))
      (pres_dot_parity hUMs (fun m ↦ presGrad_parity (N := N) hX (hZ j).1 m)))
        (by norm_num)
  have hqO : (∀ (l : ℕ) (sl : Fin 2) (y : R2), (Def46.quadOm R N Z j).g l sl t (-y) =
      (-1) * (-1) ^ (sl : ℕ) * (Def46.quadOm R N Z j).g l sl t y) :=
    parity_congr (pres_add_parity
      (pres_dot_parity hUMj (fun m ↦
        presGrad_parity (N := N) hX (omToTrig_parity (hS j).2) m))
      (pres_dot_parity hUMs (fun m ↦
        presGrad_parity (N := N) hX (omToTrig_parity (hZ j).2) m))) (by norm_num)
  have hRe : ∀ P : Pres2, (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P.th).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (P.th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P.om).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * (P.om).g l sl t y) →
      Analysis.IsOdd (Pres2.realTh R.X N P t) ∧ Analysis.IsEven (Pres2.realOm R.X N P t) :=
    fun P hP ↦ realTh_odd_realOm_even (N := N) hX hP.1 hP.2
  have hVel : ∀ P : Pres2, (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P.th).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (P.th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P.om).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * (P.om).g l sl t y) →
      ∀ z, (fun y ↦ Def46.uEx R N P t y - Def46.uMf R N P t y) (-z) =
        -(fun y ↦ Def46.uEx R N P t y - Def46.uMf R N P t y) z := by
    intro P hP z
    change biotSavart (Pres2.realOm R.X N P t) (-z) - uMfun M R.X N P.om t (-z) =
      -(biotSavart (Pres2.realOm R.X N P t) z - uMfun M R.X N P.om t z)
    rw [biotSavart_neg_of_even (hRe P hP).2 z, pieces_parity_auxU M hX hP.2 z]
    abel
  have hEx : ∀ P : Pres2, (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P.th).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (P.th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P.om).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * (P.om).g l sl t y) →
      ∀ z, Def46.uEx R N P t (-z) = -Def46.uEx R N P t z :=
    fun P hP z ↦ biotSavart_neg_of_even (hRe P hP).2 z
  have hMf : ∀ P : Pres2, (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P.th).g l sl t (-y) =
      1 * (-1) ^ (sl : ℕ) * (P.th).g l sl t y) ∧
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P.om).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * (P.om).g l sl t y) →
      ∀ z, Def46.uMf R N P t (-z) = -Def46.uMf R N P t z :=
    fun P hP z ↦ pieces_parity_auxU M hX hP.2 z
  have hodd : ∀ {g : R2 → ℝ}, Analysis.IsOdd g → ∀ z, g (-z) = (-1) * g z := fun hg z ↦ by
    rw [hg z]; ring
  have heven : ∀ {g : R2 → ℝ}, Analysis.IsEven g → ∀ z, g (-z) = 1 * g z := fun hg z ↦ by
    rw [hg z]; ring
  have hTh : ∀ z, B.Th t (-z) = (-1) * B.Th t z := fun z ↦ by rw [hwf.oddTh t ht z]; ring
  have hUo : ∀ (i : Fin 2) (y : R2), B.U t (-y) i = (-1) * B.U t y i := by
    intro i y
    rw [hwf.oddU t ht y, PiLp.neg_apply]
    ring
  have hOm : ∀ z, B.Om t (-z) = 1 * B.Om t z := by
    intro y
    rw [hwf.Om_eq t ht (-y), hwf.Om_eq t ht y]
    unfold curl2
    rw [(pd_comp_neg_of_parity (f := fun y ↦ B.U t y 1) (hUo 1) 0).1 y,
        (pd_comp_neg_of_parity (f := fun y ↦ B.U t y 0) (hUo 0) 1).1 y]
    ring
  have hPMThf : ∀ z, B.PMTh M t (-z) = (-1) * B.PMTh M t z :=
    fun z ↦ taylorTrunc_comp_neg_of_parity hTh M z
  have hPMOmf : ∀ z, B.PMOm M t (-z) = 1 * B.PMOm M t z :=
    fun z ↦ taylorTrunc_comp_neg_of_parity hOm M z
  have hPMUv : ∀ z, B.PMU M t (-z) = -B.PMU M t z := fun z ↦ by
    ext i
    rw [PiLp.neg_apply]
    exact hPMU M i z
  have hUP : ∀ z, (fun y ↦ B.U t y - B.PMU M t y) (-z) = -(fun y ↦ B.U t y - B.PMU M t y) z := by
    intro z
    change B.U t (-z) - B.PMU M t (-z) = -(B.U t z - B.PMU M t z)
    rw [hwf.oddU t ht z, hPMUv z]
    abel
  have hX' : ∀ y, R.X t (-y) = (-1) * R.X t y := hodd hX
  have hRX : ∀ z, R.RX t (-z) = -R.RX t z := by
    intro z
    have h1 : ∀ w, advect (B.PMU M t) (R.X t) (-w) = (-1) * advect (B.PMU M t) (R.X t) w :=
      fun w ↦ pieces_parity_auxAdv hPMUv hX' w
    change advect (B.PMU M t) (R.X t) (-z) -
        Analysis.taylorTrunc M (advect (B.PMU M t) (R.X t)) (-z) =
      -(advect (B.PMU M t) (R.X t) z - Analysis.taylorTrunc M (advect (B.PMU M t) (R.X t)) z)
    rw [h1 z, taylorTrunc_comp_neg_of_parity h1 M z]
    ring
  have g0 : ∀ l x, (Z j).th.g l 0 t (-x) = (Z j).th.g l 0 t x := fun l x ↦ by
    rw [(hZ j).1 l 0 x]; simp
  have g1 : ∀ l x, (Z j).th.g l 1 t (-x) = -(Z j).th.g l 1 t x := fun l x ↦ by
    rw [(hZ j).1 l 1 x]; simp
  have w0 : ∀ l x, (Z j).om.g l 0 t (-x) = (Z j).om.g l 0 t x := fun l x ↦ by
    rw [(hZ j).2 l 0 x]; simp
  have w1 : ∀ l x, (Z j).om.g l 1 t (-x) = -(Z j).om.g l 1 t x := fun l x ↦ by
    rw [(hZ j).2 l 1 x]; simp
  constructor
  · intro x
    have e1 : Def46.FgTh_quad R N Z j t (-x) = -Def46.FgTh_quad R N Z j t x := by
      change (Def46.quadTh R N Z j).g 0 1 t (-x) = -(Def46.quadTh R N Z j).g 0 1 t x
      rw [hq 0 1 x]; simp
    have e2 : Def46.FgTh_leakSelf R N Z j t (-x) = -Def46.FgTh_leakSelf R N Z j t x := by
      unfold Def46.FgTh_leakSelf
      rw [pieces_parity_auxAdv (hVel (Z j) (hZ j)) (hodd (hRe _ (hS j)).1) x]; ring
    have e3 : Def46.FgTh_leakOlder R N Z j t (-x) = -Def46.FgTh_leakOlder R N Z j t x := by
      unfold Def46.FgTh_leakOlder
      rw [pieces_parity_auxAdv (hVel _ (hS (j - 1))) (hodd (hRe _ (hZ j)).1) x]; ring
    have e4 : Def46.FgTh_brace R N Z j t (-x) = -Def46.FgTh_brace R N Z j t x := by
      unfold Def46.FgTh_brace
      rw [pieces_parity_auxAdv (hEx _ (hZ j)) hTh x,
          pieces_parity_auxAdv (hMf _ (hZ j)) hPMThf x]; ring
    have e5 : Def46.FgTh_transport R N Z j t (-x) = -Def46.FgTh_transport R N Z j t x := by
      unfold Def46.FgTh_transport
      rw [pieces_parity_auxAdv hUP (hodd (hRe _ (hZ j)).1) x]; ring
    have e6 : Def46.FgTh_RX R N Z j t (-x) = -Def46.FgTh_RX R N Z j t x := by
      unfold Def46.FgTh_RX
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      fin_cases q <;>
        simp [Pres2.phase, Analysis.slotPhase, hX x, hRX x, g0, g1,
          Real.cos_add_pi_div_two, Real.cos_neg,
          Real.sin_neg]
    unfold Def46.FgTh
    rw [e1, e2, e3, e4, e5, e6]
    ring
  · intro x
    have e1 : Def46.FgOm_quad R N Z j t (-x) = Def46.FgOm_quad R N Z j t x := by
      change (Def46.quadOm R N Z j).g 0 1 t (-x) = (Def46.quadOm R N Z j).g 0 1 t x
      rw [hqO 0 1 x]; simp
    have e2 : Def46.FgOm_leakSelf R N Z j t (-x) = Def46.FgOm_leakSelf R N Z j t x := by
      unfold Def46.FgOm_leakSelf
      rw [pieces_parity_auxAdv (hVel (Z j) (hZ j)) (heven (hRe _ (hS j)).2) x]; ring
    have e3 : Def46.FgOm_leakOlder R N Z j t (-x) = Def46.FgOm_leakOlder R N Z j t x := by
      unfold Def46.FgOm_leakOlder
      rw [pieces_parity_auxAdv (hVel _ (hS (j - 1))) (heven (hRe _ (hZ j)).2) x]; ring
    have e4 : Def46.FgOm_brace R N Z j t (-x) = Def46.FgOm_brace R N Z j t x := by
      unfold Def46.FgOm_brace
      rw [pieces_parity_auxAdv (hEx _ (hZ j)) hOm x,
          pieces_parity_auxAdv (hMf _ (hZ j)) hPMOmf x]; ring
    have e5 : Def46.FgOm_transport R N Z j t (-x) = Def46.FgOm_transport R N Z j t x := by
      unfold Def46.FgOm_transport
      rw [pieces_parity_auxAdv hUP (heven (hRe _ (hZ j)).2) x]; ring
    have e6 : Def46.FgOm_RX R N Z j t (-x) = Def46.FgOm_RX R N Z j t x := by
      unfold Def46.FgOm_RX
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      fin_cases q <;>
        simp [Pres2.phase, Analysis.slotPhase, hX x, hRX x, w0, w1,
          Real.sin_add_pi_div_two, Real.cos_neg,
          Real.sin_neg]
    unfold Def46.FgOm
    rw [e1, e2, e3, e4, e5, e6]

/-- Parity of a layer. At every time of the stage the realised temperature of each piece `j ≥ 1`
and of each passed on error is odd, the realised vorticities are even, and the good forces are odd
and even. -/
theorem layer_pieces_parity (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (K : S4Const)
    (Nprev : ℝ) (hH : S4Hyp R p K) :
    ∀ t ∈ Icc B.tIn B.τ,
      (∀ j, 1 ≤ j → Analysis.IsOdd (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ∧
        Analysis.IsEven (Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ∧
        Analysis.IsOdd (Pres2.realTh R.X p.N (Ftilde Pr p R Nprev j) t) ∧
        Analysis.IsEven (Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j) t)) ∧
      (∀ j, Analysis.IsOdd (FgoodTh Pr p R Nprev j t) ∧
        Analysis.IsEven (FgoodOm Pr p R Nprev j t)) := by
  intro t ht
  have hwf := hH.wf
  have hX : Analysis.IsOdd (R.X t) := (hH.phaseHX t ht).odd
  have toPat : ∀ P : Pres2, Pres2.InParityClass P t →
      (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P.th).g l sl t (-y) =
        1 * (-1) ^ (sl : ℕ) * (P.th).g l sl t y) ∧
        (∀ (l : ℕ) (sl : Fin 2) (y : R2), (P.om).g l sl t (-y) =
          1 * (-1) ^ (sl : ℕ) * (P.om).g l sl t y) := by
    intro P hP
    refine ⟨fun l sl y ↦ ?_, fun l sl y ↦ ?_⟩
    · fin_cases sl
      · simpa using (hP l).1 y
      · simpa using (hP l).2.1 y
    · fin_cases sl
      · simpa using (hP l).2.2.1 y
      · simpa using (hP l).2.2.2 y
  have hf : Analysis.IsEven Pr.f := by
    intro x
    calc Pr.f (-x) = Pr.f (!₂[-(x 0), -(x 1)]) := by congr 1; ext i; fin_cases i <;> simp
      _ = Pr.f (!₂[-((!₂[x 0, -(x 1)] : R2) 0), (!₂[x 0, -(x 1)] : R2) 1]) := rfl
      _ = Pr.f (!₂[x 0, -(x 1)]) := Pr.hf.even1 _
      _ = Pr.f x := Pr.hf.even2 x
  refine ⟨fun j hj ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨hP, hF⟩ := pieces_parity_env Pr p R K Nprev hH j hj t ht
    obtain ⟨a1, a2⟩ := realTh_odd_realOm_even (N := p.N) hX (toPat _ hP).1 (toPat _ hP).2
    obtain ⟨a3, a4⟩ := realTh_odd_realOm_even (N := p.N) hX (toPat _ hF).1 (toPat _ hF).2
    exact ⟨a1, a2, a3, a4⟩
  · by_cases hj : j = 0
    · subst hj
      have hIns : (∀ (l : ℕ) (sl : Fin 2) (y : R2),
          ((insertionForce Pr p R Nprev).th).g l sl t (-y) =
          1 * (-1) ^ (sl : ℕ) * ((insertionForce Pr p R Nprev).th).g l sl t y) ∧
          (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((insertionForce Pr p R Nprev).om).g l sl t (-y) =
            1 * (-1) ^ (sl : ℕ) * ((insertionForce Pr p R Nprev).om).g l sl t y) :=
        pres2_smulTime_parity (rampDeriv Pr B Nprev)
          (pieces_parity_env_auxSol R p.N B.tIn (seedMode_parity hf p B.tIn).1
            (seedMode_parity hf p B.tIn).2 t)
      obtain ⟨a1, a2⟩ := realTh_odd_realOm_even (N := p.N) hX hIns.1 hIns.2
      refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · simp only [FgoodTh, ite_true]
        exact a1 x
      · simp only [FgoodOm, ite_true]
        exact a2 x
    · have hZ : ∀ i, (∀ (l : ℕ) (sl : Fin 2) (y : R2),
          ((pieceFam Pr p R Nprev j i).th).g l sl t (-y) =
          1 * (-1) ^ (sl : ℕ) * ((pieceFam Pr p R Nprev j i).th).g l sl t y) ∧
          (∀ (l : ℕ) (sl : Fin 2) (y : R2), ((pieceFam Pr p R Nprev j i).om).g l sl t (-y) =
            1 * (-1) ^ (sl : ℕ) * ((pieceFam Pr p R Nprev j i).om).g l sl t y) := by
        intro i
        by_cases hi : i ≤ j
        · rw [(pieceFam_stable Pr p R Nprev j i).1 hi]
          rcases Nat.eq_zero_or_pos i with h0 | hpos
          · subst h0
            exact ⟨pres_zero_parity t 1, pres_zero_parity t 1⟩
          · exact toPat _ (pieces_parity_env Pr p R K Nprev hH i hpos t ht).1
        · rw [(pieceFam_stable Pr p R Nprev j i).2 (not_le.mp hi)]
          exact ⟨pres_zero_parity t 1, pres_zero_parity t 1⟩
      obtain ⟨a1, a2⟩ := pieces_parity_auxFg R p.N hwf ht hX hZ j
      refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · simp only [FgoodTh, hj, ite_false]
        exact a1 x
      · simp only [FgoodOm, hj, ite_false]
        exact a2 x

/-- The temperature of the partial sum of the first `j₀` pieces, pieces 1 to `j₀`. -/
@[expose] def thetaUpTo (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (j₀ : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  ∑ j ∈ Finset.range j₀, Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t x

/-- The vorticity of the partial sum of the first `j₀` pieces. -/
@[expose] def omegaUpTo (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (j₀ : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  ∑ j ∈ Finset.range j₀, Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t x

/-- The Biot–Savart velocity of the partial sum of the first `j₀` pieces. -/
@[expose] def velUpTo (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (j₀ : ℕ)
    (t : ℝ) (x : R2) : R2 :=
  ∑ j ∈ Finset.range j₀, biotSavart (Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t) x

/-- The temperature force of the first `j₀` pieces: the good forces of pieces 0 to `j₀` plus the
error passed on by piece `j₀`. -/
@[expose]
def forceThUpTo (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (j₀ : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  (∑ j ∈ Finset.range (j₀ + 1), FgoodTh Pr p R Nprev j t x) +
    Pres2.realTh R.X p.N (Ftilde Pr p R Nprev j₀) t x

/-- The vorticity force of the first `j₀` pieces: the good forces of pieces 0 to `j₀` plus the error
passed on by piece `j₀`. -/
@[expose]
def forceOmUpTo (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (j₀ : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  (∑ j ∈ Finset.range (j₀ + 1), FgoodOm Pr p R Nprev j t x) +
    Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j₀) t x

/-- Advection is additive in the advecting field. -/
theorem advect_add_sub_vel (u v : R2 → R2) (f : R2 → ℝ) (x : R2) :
    advect (fun y ↦ u y + v y) f x = advect u f x + advect v f x ∧
    advect (fun y ↦ u y - v y) f x = advect u f x - advect v f x := by
  simp only [advect, PiLp.add_apply, PiLp.sub_apply]
  constructor <;> ring

/-- Advection is a derivation: additive in the advected function and satisfying the product rule. -/
theorem advect_add_sub_mul (u : R2 → R2) {f g : R2 → ℝ} {x : R2} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    advect u (fun y ↦ f y + g y) x = advect u f x + advect u g x ∧
    advect u (fun y ↦ f y - g y) x = advect u f x - advect u g x ∧
    advect u (fun y ↦ f y * g y) x = advect u f x * g x + f x * advect u g x := by
  simp only [advect, pd]
  rw [fderiv_fun_add hf hg, fderiv_fun_sub hf hg, fderiv_fun_mul hf hg]
  simp only [add_apply, sub_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨by ring, by ring, by ring⟩

/-- Advection commutes with constant multiples. -/
theorem advect_const_mul (u : R2 → R2) (c : ℝ) (f : R2 → ℝ) (x : R2) :
    advect u (fun y ↦ c * f y) x = c * advect u f x := by
  simp only [advect, pd]
  rw [show (fun y ↦ c * f y) = c • f from rfl, fderiv_const_smul_field]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The realisation of `presGradCoeff i P` is the sum of `∂ᵢ` of the coefficients times the sines of
the phases. -/
theorem realTrig_presGradCoeff (X : ℝ → R2 → ℝ) (N : ℝ) (i : Fin 2) (P : Analysis.Pres)
    (t : ℝ) (x : R2) :
    realTrig X N (presGradCoeff i P) t x =
      ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
        pd i (P.g l q t) x * Real.sin (Pres2.phase X N l q t x) := by
  rfl

/-- The derivative of the degree 1 Taylor polynomial of the background temperature is the
temperature gradient `B.G t` at the origin. -/
theorem pd_PMTh_one (B : Background) (t : ℝ) (m : Fin 2) (x : R2) :
    pd m (B.PMTh 1 t) x = B.G t m := by
  have h := Analysis.partialDeriv_taylorTrunc_one (B.Th t) m x
  have e1 : pd m (B.PMTh 1 t) x = ∂[m] (Analysis.taylorTrunc 1 (B.Th t)) x := rfl
  rw [e1, h]
  fin_cases m <;> simp [Background.G, e, pd, PDE.partialDeriv]

/-- `LmodeTh` and `LmodeOm` are homogeneous of degree 1 in the pair of coefficients. -/
theorem lmode_const_mul {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (N : ℝ) (l : ℕ)
    (q : Fin 2) (hθ hω : R2 → ℝ) (w t : ℝ) (x : R2) :
    LmodeTh R N l q (fun y ↦ w * hθ y) (fun y ↦ w * hω y) t x = w * LmodeTh R N l q hθ hω t x ∧
    LmodeOm R N l q (fun y ↦ w * hθ y) (fun y ↦ w * hω y) t x = w * LmodeOm R N l q hθ hω t x := by
  simp only [LmodeTh, LmodeOm, advect_const_mul]
  constructor <;> ring

end Layer
end BoussinesqBlowup
