/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Compatibility.Restriction

/-!
# Interpolation between derivative orders

For a cylinder Sobolev field, integration by parts gives `‖∂ᵢ f‖² ≤ ‖f‖ ‖∂ᵢ∂ᵢ f‖`, so a derivative
is controlled by its parent word and one higher derivative. The inequality holds for strong
derivative words, carries over to differences of two fields with uniform bounds, and lifts to the
uniform time-path norm. The consequence used for the viscosity limit of §3.6 is
`cauchySeq_wordPathOperator_cons`: for uniformly bounded paths, Cauchy control of a word gives
Cauchy control of each of its one-step derivatives.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

section

noncomputable section

namespace Euler.SobolevInterpolation

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CylinderSobolev Euler.LiftedWeakDerivative
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- One derivative is controlled by its parent word and one available higher derivative. -/
theorem word_square_le_parent {s n : ℕ} (h : n + 2 ≤ s) (u : SobolevSpace period s)
    (w : Fin n → Fin 4) (i : Fin 4) :
    ‖word period u (by omega : n+1 ≤ s) (Fin.cons i w)‖^2 ≤
      ‖word period u (by omega : n ≤ s) w‖*‖u‖ := by
  have hp := translation_derivative_pairing period (standardDirection i)
    (word period u (by omega : n ≤ s) w)
    (word period u (by omega : n+1 ≤ s) (Fin.cons i w))
    (word period u (by omega : n+1 ≤ s) (Fin.cons i w))
    (word period u h (Fin.cons i (Fin.cons i w)))
    (word_hasDerivAt period u (by omega : n < s) w i)
    (word_hasDerivAt period u (by omega : n+1 < s) (Fin.cons i w) i)
  rw [real_inner_self_eq_norm_sq] at hp
  calc
    _ = -inner ℝ (word period u (by omega : n ≤ s) w)
        (word period u h (Fin.cons i (Fin.cons i w))) := hp
    _ ≤ |inner ℝ (word period u (by omega : n ≤ s) w)
        (word period u h (Fin.cons i (Fin.cons i w)))| := neg_le_abs _
    _ ≤ ‖word period u (by omega : n ≤ s) w‖*
        ‖word period u h (Fin.cons i (Fin.cons i w))‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (word_norm_le period u ⟨⟨n+2,Nat.lt_succ_of_le h⟩,Fin.cons i (Fin.cons i w)⟩) (norm_nonneg _)

end Euler.SobolevInterpolation

end

end

section

/-! Uniform-in-time interpolation and its Cauchy consequence. -/

noncomputable section

namespace Euler.SobolevPathInterpolation

open Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.SobolevInterpolation
open scoped Topology

/-- If `dist(xₘ, xₙ)² ≤ C · dist(yₘ, yₙ)` and `y` is Cauchy, then `x` is Cauchy. -/
private theorem cauchySeq_of_square_bound {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (f : ℕ → E) (g : ℕ → F) (A : ℝ) (hA : 0 ≤ A) (hf : CauchySeq f)
    (h : ∀ m n, ‖g m - g n‖ ^ 2 ≤ A * ‖f m - f n‖) : CauchySeq g := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hd : 0 < ε^2/(A+1) := div_pos (sq_pos_of_pos hε) (by linarith)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf (ε^2/(A+1)) hd
  refine ⟨N,fun m hm n hn ↦ ?_⟩
  have hs := h m n
  have hp := hN m hm n hn
  rw [dist_eq_norm] at hp ⊢
  have hsmall : (A+1)*‖f m-f n‖ < ε^2 := by
    have hh := (lt_div_iff₀ (by linarith : 0 < A+1)).mp hp
    nlinarith only [hh]
  have hf0 := norm_nonneg (f m-f n)
  have hg0 := norm_nonneg (g m-g n)
  nlinarith

/-- Linear interpolation bounds transfer to differences using only the two state bounds. -/
private theorem clm_difference_square_bound {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A B : V →L[ℝ] W) (h : ∀ u, ‖A u‖ ^ 2 ≤ ‖B u‖ * ‖u‖)
    (M : ℝ) (u v : V) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖A u-A v‖^2 ≤ 2*M*‖B u-B v‖ := by
  have hb := h (u-v)
  rw [map_sub, map_sub] at hb
  have hs : ‖u-v‖ ≤ 2*M :=
    (norm_sub_le u v).trans ((add_le_add hu hv).trans_eq (two_mul M).symm)
  exact hb.trans ((mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans_eq (mul_comm _ _))

variable (period : ℝ) [Fact (0 < period)]

/-- One Sobolev derivative coordinate as a continuous time-path operator. -/
@[expose] def wordPathOperator {s n : ℕ} (h : n ≤ s) (w : Fin n → Fin 4) (T : ℝ) :
    C(Icc (0 : ℝ) T,SobolevSpace period s) →L[ℝ] C(Icc (0 : ℝ) T,LiftL2 period) :=
  (wordOperator period ⟨⟨n,Nat.lt_succ_of_le h⟩,w⟩).compLeftContinuous ℝ (Icc (0 : ℝ) T)

/-- The strong-derivative interpolation inequality also controls the uniform time-path
norm. -/
private theorem wordPath_square_bound {s n : ℕ} (h : n + 2 ≤ s) (w : Fin n → Fin 4) (i : Fin 4)
    (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period s)) :
    ‖wordPathOperator period (by omega : n+1 ≤ s) (Fin.cons i w) T u‖^2 ≤
      ‖wordPathOperator period (by omega : n ≤ s) w T u‖*‖u‖ := by
  let A := ‖wordPathOperator period (by omega : n ≤ s) w T u‖*‖u‖
  have hA : 0 ≤ A := mul_nonneg
    (norm_nonneg (wordPathOperator period (by omega : n ≤ s) w T u)) (norm_nonneg u)
  have hb : ‖wordPathOperator period (by omega : n+1 ≤ s) (Fin.cons i w) T u‖ ≤ Real.sqrt A := by
    apply (ContinuousMap.norm_le _ (Real.sqrt_nonneg A)).mpr
    intro t
    apply Real.le_sqrt_of_sq_le
    exact (word_square_le_parent period h (u t) w i).trans
      (mul_le_mul ((wordPathOperator period (by omega : n ≤ s) w T u).norm_coe_le_norm t)
        (u.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))
  have hs := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg A)).mpr hb
  rw [Real.sq_sqrt hA] at hs
  exact hs

/-- The difference interpolation estimate depends only on the two given uniform state bounds. -/
private theorem wordPath_difference_square_bound {s n : ℕ} (h : n + 2 ≤ s) (w : Fin n → Fin 4)
    (i : Fin 4)
    (T M : ℝ) (u v : C(Icc (0 : ℝ) T, SobolevSpace period s)) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖wordPathOperator period (by omega : n+1 ≤ s) (Fin.cons i w) T u-
      wordPathOperator period (by omega : n+1 ≤ s) (Fin.cons i w) T v‖^2 ≤
      2 * M * ‖wordPathOperator period (by omega : n ≤ s) w T u -
        wordPathOperator period (by omega : n ≤ s) w T v‖ := by
  exact clm_difference_square_bound
    (V := C(Icc (0 : ℝ) T,SobolevSpace period s))
    (W := C(Icc (0 : ℝ) T,LiftL2 period))
    (wordPathOperator period (by omega : n+1 ≤ s) (Fin.cons i w) T)
    (wordPathOperator period (by omega : n ≤ s) w T)
    (wordPath_square_bound period h w i T) M u v hu hv

/-- Uniformly bounded Sobolev paths transfer Cauchy control from a parent word to a derivative. -/
theorem cauchySeq_wordPathOperator_cons {s n : ℕ} (h : n + 2 ≤ s) (w : Fin n → Fin 4) (i : Fin 4)
    (T M : ℝ) (hM : 0 ≤ M) (u : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period s))
    (hu : ∀ k, ‖u k‖ ≤ M)
    (hw : CauchySeq (fun k ↦ wordPathOperator period (by omega : n ≤ s) w T (u k))) :
    CauchySeq (fun k ↦ wordPathOperator period (by omega : n+1 ≤ s) (Fin.cons i w) T (u k)) :=
  cauchySeq_of_square_bound _ _ (2*M) (by positivity) hw
    (fun k l ↦ wordPath_difference_square_bound period h w i T M (u k) (u l) (hu k) (hu l))

end Euler.SobolevPathInterpolation

end

end
