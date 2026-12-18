/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.Analysis.Calculus.PowerBounds

public import BoussinesqBlowup.Layer.Velocity.Remainder

/-!
# The parts of the local velocity and the frozen plane wave

The velocity of a layer enters its error terms through the local expansion `uK` instead of the true
Biot–Savart law. `exists_cnormV_vParts_le` bounds the sine and cosine parts of `uK` in `C^j`.
`uK_sub_uFr_eq` and `exists_cnormV_wS_vC_le` compare `uK` with the frozen plane wave velocity
`uFr`, the velocity of the packet with the wave vector frozen at the origin: the sine and cosine
coefficients `wS`, `vC` of the difference are at most
`C (γ + CX) ^ e G0/(N l) (ℓ'² + λ/(N l)) λ ^ j` in `C^j`. The book states Lemma 4.2 in the section
"Velocity" of the chapter "A layer on a background". The expansion is in
`BoussinesqBlowup.Layer.Velocity.Expansion`, and Lemma 4.2 itself is in
`BoussinesqBlowup.Layer.Velocity.Remainder`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Pointwise derivative bounds `(K + 1) C₁ (γ + CX) ^ e₁ G0/(N l)² λ ^ i` for the real and
imaginary parts of `parAK`, from the amplitude bounds of `exists_cnormOnC_parA_le`. -/
private theorem abs_iteratedPartialDeriv_parAK_re_im_le (imax : ℕ) (C₁ : ℝ) (e₁ : ℕ) (hC₁ : 0 ≤ C₁)
    (hak : ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
        EnvHyp g ℓ' G0 lam (N * l) imax → ∀ j k : ℕ, j + 2 * k ≤ imax →
          cnormOnC (Metric.ball (0 : R2) (2 * ℓ')) j (parA N (phiL l X) g k) ≤
            ENNReal.ofReal (C₁ * (γ + CX) ^ e₁ *
              (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j)))
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (G0 lam : ℝ) (hE : EnvHyp g ℓ' G0 lam (N * l) imax)
    (i K : ℕ) (hiK : i + 2 * K ≤ imax) :
    ∀ w : List (Fin 2), w.length ≤ i → ∀ x,
      |iteratedPartialDeriv w (fun x ↦ (parAK N (phiL l X) g K x).re) x| ≤
          (K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i)) ∧
      |iteratedPartialDeriv w (fun x ↦ (parAK N (phiL l X) g K x).im) x| ≤
          (K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i)) := by
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hN0 : 0 < N := by linarith
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hNl : 0 < N * l := mul_pos hN0 hl0
  have hG0 := hE.G0_nonneg
  have hlam0 : 0 ≤ lam := by linarith [hE.one_le_lam]
  have hq0 : 0 ≤ lam / (N * l) := div_nonneg hlam0 hNl.le
  have hq1 : lam / (N * l) ≤ 1 := (div_le_one hNl).2 hE.lam_le
  have hB0 : 0 ≤ C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i) := by positivity
  have hA := fun k ↦ contDiff_parA_re_im X M γ CX ℓ' h N hN l hl g hE.smooth hE.supp k
  obtain ⟨-, -, -, -, hre, him⟩ :=
    contDiff_parAK_re_im X M γ CX ℓ' h N hN l hl g hE.smooth hE.supp K
  have hball : tsupport g ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    hE.supp.trans (Metric.ball_subset_ball (by linarith [h.ℓ'_pos]))
  have hk : ∀ k ∈ Finset.range (K + 1), ∀ w : List (Fin 2), w.length ≤ i → ∀ x,
      |iteratedPartialDeriv w (fun x ↦ (parA N (phiL l X) g k x).re) x| ≤
          C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i) ∧
      |iteratedPartialDeriv w (fun x ↦ (parA N (phiL l X) g k x).im) x| ≤
          C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i) := by
    intro k hk w hw x
    have hkK : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hbd := hak X M γ CX ℓ' h N hN l hl g G0 lam hE i k (by omega)
    have hle : C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ i) ≤
        C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i) := by
      have hp : (lam / (N * l)) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
      have h1 : G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ i ≤ G0 / (N * l) ^ 2 * lam ^ i := by
        have : 0 ≤ G0 / (N * l) ^ 2 * lam ^ i := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hbd' := hbd.trans (ENNReal.ofReal_le_ofReal hle)
    obtain ⟨h1, h2, h3, h4⟩ := hA k
    have hre_eq : Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) i
        (fun x ↦ (parA N (phiL l X) g k x).re) =
          Analysis.cnorm i (fun x ↦ (parA N (phiL l X) g k x).re) :=
      Analysis.cnormOn_eq_cnorm_of_tsupport_subset (h3.trans hball)
    have him_eq : Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) i
        (fun x ↦ (parA N (phiL l X) g k x).im) =
          Analysis.cnorm i (fun x ↦ (parA N (phiL l X) g k x).im) :=
      Analysis.cnormOn_eq_cnorm_of_tsupport_subset (h4.trans hball)
    unfold cnormOnC at hbd'
    rw [max_le_iff, hre_eq, him_eq] at hbd'
    exact ⟨Analysis.abs_iterPartial_le_of_cnorm_le hB0 hbd'.1 w hw x,
      Analysis.abs_iterPartial_le_of_cnorm_le hB0 hbd'.2 w hw x⟩
  intro w hw x
  constructor
  · rw [hre, Analysis.iterPartial_finset_sum _ _ (fun k _ ↦ (hA k).1) w]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range (K + 1),
          |iteratedPartialDeriv w (fun x ↦ (parA N (phiL l X) g k x).re) x|
        ≤ ∑ _ ∈ Finset.range (K + 1), C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i) :=
          Finset.sum_le_sum fun k hk' ↦ (hk k hk' w hw x).1
      _ = (K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i)) := by norm_num
  · rw [him, Analysis.iterPartial_finset_sum _ _ (fun k _ ↦ (hA k).2.1) w]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range (K + 1),
          |iteratedPartialDeriv w (fun x ↦ (parA N (phiL l X) g k x).im) x|
        ≤ ∑ _ ∈ Finset.range (K + 1), C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i) :=
          Finset.sum_le_sum fun k hk' ↦ (hk k hk' w hw x).2
      _ = (K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ i)) := by norm_num

/-- A derivative bound `B` up to order `j + 1` on `f` gives `cnorm j (c ∂ᵢf) ≤ |c| B`. -/
theorem cnorm_const_mul_pd_le {f : R2 → ℝ} {j : ℕ} {B : ℝ} (c : ℝ) (i : Fin 2)
    (hB : ∀ w : List (Fin 2), w.length ≤ j + 1 → ∀ x, |iteratedPartialDeriv w f x| ≤ B) :
    Analysis.cnorm j (fun x ↦ c * iteratedPartialDeriv [i] f x) ≤ ENNReal.ofReal (|c| * B) := by
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  rw [Analysis.iterPartial_const_mul, abs_mul, ← Analysis.iterPartial_append]
  exact mul_le_mul_of_nonneg_left (hB (w ++ [i]) (by simp; omega) x) (abs_nonneg c)

/-- The `C^j` norm of `(c * a) * (s * ∂ᵢX)` for a phase `X` with bounded derivatives. -/
theorem cnorm_mul_pd_phase_le (X : R2 → ℝ) (γ CX ℓ' : ℝ) (hγ : 1 ≤ γ) (hCX : 0 < CX)
    (hXs : ContDiff ℝ (⊤ : ℕ∞) X)
    (hXb : ∀ v : List (Fin 2), 1 ≤ v.length →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), |iteratedPartialDeriv v X y| ≤ 2 * γ + CX)
    {a : R2 → ℝ} (ha : ContDiff ℝ ∞ a)
    (hsupp : tsupport a ⊆ Metric.ball (0 : R2) ℓ') {j : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ w : List (Fin 2), w.length ≤ j → ∀ x, |iteratedPartialDeriv w a x| ≤ B) (c : ℝ)
    (s : ℝ) (hs : |s| = 1) (i : Fin 2) :
    ContDiff ℝ ∞ (fun x ↦ (c * a x) * (s * iteratedPartialDeriv [i] X x)) ∧
    Analysis.cnorm j (fun x ↦ (c * a x) * (s * iteratedPartialDeriv [i] X x)) ≤
      ENNReal.ofReal (2 ^ j * (2 * γ + CX) * ((j + 1) * (|c| * B))) := by
  have hK : 0 ≤ 2 * γ + CX := by linarith only [hγ, hCX]
  have hca : ContDiff ℝ ∞ (fun x ↦ c * a x) := contDiff_const.mul ha
  have hcs : tsupport (fun x ↦ c * a x) ⊆ Metric.ball (0 : R2) ℓ' :=
    (tsupport_mul_subset_right (f := fun _ : R2 ↦ c) (g := a)).trans hsupp
  have hT : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ s * iteratedPartialDeriv [i] X x) :=
    contDiff_const.mul (contDiff_top_iteratedPartialDeriv hXs [i])
  refine ⟨hca.mul hT, ?_⟩
  have hTb : ∀ v : List (Fin 2), v.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ s * iteratedPartialDeriv [i] X x) y| ≤
          (2 * γ + CX) * (1 : ℝ) ^ v.length := by
    intro v _ y hy
    rw [Analysis.iterPartial_const_mul, abs_mul, hs, one_mul,
        ← Analysis.iterPartial_append, one_pow, mul_one]
    exact hXb (v ++ [i]) (by simp) y hy
  have hp := cnorm_mul_le_of_deriv_bound j (fun x ↦ c * a x) (fun x ↦
      s * iteratedPartialDeriv [i] X x) ℓ'
    (2 * γ + CX) 1 hca hcs hT hK le_rfl hTb
  refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcn : ∀ i' ∈ Finset.range (j + 1), Analysis.cn i' (fun x ↦ c * a x) * (1 : ℝ) ^
      (j - i') ≤ |c| * B := by
    intro i' hi'
    have hi'j : i' ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')
    rw [one_pow, mul_one]
    refine Analysis.cn_le_of_forall_le (by positivity) fun w hw x ↦ ?_
    rw [Analysis.iterPartial_const_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB w (hw.trans hi'j) x) (abs_nonneg c)
  have hsum := Finset.sum_le_sum hcn
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  push_cast at hsum
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- For an amplitude `a` supported in the ball of radius `ℓ'` with derivatives up to order `j` at
most `B`, the product `c a · s ∂ᵢX` with `|s| = 1` is smooth and its `C^j` norm is at most
`2 ^ j (2γ + CX) (j + 1) |c| B`. -/
private theorem cnorm_mul_pd_phase_le_of_phaseHyp (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseHyp X M γ CX ℓ') {a : R2 → ℝ} (ha : ContDiff ℝ ∞ a)
    (hsupp : tsupport a ⊆ Metric.ball (0 : R2) ℓ') {j : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ w : List (Fin 2), w.length ≤ j → ∀ x, |iteratedPartialDeriv w a x| ≤ B) (c : ℝ)
    (s : ℝ) (hs : |s| = 1) (i : Fin 2) :
    ContDiff ℝ ∞ (fun x ↦ (c * a x) * (s * iteratedPartialDeriv [i] X x)) ∧
    Analysis.cnorm j (fun x ↦ (c * a x) * (s * iteratedPartialDeriv [i] X x)) ≤
      ENNReal.ofReal (2 ^ j * (2 * γ + CX) * ((j + 1) * (|c| * B))) :=
  cnorm_mul_pd_phase_le X γ CX ℓ' h.one_le_γ h.CX_pos
    (abs_iteratedPartialDeriv_phase_le X M γ CX ℓ' h).1
    (abs_iteratedPartialDeriv_phase_le X M γ CX ℓ' h).2 ha hsupp hB0 hB c s hs i

/-- The bound of `cnorm_mul_pd_phase_le_of_phaseHyp` for `c a ∂ᵢX`. -/
private theorem cnorm_const_mul_mul_pd_le_of_phaseHyp (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseHyp X M γ CX ℓ') {a : R2 → ℝ} (ha : ContDiff ℝ ∞ a)
    (hsupp : tsupport a ⊆ Metric.ball (0 : R2) ℓ') {j : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ w : List (Fin 2), w.length ≤ j → ∀ x, |iteratedPartialDeriv w a x| ≤ B)
    (c : ℝ) (i : Fin 2) :
    Analysis.cnorm j (fun x ↦ (c * a x) * iteratedPartialDeriv [i] X x) ≤
      ENNReal.ofReal (2 ^ j * (2 * γ + CX) * ((j + 1) * (|c| * B))) := by
  simpa only [one_mul] using (cnorm_mul_pd_phase_le_of_phaseHyp X M γ CX ℓ' h ha hsupp
      hB0 hB c 1 abs_one i).2

/-- Bounds on the parts of the local velocity: `vParS` and `vParC` are at most
`C (γ + CX) ^ e G0/(N l) λ ^ j` in `C^j`, and `vPerpS`, `vPerpC` carry an extra factor `λ/(N l)`. -/
theorem exists_cnormV_vParts_le : ∀ imax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHyp g ℓ' G0 lam (N * l) imax →
      ∀ j K : ℕ, j + 2 * K + 2 ≤ imax →
        cnormV j (vParS N l X g K) ≤ ENNReal.ofReal (C * (γ + CX) ^ e * (G0 / (N * l) * lam ^ j)) ∧
        cnormV j (vParC N l X g K) ≤ ENNReal.ofReal (C * (γ + CX) ^ e * (G0 / (N * l) * lam ^ j)) ∧
        cnormV j (vPerpS N l X g K) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) ∧
        cnormV j (vPerpC N l X g K) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) := by
  intro imax
  obtain ⟨C₁, hC₁, e₁, hak⟩ := exists_cnormOnC_parA_le imax
  refine ⟨2 ^ (imax + 1) * (imax + 1) ^ 2 * C₁, by positivity, e₁ + 1, ?_⟩
  intro X M γ CX ℓ' h N hN l hl g G0 lam hE j K hjK
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hb1 : 1 ≤ γ + CX := by linarith
  have hN0 : 0 < N := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : 0 < (l : ℝ) := by linarith
  have hNl : 0 < N * l := mul_pos hN0 hl0
  have hG0 := hE.G0_nonneg
  have hlam1 := hE.one_le_lam
  have hjI : (j : ℝ) + 1 ≤ imax + 1 := by exact_mod_cast (by omega : j + 1 ≤ imax + 1)
  have hKI : (K : ℝ) + 1 ≤ imax + 1 := by exact_mod_cast (by omega : K + 1 ≤ imax + 1)
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpe : (γ + CX) ^ e₁ ≤ (γ + CX) ^ (e₁ + 1) := pow_le_pow_right₀ hb1 (by omega)
  obtain ⟨hreS, himS, hreT, himT, -, -⟩ :=
    contDiff_parAK_re_im X M γ CX ℓ' h N hN l hl g hE.smooth hE.supp K
  have hptj := abs_iteratedPartialDeriv_parAK_re_im_le imax C₁ e₁ hC₁ hak X M γ CX ℓ' h N hN
      l hl g G0 lam hE
    j K (by omega)
  have hptj1 := abs_iteratedPartialDeriv_parAK_re_im_le imax C₁ e₁ hC₁ hak X M γ CX ℓ' h N hN
      l hl g G0 lam hE
    (j + 1) K (by omega)
  have hBj0 : 0 ≤ (K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ j)) := by positivity
  have hpd : ∀ (i : Fin 2) (f : R2 → ℝ) (x : R2), pd i f x = iteratedPartialDeriv [i] f x :=
    fun _ _ _ ↦ rfl
  have ePS0 : (fun x ↦ vParS N l X g K x 0) =
      fun x ↦ (N * l * (parAK N (phiL l X) g K x).re) * iteratedPartialDeriv [1] X x := by
    funext x; unfold vParS perpGrad; simp [e, hpd]
  have ePS1 : (fun x ↦ vParS N l X g K x 1) =
      fun x ↦ (-(N * l) * (parAK N (phiL l X) g K x).re) * iteratedPartialDeriv [0] X x := by
    funext x; unfold vParS perpGrad; simp [e, hpd]
  have ePC0 : (fun x ↦ vParC N l X g K x 0) =
      fun x ↦ (N * l * (parAK N (phiL l X) g K x).im) * iteratedPartialDeriv [1] X x := by
    funext x; unfold vParC perpGrad; simp [e, hpd]
  have ePC1 : (fun x ↦ vParC N l X g K x 1) =
      fun x ↦ (-(N * l) * (parAK N (phiL l X) g K x).im) * iteratedPartialDeriv [0] X x := by
    funext x; unfold vParC perpGrad; simp [e, hpd]
  have eQS0 : (fun x ↦ vPerpS N l X g K x 0) =
      fun x ↦ (1 : ℝ) * iteratedPartialDeriv [1] (fun y ↦ (parAK N (phiL l X) g K y).im) x := by
    funext x; unfold vPerpS perpGrad; simp [e, hpd]
  have eQS1 : (fun x ↦ vPerpS N l X g K x 1) =
      fun x ↦ (-1 : ℝ) * iteratedPartialDeriv [0] (fun y ↦ (parAK N (phiL l X) g K y).im) x := by
    funext x; unfold vPerpS perpGrad; simp [e, hpd]
  have eQC0 : (fun x ↦ vPerpC N l X g K x 0) =
      fun x ↦ (-1 : ℝ) * iteratedPartialDeriv [1] (fun y ↦ (parAK N (phiL l X) g K y).re) x := by
    funext x; unfold vPerpC perpGrad; simp [e, hpd]
  have eQC1 : (fun x ↦ vPerpC N l X g K x 1) =
      fun x ↦ (1 : ℝ) * iteratedPartialDeriv [0] (fun y ↦ (parAK N (phiL l X) g K y).re) x := by
    funext x; unfold vPerpC perpGrad; simp [e, hpd]
  have hparR : 2 ^ j * (2 * γ + CX) * ((j + 1) * (|N * l| *
      ((K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ j))))) ≤
      2 ^ (imax + 1) * (imax + 1) ^ 2 * C₁ * (γ + CX) ^ (e₁ + 1) * (G0 / (N * l) * lam ^ j) := by
    rw [abs_of_pos hNl]
    have e1 : 2 ^ j * (2 * γ + CX) * ((j + 1) * (N * l *
        ((K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ j))))) =
        (2 ^ j * (j + 1) * (K + 1)) * ((2 * γ + CX) * (γ + CX) ^ e₁) *
          (C₁ * (G0 / (N * l) * lam ^ j)) := by
      grind
    have e2 : 2 ^ (imax + 1) * (imax + 1) ^ 2 * C₁ * (γ + CX) ^ (e₁ + 1) *
        (G0 / (N * l) * lam ^ j) =
        (2 ^ imax * (imax + 1) * (imax + 1)) * ((2 * (γ + CX)) * (γ + CX) ^ e₁) *
          (C₁ * (G0 / (N * l) * lam ^ j)) := by ring
    rw [e1, e2]
    have hA : (2 : ℝ) ^ j * (j + 1) * (K + 1) ≤ 2 ^ imax * (imax + 1) * (imax + 1) :=
      mul_le_mul (mul_le_mul h2j hjI (by positivity) (by positivity)) hKI (by positivity)
        (by positivity)
    have hB : (2 * γ + CX) * (γ + CX) ^ e₁ ≤ (2 * (γ + CX)) * (γ + CX) ^ e₁ :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hC : 0 ≤ C₁ * (G0 / (N * l) * lam ^ j) := by positivity
    exact mul_le_mul (mul_le_mul hA hB (by positivity) (by positivity)) le_rfl hC (by positivity)
  have habsneg : |(-(N * l))| = |N * l| := abs_neg _
  have hPS0 := cnorm_const_mul_mul_pd_le_of_phaseHyp X M γ CX ℓ' h hreS (hreT.trans hE.supp) hBj0
    (fun w hw x ↦ (hptj w hw x).1) (N * l) 1
  have hPS1 := cnorm_const_mul_mul_pd_le_of_phaseHyp X M γ CX ℓ' h hreS (hreT.trans hE.supp) hBj0
    (fun w hw x ↦ (hptj w hw x).1) (-(N * l)) 0
  have hPC0 := cnorm_const_mul_mul_pd_le_of_phaseHyp X M γ CX ℓ' h himS (himT.trans hE.supp) hBj0
    (fun w hw x ↦ (hptj w hw x).2) (N * l) 1
  have hPC1 := cnorm_const_mul_mul_pd_le_of_phaseHyp X M γ CX ℓ' h himS (himT.trans hE.supp) hBj0
    (fun w hw x ↦ (hptj w hw x).2) (-(N * l)) 0
  rw [habsneg] at hPS1 hPC1
  have hperpR : |(1 : ℝ)| * ((K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ (j + 1)))) ≤
      2 ^ (imax + 1) * (imax + 1) ^ 2 * C₁ * (γ + CX) ^ (e₁ + 1) *
        (G0 / (N * l) * (lam / (N * l)) * lam ^ j) := by
    rw [abs_one, one_mul]
    have e1 : (K + 1) * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * lam ^ (j + 1))) =
        (K + 1) * (γ + CX) ^ e₁ * (C₁ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) := by ring
    have e2 : 2 ^ (imax + 1) * (imax + 1) ^ 2 * C₁ * (γ + CX) ^ (e₁ + 1) *
        (G0 / (N * l) * (lam / (N * l)) * lam ^ j) =
        (2 ^ (imax + 1) * (imax + 1) ^ 2) * (γ + CX) ^ (e₁ + 1) *
          (C₁ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) := by ring
    rw [e1, e2]
    have hA : (K : ℝ) + 1 ≤ 2 ^ (imax + 1) * (imax + 1) ^ 2 := by
      have h1 : (1 : ℝ) ≤ 2 ^ (imax + 1) := one_le_pow₀ (by norm_num)
      have h2 : (K : ℝ) + 1 ≤ (imax + 1) ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul (mul_le_mul hA hpe (by positivity) (by positivity)) le_rfl (by positivity)
      (by positivity)
  have habs1 : |(-1 : ℝ)| = |(1 : ℝ)| := by norm_num
  have hQS0 := cnorm_const_mul_pd_le (1 : ℝ) 1 (fun w hw x ↦ (hptj1 w hw x).2)
  have hQS1 := cnorm_const_mul_pd_le (-1 : ℝ) 0 (fun w hw x ↦ (hptj1 w hw x).2)
  have hQC0 := cnorm_const_mul_pd_le (-1 : ℝ) 1 (fun w hw x ↦ (hptj1 w hw x).1)
  have hQC1 := cnorm_const_mul_pd_le (1 : ℝ) 0 (fun w hw x ↦ (hptj1 w hw x).1)
  rw [habs1] at hQS1 hQC0
  unfold cnormV
  rw [ePS0, ePS1, ePC0, ePC1, eQS0, eQS1, eQC0, eQC1]
  refine ⟨max_le (hPS0.trans (ENNReal.ofReal_le_ofReal hparR))
      (hPS1.trans (ENNReal.ofReal_le_ofReal hparR)),
    max_le (hPC0.trans (ENNReal.ofReal_le_ofReal hparR))
      (hPC1.trans (ENNReal.ofReal_le_ofReal hparR)),
    max_le (hQS0.trans (ENNReal.ofReal_le_ofReal hperpR))
      (hQS1.trans (ENNReal.ofReal_le_ofReal hperpR)),
    max_le (hQC0.trans (ENNReal.ofReal_le_ofReal hperpR))
      (hQC1.trans (ENNReal.ofReal_le_ofReal hperpR))⟩

/-- The local velocity minus the frozen plane wave velocity `uFr` at the wave vector `N ∇X(0)` is
`sin (N l X + ϑ) wS + cos (N l X + ϑ) vC`. -/
theorem uK_sub_uFr_eq (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (ϑ : ℝ) :
    ∀ x, uK N (phiL l X) ϑ g K x - uFr (N • gradV X 0) l (phaseΦ N l X ϑ) g x =
      Real.sin (phaseΦ N l X ϑ x) • wS N l X g K x + Real.cos (phaseΦ N l X ϑ x) •
        vC N l X g K x := by
  intro x
  rw [uK_eq_sin_add_cos X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ x]
  unfold wS uFr
  ext j
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Under `PhaseHyp`, on the ball of radius `2ℓ'`: `X` is smooth, `|∂X| ≤ 2γ + CX`, `|∂²X| ≤ CX ℓ'`,
`|∂X - ∂X(0)| ≤ CX ℓ'²`, and `|∇X|² ≥ 1/9`. -/
private theorem phase_derivative_bounds (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseHyp X M γ CX ℓ') :
    ContDiff ℝ (⊤ : ℕ∞) X ∧
    (∀ (k : Fin 2), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv [k] X y| ≤ 2 * γ + CX) ∧
    (∀ (k k' : Fin 2), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv [k, k'] X y| ≤ CX * ℓ') ∧
    (∀ (k : Fin 2), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv [k] X y - iteratedPartialDeriv [k] X 0| ≤ CX * ℓ' ^ 2) ∧
    (∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), 1 / 9 ≤ gradSq X y) := by
  obtain ⟨hXs, hXb⟩ := abs_iteratedPartialDeriv_phase_le X M γ CX ℓ' h
  have hℓ := h.ℓ'_pos
  have hCX := h.CX_pos
  refine ⟨hXs, fun k y hy ↦ hXb [k] (by simp) y hy, ?_, ?_, one_ninth_le_gradSq X M γ CX ℓ' h⟩
  · intro k k' y hy
    have hn := h.hx.nonlin 2 (by omega)
    have hr : 0 ≤ CX * ℓ' ^ (max (3 - 2) 0) := by positivity
    have hpt := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hr hn [k, k'] (by simp) y hy
    obtain ⟨hTsm, hTvan⟩ := taylorTrunc_one_high_deriv_eq_zero X
    have hfun : (fun x ↦ X x - Analysis.taylorTrunc 1 X x) =
        fun x ↦ X x + (-1 : ℝ) * Analysis.taylorTrunc 1 X x := by grind
    have hXn : ContDiff ℝ ([k, k'] : List (Fin 2)).length X := hXs.of_le (by exact_mod_cast le_top)
    have hTn : ContDiff ℝ ([k, k'] : List (Fin 2)).length (fun x ↦
        (-1 : ℝ) * Analysis.taylorTrunc 1 X x) :=
      (contDiff_const.mul hTsm).of_le (by exact_mod_cast le_top)
    rw [hfun, Analysis.iterPartial_add hXn hTn [k, k'] le_rfl] at hpt
    simp only [Analysis.iterPartial_const_mul, hTvan [k, k'] (by simp), mul_zero, add_zero] at hpt
    simpa using hpt
  · intro k y hy
    have hdev := h.hx.grad_dev y hy
    have h1 := (fderiv ℝ X y - fderiv ℝ X 0).le_opNorm (EuclideanSpace.single k (1 : ℝ))
    rw [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h1
    exact h1.trans hdev

/-- Algebraic bound for the difference of two quotients `a/(p² + q²)` and `a₀/(p₀² + q₀²)` with
denominators at least `1/9`: at most `486 B² D` when all inputs are at most `B` and the differences
at most `D`. -/
theorem abs_div_sub_div_le (a a0 p p0 q q0 B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha0 : |a0| ≤ B) (hp : |p| ≤ B) (hp0 : |p0| ≤ B) (hq : |q| ≤ B) (hq0 : |q0| ≤ B)
    (hda : |a - a0| ≤ D) (hdp : |p - p0| ≤ D) (hdq : |q - q0| ≤ D)
    (hG : 1 / 9 ≤ p ^ 2 + q ^ 2) (hG0 : 1 / 9 ≤ p0 ^ 2 + q0 ^ 2) :
    |(a * (p0 ^ 2 + q0 ^ 2) - a0 * (p ^ 2 + q ^ 2)) / ((p ^ 2 + q ^ 2) * (p0 ^ 2 + q0 ^ 2))| ≤
      486 * B ^ 2 * D := by
  have hGpos : 0 < p ^ 2 + q ^ 2 := by linarith
  have hG0pos : 0 < p0 ^ 2 + q0 ^ 2 := by linarith
  have hGG : 1 / 81 ≤ (p ^ 2 + q ^ 2) * (p0 ^ 2 + q0 ^ 2) := by nlinarith
  have hGG0 : |p0 ^ 2 + q0 ^ 2 - (p ^ 2 + q ^ 2)| ≤ 4 * B * D := by
    have e1 : p0 ^ 2 + q0 ^ 2 - (p ^ 2 + q ^ 2) = (p0 - p) * (p0 + p) +
        (q0 - q) * (q0 + q) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_sub_comm p0 p, abs_sub_comm q0 q]
    have h1 : |p0 + p| ≤ 2 * B := (abs_add_le _ _).trans (by linarith)
    have h2 : |q0 + q| ≤ 2 * B := (abs_add_le _ _).trans (by linarith)
    have t1 := mul_le_mul hdp h1 (abs_nonneg _) hD
    have t2 := mul_le_mul hdq h2 (abs_nonneg _) hD
    linarith
  have hG0le : p0 ^ 2 + q0 ^ 2 ≤ 2 * B ^ 2 := by
    have h1 : p0 ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp0 2
    have h2 : q0 ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq0 2
    linarith
  have hnum : |a * (p0 ^ 2 + q0 ^ 2) - a0 * (p ^ 2 + q ^ 2)| ≤ 6 * B ^ 2 * D := by
    have e1 : a * (p0 ^ 2 + q0 ^ 2) - a0 * (p ^ 2 + q ^ 2) =
        (a - a0) * (p0 ^ 2 + q0 ^ 2) + a0 * (p0 ^ 2 + q0 ^ 2 - (p ^ 2 + q ^ 2)) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hG0pos]
    have t1 := mul_le_mul hda hG0le hG0pos.le hD
    have t2 := mul_le_mul ha0 hGG0 (abs_nonneg _) hB
    linarith
  rw [abs_div, abs_of_pos (mul_pos hGpos hG0pos), div_le_iff₀ (mul_pos hGpos hG0pos)]
  have hK : 0 ≤ 486 * B ^ 2 * D := by positivity
  have := mul_le_mul_of_nonneg_left hGG hK
  linarith

/-- Algebraic bound `|dq P + qv dP| ≤ (324 B² + 9) c` used for the first derivatives of the frozen
comparison. -/
private theorem abs_mul_add_mul_le_of_abs_le (dq P qv dP dG B c : ℝ) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hqv : |qv| ≤ 9) (hP : |P| ≤ B) (hdP : |dP| ≤ c) (hdG : |dG| ≤ 4 * B * c)
    (hdq : |dq| ≤ 9 * (|qv| * |dG|)) :
    |dq * P + qv * dP| ≤ (324 * B ^ 2 + 9) * c := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |dq| ≤ 324 * B * c := by
    have := mul_le_mul hqv hdG (abs_nonneg _) (by norm_num)
    linarith
  have t1 := mul_le_mul h1 hP (abs_nonneg _) (by positivity)
  have t2 := mul_le_mul hqv hdP (abs_nonneg _) (by norm_num)
  linarith

/-- The numerical step of the first-order case of
`abs_iteratedPartialDeriv_frozen_deviation_le`. -/
private theorem frozen_deviation_aux_first_order_le {γ CX ℓ' : ℝ} (hγ : 1 ≤ γ) (hCX : 0 < CX)
    (hℓ : 0 < ℓ') : (324 * (2 * γ + CX) ^ 2 + 9) * (CX * ℓ') ≤ 1305 * ((γ + CX) ^ 3 * ℓ') := by
  have hb1 : 1 ≤ γ + CX := by linarith only [hγ, hCX]
  have hB1 : 2 * γ + CX ≤ 2 * (γ + CX) := by linarith only [hCX]
  have hB1nn : 0 ≤ 2 * γ + CX := by linarith only [hγ, hCX]
  have hsq : (2 * γ + CX) ^ 2 ≤ (2 * (γ + CX)) ^ 2 := pow_le_pow_left₀ hB1nn hB1 2
  have hnn1 : 0 ≤ CX * ℓ' := by positivity
  have p1 := mul_le_mul_of_nonneg_right hsq hnn1
  have hCXle : CX ≤ γ + CX := by linarith only [hγ]
  have hnn2 : 0 ≤ (γ + CX) ^ 2 * ℓ' := by positivity
  have p2 := mul_le_mul_of_nonneg_right hCXle hnn2
  have p3 : CX * ℓ' ≤ (γ + CX) ^ 3 * ℓ' := by
    have : CX ≤ (γ + CX) ^ 3 := hCXle.trans (le_self_pow₀ hb1 (by norm_num))
    exact mul_le_mul_of_nonneg_right this hℓ.le
  nlinarith only [p1, p2, p3]

/-- The derivatives of `qt · s ∂ᵢX - s ∂ᵢX(0)/|∇X(0)|²`, the deviation of `∂ᵢX/|∇X|²` from its value
at the origin, are at most a constant times `(γ + CX) ^ (et + 3) ℓ'² λ ^ k` on the ball of radius
`3ℓ'/2`. -/
private theorem abs_iteratedPartialDeriv_frozen_deviation_le (imax : ℕ) (Qt : ℝ) (et : ℕ)
    (hQt : 0 ≤ Qt) (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ') (qt : R2 → ℝ)
    (hqs : ContDiff ℝ (⊤ : ℕ∞) qt)
    (hqV : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (gradSq X y)⁻¹)
    (hqB : ∀ w : List (Fin 2), w.length ≤ imax →
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), |iteratedPartialDeriv w qt y| ≤ Qt * (γ + CX) ^ et)
    (lam : ℝ) (hlam : 1 ≤ lam) (hlamℓ : 1 ≤ lam * ℓ') (j : ℕ) (hj : j ≤ imax)
    (s : ℝ) (hs : |s| = 1) (i : Fin 2) :
    ∀ v : List (Fin 2), v.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv v (fun y ↦ qt y * (s * iteratedPartialDeriv [i] X y) -
          s * iteratedPartialDeriv [i] X 0 * (gradSq X 0)⁻¹) y| ≤
        (2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' ^ 2 * lam ^ v.length := by
  obtain ⟨hXs, hX1, hX2, hdev, hgs9⟩ := phase_derivative_bounds X M γ CX ℓ' h
  obtain ⟨-, hXb⟩ := abs_iteratedPartialDeriv_phase_le X M γ CX ℓ' h
  have hℓ := h.ℓ'_pos
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hb1 : 1 ≤ γ + CX := by linarith only [hγ, hCX]
  have hB1 : 2 * γ + CX ≤ 2 * (γ + CX) := by linarith only [hCX]
  have hB1nn : 0 ≤ 2 * γ + CX := by linarith only [hγ, hCX]
  have hUS : Metric.ball (0 : R2) (3 / 2 * ℓ') ⊆ Metric.ball 0 (2 * ℓ') :=
    Metric.ball_subset_ball (by linarith only [hℓ])
  have h0S : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.mem_ball_self (by linarith only [hℓ])
  have hgs_eq : ∀ y, gradSq X y = iteratedPartialDeriv [0] X y ^ 2 +
      iteratedPartialDeriv [1] X y ^ 2 :=
    fun y ↦ rfl
  have hpet : 1 ≤ (γ + CX) ^ et := one_le_pow₀ hb1
  have hcoef0 : 0 ≤ 2 ^ (imax + 1) * Qt + 2000 := by positivity
  have h1944 : (1944 : ℝ) ≤ 2 ^ (imax + 1) * Qt + 2000 := by
    have : 0 ≤ 2 ^ (imax + 1) * Qt := by positivity
    linarith only [this]
  have hK0 : 0 ≤ (2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' ^ 2 := by positivity
  have hKey : 1944 * ((γ + CX) ^ 3 * ℓ' ^ 2) ≤ (2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^
      (et + 3) * ℓ' ^ 2 := by
    have hc := mul_le_mul h1944 hpet zero_le_one hcoef0
    have hnn : 0 ≤ (γ + CX) ^ 3 * ℓ' ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right hc hnn
    calc 1944 * ((γ + CX) ^ 3 * ℓ' ^ 2) = 1944 * 1 * ((γ + CX) ^ 3 * ℓ' ^ 2) := by ring
      _ ≤ (2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ et * ((γ + CX) ^ 3 * ℓ' ^ 2) := this
      _ = (2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' ^ 2 := by rw [pow_add]; ring
  have hPi : ContDiff ℝ (⊤ : ℕ∞) (iteratedPartialDeriv [i] X) :=
    contDiff_top_iteratedPartialDeriv hXs [i]
  have hP : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ s * iteratedPartialDeriv [i] X y) := contDiff_const.mul hPi
  have hQP : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ qt y * (s * iteratedPartialDeriv [i] X y)) := hqs.mul hP
  have hsplit : (fun y ↦ qt y * (s * iteratedPartialDeriv [i] X y) -
      s * iteratedPartialDeriv [i] X 0 * (gradSq X 0)⁻¹) =
      fun y ↦ qt y * (s * iteratedPartialDeriv [i] X y) +
        (-(s * iteratedPartialDeriv [i] X 0 * (gradSq X 0)⁻¹)) := by rfl
  intro v hv y hy
  have hyS := hUS hy
  have hG := hgs9 y hyS
  have hG0 := hgs9 0 h0S
  have hGpos : 0 < gradSq X y := by linarith only [hG]
  have hqt9 : |qt y| ≤ 9 := by
    rw [hqV y hy, abs_of_pos (inv_pos.2 hGpos)]
    rw [inv_le_comm₀ hGpos (by norm_num)]; linarith only [hG]
  rcases v with _ | ⟨k, v'⟩
  · have halg := abs_div_sub_div_le (iteratedPartialDeriv [i] X y)
        (iteratedPartialDeriv [i] X 0)
      (iteratedPartialDeriv [0] X y) (iteratedPartialDeriv [0] X 0) (iteratedPartialDeriv [1] X y)
      (iteratedPartialDeriv [1] X 0) (2 * γ + CX) (CX * ℓ' ^ 2) hB1nn (by positivity)
      (hX1 i 0 h0S) (hX1 0 y hyS) (hX1 0 0 h0S) (hX1 1 y hyS) (hX1 1 0 h0S)
      (hdev i y hyS) (hdev 0 y hyS) (hdev 1 y hyS) (hgs_eq y ▸ hG) (hgs_eq 0 ▸ hG0)
    rw [← hgs_eq y, ← hgs_eq 0] at halg
    have hval : qt y * (s * iteratedPartialDeriv [i] X y) - s * iteratedPartialDeriv [i] X 0 *
        (gradSq X 0)⁻¹ =
        s * ((iteratedPartialDeriv [i] X y * gradSq X 0 -
          iteratedPartialDeriv [i] X 0 * gradSq X y) /
          (gradSq X y * gradSq X 0)) := by
      rw [hqV y hy]; field_simp
    change |qt y * (s * iteratedPartialDeriv [i] X y) - s * iteratedPartialDeriv [i] X 0 *
        (gradSq X 0)⁻¹| ≤ _
    rw [hval, abs_mul, hs, one_mul]
    simp only [List.length_nil, pow_zero, mul_one]
    refine halg.trans ?_
    have h1 : 486 * (2 * γ + CX) ^ 2 * (CX * ℓ' ^ 2) ≤ 1944 * ((γ + CX) ^ 3 * ℓ' ^ 2) := by
      have hsq : (2 * γ + CX) ^ 2 ≤ (2 * (γ + CX)) ^ 2 := pow_le_pow_left₀ hB1nn hB1 2
      have hnn1 : 0 ≤ CX * ℓ' ^ 2 := by positivity
      have p1 := mul_le_mul_of_nonneg_right hsq hnn1
      have hCXle : CX ≤ γ + CX := by linarith only [hγ]
      have hnn2 : 0 ≤ (γ + CX) ^ 2 * ℓ' ^ 2 := by positivity
      have p2 := mul_le_mul_of_nonneg_right hCXle hnn2
      nlinarith only [p1, p2]
    exact h1.trans hKey
  · have hTn : ContDiff ℝ (k :: v').length (fun y ↦ qt y * (s * iteratedPartialDeriv [i] X y)) :=
      hQP.of_le (by exact_mod_cast le_top)
    have hCn : ContDiff ℝ (k :: v').length
        (fun _ : R2 ↦ -(s * iteratedPartialDeriv [i] X 0 * (gradSq X 0)⁻¹)) := contDiff_const
    rw [hsplit, Analysis.iterPartial_add hTn hCn (k :: v') le_rfl,
      Analysis.iterPartial_const _ (k :: v') (List.cons_ne_nil _ _)]
    simp only [add_zero]
    rcases v' with _ | ⟨k', v''⟩
    · have hqd : Differentiable ℝ qt := hqs.differentiable (by simp)
      have hPd : Differentiable ℝ (fun y ↦ s * iteratedPartialDeriv [i] X y) :=
        hP.differentiable (by simp)
      have hp0d : Differentiable ℝ (iteratedPartialDeriv [0] X) :=
        (contDiff_top_iteratedPartialDeriv hXs [0]).differentiable (by simp)
      have hp1d : Differentiable ℝ (iteratedPartialDeriv [1] X) :=
        (contDiff_top_iteratedPartialDeriv hXs [1]).differentiable (by simp)
      have hgs_fun : gradSq X = fun y ↦
          iteratedPartialDeriv [0] X y ^ 2 + iteratedPartialDeriv [1] X y ^ 2 :=
        funext hgs_eq
      have hp0sq : Differentiable ℝ (fun y ↦ iteratedPartialDeriv [0] X y ^ 2) := hp0d.pow 2
      have hp1sq : Differentiable ℝ (fun y ↦ iteratedPartialDeriv [1] X y ^ 2) := hp1d.pow 2
      have hgsd : Differentiable ℝ (gradSq X) := by rw [hgs_fun]; exact hp0sq.add hp1sq
      have hdgs : ∂[k] (gradSq X) y =
          2 * iteratedPartialDeriv [0] X y * iteratedPartialDeriv [k, 0] X y +
          2 * iteratedPartialDeriv [1] X y * iteratedPartialDeriv [k, 1] X y := by
        rw [hgs_fun, Analysis.partialDeriv_add hp0sq hp1sq,
          Analysis.partialDeriv_pow hp0d, Analysis.partialDeriv_pow hp1d]
        norm_num
        rfl
      have hdgsb : |∂[k] (gradSq X) y| ≤ 4 * (2 * γ + CX) * (CX * ℓ') := by
        rw [hdgs]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
        have t1 := mul_le_mul (hX1 0 y hyS) (hX2 k 0 y hyS) (abs_nonneg _) hB1nn
        have t2 := mul_le_mul (hX1 1 y hyS) (hX2 k 1 y hyS) (abs_nonneg _) hB1nn
        linarith only [t1, t2]
      have hZ : ∂[k] (fun z ↦ qt z * gradSq X z) y = 0 := by
        have hev : (fun z ↦ qt z * gradSq X z) =ᶠ[nhds y] fun _ ↦ (1 : ℝ) := by
          refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ ?_
          have hz9 := hgs9 z (hUS hz)
          change qt z * gradSq X z = 1
          rw [hqV z hz, inv_mul_cancel₀ (by linarith only [hz9] : gradSq X z ≠ 0)]
        unfold PDE.partialDeriv
        rw [hev.fderiv_eq]; simp
      have hZ' : 0 = ∂[k] qt y * gradSq X y + qt y * ∂[k] (gradSq X) y := by
        have := congrFun (PDE.Analysis.partialDeriv_mul_eq hqd hgsd k) y
        rw [hZ] at this
        simpa using this
      have hdqt : |∂[k] qt y| ≤ 9 * (|qt y| * |∂[k] (gradSq X) y|) := by
        have e1 : ∂[k] qt y =
            -(qt y * ∂[k] (gradSq X) y) / gradSq X y := by
          field_simp; linarith only [hZ']
        rw [e1, abs_div, abs_neg, abs_mul, abs_of_pos hGpos, div_le_iff₀ hGpos]
        have h0 : 0 ≤ |qt y| * |∂[k] (gradSq X) y| := by positivity
        nlinarith only [h0, hG]
      have hdP : ∂[k] (fun y ↦ s * iteratedPartialDeriv [i] X y) y =
          s * iteratedPartialDeriv [k, i] X y := by
        rw [Analysis.partialDeriv_const_mul]; rfl
      have hdPb : |∂[k] (fun y ↦ s * iteratedPartialDeriv [i] X y) y| ≤ CX * ℓ' := by grind
      have hPb : |s * iteratedPartialDeriv [i] X y| ≤ 2 * γ + CX := by grind
      change |∂[k] (fun y ↦ qt y * (s * iteratedPartialDeriv [i] X y)) y| ≤ _
      rw [congrFun (PDE.Analysis.partialDeriv_mul_eq hqd hPd k) y]
      show |∂[k] qt y * (s * iteratedPartialDeriv [i] X y) +
          qt y * ∂[k] (fun y ↦ s * iteratedPartialDeriv [i] X y) y| ≤ _
      have halg := abs_mul_add_mul_le_of_abs_le _ _ _ _ _ (2 * γ + CX) (CX * ℓ') hB1nn
          (by positivity)
        hqt9 hPb hdPb hdgsb hdqt
      refine halg.trans ?_
      simp only [List.length_cons, List.length_nil, zero_add, pow_one]
      have h3 := frozen_deviation_aux_first_order_le hγ hCX hℓ
      have h4 : 1305 * ((γ + CX) ^ 3 * ℓ') ≤
          (2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' ^ 2 * lam := by
        have hll1 : (γ + CX) ^ 3 * ℓ' ≤ (γ + CX) ^ 3 * ℓ' ^ 2 * lam := by
          have : ℓ' ≤ ℓ' ^ 2 * lam := by nlinarith only [hlamℓ, hℓ]
          have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (γ + CX) ^ 3)
          linarith only [this]
        have hK' := mul_le_mul_of_nonneg_right hKey (by linarith only [hlam] : (0 : ℝ) ≤ lam)
        nlinarith only [hll1, hK', hK0, hlam]
      exact h3.trans h4
    · have hA : ∀ u : List (Fin 2), u.length ≤ j → ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
          |iteratedPartialDeriv u qt z| ≤ Qt * (γ + CX) ^ et :=
            fun u hu z hz ↦ hqB u (hu.trans hj) z hz
      have hB : ∀ u : List (Fin 2), u.length ≤ j → ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
          |iteratedPartialDeriv u (fun y ↦ s * iteratedPartialDeriv [i] X y) z| ≤ 2 * γ + CX := by
        intro u _ z hz
        rw [Analysis.iterPartial_const_mul, abs_mul, hs, one_mul, ← Analysis.iterPartial_append]
        exact hXb (u ++ [i]) (by simp) z (hUS hz)
      have hprod := abs_iteratedPartialDeriv_mul_le (Metric.ball (0 : R2) (3 / 2 * ℓ')) j qt
        (fun y ↦ s * iteratedPartialDeriv [i] X y) (Qt * (γ + CX) ^ et) (2 * γ + CX) hqs hP hA hB
        (k :: k' :: v'') hv y hy
      refine hprod.trans ?_
      have hlen : 2 ≤ (k :: k' :: v'').length := by simp
      have h2j : (2 : ℝ) ^ j ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) hj
      have hpow3 : (γ + CX) ^ (et + 1) ≤ (γ + CX) ^ (et + 3) := pow_le_pow_right₀ hb1 (by omega)
      have h4 : (1 : ℝ) ≤ ℓ' ^ 2 * lam ^ (k :: k' :: v'').length := by
        have : lam ^ 2 ≤ lam ^ (k :: k' :: v'').length := pow_le_pow_right₀ hlam hlen
        nlinarith only [this, hlamℓ, hℓ, hlam]
      calc 2 ^ j * (Qt * (γ + CX) ^ et) * (2 * γ + CX)
          ≤ 2 ^ imax * (Qt * (γ + CX) ^ et) * (2 * (γ + CX)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2j (by positivity)) hB1 hB1nn (by positivity)
        _ = (2 ^ (imax + 1) * Qt) * (γ + CX) ^ (et + 1) := by ring
        _ ≤ (2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) :=
            mul_le_mul (by linarith only []) hpow3 (by positivity) hcoef0
        _ = (2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * 1 := by ring
        _ ≤ (2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) *
              (ℓ' ^ 2 * lam ^ (k :: k' :: v'').length) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring

/-- The main term of the frozen comparison, `g/(N l)` times that deviation, is smooth with
derivatives of order at most `j` bounded by `2 ^ j G0/(N l)` times the bound of
`abs_iteratedPartialDeriv_frozen_deviation_le`. -/
private theorem abs_iteratedPartialDeriv_frozen_main_term_le (imax : ℕ) (Qt : ℝ) (et : ℕ)
    (hQt : 0 ≤ Qt) (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ') (qt : R2 → ℝ)
    (hqs : ContDiff ℝ (⊤ : ℕ∞) qt)
    (hqV : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (gradSq X y)⁻¹)
    (hqB : ∀ w : List (Fin 2), w.length ≤ imax →
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), |iteratedPartialDeriv w qt y| ≤ Qt * (γ + CX) ^ et)
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (G0 lam : ℝ)
    (hE : EnvHyp g ℓ' G0 lam (N * l) imax) (j : ℕ) (hj : j ≤ imax) (s : ℝ)
    (hs : |s| = 1) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ g y / (N * l) * (qt y * (s * iteratedPartialDeriv [i] X y) -
          s * iteratedPartialDeriv [i] X 0 * (gradSq X 0)⁻¹)) ∧
    ∀ w : List (Fin 2), w.length ≤ j → ∀ y,
      |iteratedPartialDeriv w (fun y ↦ g y / (N * l) * (qt y * (s * iteratedPartialDeriv [i] X y) -
          s * iteratedPartialDeriv [i] X 0 * (gradSq X 0)⁻¹)) y| ≤
        2 ^ j * (G0 / (N * l)) * ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' ^ 2) *
          lam ^ j := by
  obtain ⟨hXs, -, -, -, -⟩ := phase_derivative_bounds X M γ CX ℓ' h
  have hT := abs_iteratedPartialDeriv_frozen_deviation_le imax Qt et hQt X M γ CX ℓ'
      h qt hqs hqV hqB
      lam hE.one_le_lam
    hE.lam_ell j hj s hs i
  have hℓ := h.ℓ'_pos
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hG0 := hE.G0_nonneg
  have hlam1 := hE.one_le_lam
  have hgt : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ g y / (N * l)) := hE.smooth.div_const _
  have hgt_eq : (fun y ↦ g y / (N * l)) = fun y ↦ (1 / (N * l)) * g y := by grind
  have hgb : ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun y ↦ g y / (N * l)) y| ≤ G0 / (N * l) * lam ^ u.length := by
    intro u hu y
    have hb := hE.bound u.length hu
    have h1 := Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) hb u le_rfl y
    rw [hgt_eq, Analysis.iterPartial_const_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (N * l))]
    calc 1 / (N * l) * |iteratedPartialDeriv u g y| ≤ 1 / (N * l) * (G0 * lam ^ u.length) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = G0 / (N * l) * lam ^ u.length := by ring
  have hPi : ContDiff ℝ (⊤ : ℕ∞) (iteratedPartialDeriv [i] X) :=
    contDiff_top_iteratedPartialDeriv hXs [i]
  have hTs : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ qt y * (s * iteratedPartialDeriv [i] X y) -
      s * iteratedPartialDeriv [i] X 0 * (gradSq X 0)⁻¹) :=
    (hqs.mul (contDiff_const.mul hPi)).sub contDiff_const
  have hMs := hgt.mul hTs
  refine ⟨hMs, ?_⟩
  have htsM : tsupport (fun y ↦ g y / (N * l) * (qt y * (s * iteratedPartialDeriv [i] X y) -
      s * iteratedPartialDeriv [i] X 0 * (gradSq X 0)⁻¹)) ⊆ Metric.ball (0 : R2) (3 / 2 * ℓ') := by
    refine (tsupport_mul_subset_left (f := fun y ↦ g y / (N * l))).trans ?_
    rw [hgt_eq]
    refine (tsupport_mul_subset_right (f := fun _ : R2 ↦ 1 / (N * l)) (g := g)).trans ?_
    exact hE.supp.trans (Metric.ball_subset_ball (by linarith only [hℓ]))
  intro w hw y
  by_cases hy : y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ')
  · have hgs' := contDiff_infty.mp hgt
    have hTs' := contDiff_infty.mp hTs
    have hM : ∀ u v : List (Fin 2), u.length + v.length ≤ w.length →
        ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv u (fun y ↦ g y / (N * l)) z| *
          |iteratedPartialDeriv v (fun y ↦ qt y * (s * iteratedPartialDeriv [i] X y) -
            s * iteratedPartialDeriv [i] X 0 * (gradSq X 0)⁻¹) z| ≤
          G0 / (N * l) * ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' ^ 2) *
              lam ^ j := by
      intro u v huv z hz
      have h1 := hgb u (by omega) z
      have h2 := hT v (by omega) z hz
      have h3 : lam ^ u.length * lam ^ v.length ≤ lam ^ j := by
        rw [← pow_add]; exact pow_le_pow_right₀ hlam1 (by omega)
      calc |iteratedPartialDeriv u (fun y ↦ g y / (N * l)) z| *
            |iteratedPartialDeriv v (fun y ↦ qt y * (s * iteratedPartialDeriv [i] X y) -
              s * iteratedPartialDeriv [i] X 0 * (gradSq X 0)⁻¹) z|
          ≤ (G0 / (N * l) * lam ^ u.length) *
              ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' ^ 2 * lam ^ v.length) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = G0 / (N * l) * ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' ^ 2) *
              (lam ^ u.length * lam ^ v.length) := by ring
        _ ≤ G0 / (N * l) * ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' ^ 2) *
            lam ^ j :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    have hsp := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod
        (Metric.ball (0 : R2) (3 / 2 * ℓ')) w _ _ _
      (hgs' w.length) (hTs' w.length) hM y hy
    refine hsp.trans ?_
    have h2 : (2 : ℝ) ^ w.length ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hw
    have h0 : 0 ≤ G0 / (N * l) * ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' ^ 2) *
        lam ^ j := by
      positivity
    nlinarith only [h2, h0]
  · rw [iteratedPartialDeriv_eq_zero_of_notMem htsM w hy, abs_zero]
    positivity

/-- The tail `∑_{1 ≤ k ≤ K} a k` of an amplitude series whose terms are smooth, supported in the
support of `g` (inside the ball of radius `ℓ'`), and obey the size bounds of
`exists_cnormOnC_parA_le` on the ball of radius `2 * ℓ'`: its real and imaginary parts are smooth,
supported in the support of `g`, and have `i`-th partial derivatives at most `K` times the bound of
the first term. -/
theorem frozen_bound_tail_of_amp (imax : ℕ) {C₁ γ CX ℓ' N G0 lam : ℝ} {e₁ l : ℕ} (g : R2 → ℝ)
    (a : ℕ → R2 → ℂ) (hC₁ : 0 ≤ C₁) (hγ : 1 ≤ γ) (hCX : 0 < CX) (hℓ : 0 < ℓ')
    (hN : 1 ≤ N) (hl : 1 ≤ l)
    (hG0 : 0 ≤ G0) (hlam1 : 1 ≤ lam) (hlamN : lam ≤ N * l)
    (hgsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    (hA : ∀ k, ContDiff ℝ ∞ (fun x ↦ (a k x).re) ∧ ContDiff ℝ ∞ (fun x ↦ (a k x).im) ∧
      tsupport (fun x ↦ (a k x).re) ⊆ tsupport g ∧ tsupport (fun x ↦ (a k x).im) ⊆ tsupport g)
    (hak : ∀ j k : ℕ, j + 2 * k ≤ imax → cnormOnC (Metric.ball (0 : R2) (2 * ℓ')) j (a k) ≤
      ENNReal.ofReal (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j)))
    (i K : ℕ) (hiK : i + 2 * K ≤ imax) :
    (ContDiff ℝ ∞ (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1), (a k x).re) ∧
     ContDiff ℝ ∞ (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1), (a k x).im) ∧
     tsupport (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1), (a k x).re) ⊆ tsupport g ∧
     tsupport (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1), (a k x).im) ⊆ tsupport g) ∧
    ∀ w : List (Fin 2), w.length ≤ i → ∀ x,
      |iteratedPartialDeriv w (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1), (a k x).re) x| ≤
          K * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ i)) ∧
      |iteratedPartialDeriv w (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1), (a k x).im) x| ≤
          K * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ i)) := by
  have hN0 : 0 < N := by linarith only [hN]
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl : 0 < N * l := by nlinarith only [hN0, hl1]
  have hlam0 : 0 ≤ lam := by linarith only [hlam1]
  have hq0 : 0 ≤ lam / (N * l) := div_nonneg hlam0 hNl.le
  have hq1 : lam / (N * l) ≤ 1 := (div_le_one hNl).2 hlamN
  have hB0 : 0 ≤ C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ i) := by
    positivity
  have hball : tsupport g ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    hgsupp.trans (Metric.ball_subset_ball (by linarith only [hℓ]))
  have hzero : ∀ y, y ∉ tsupport g →
      (∑ k ∈ Finset.Ico 1 (K + 1), (a k y).re) = 0 ∧
      (∑ k ∈ Finset.Ico 1 (K + 1), (a k y).im) = 0 := by
    intro y hy
    constructor
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      exact image_eq_zero_of_notMem_tsupport (f := fun x ↦ (a k x).re)
        (fun hx ↦ hy ((hA k).2.2.1 hx))
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      exact image_eq_zero_of_notMem_tsupport (f := fun x ↦ (a k x).im)
        (fun hx ↦ hy ((hA k).2.2.2 hx))
  refine ⟨⟨ContDiff.sum fun k _ ↦ (hA k).1, ContDiff.sum fun k _ ↦ (hA k).2.1,
    tsupport_subset_tsupport_of_eq_zero fun y hy ↦ (hzero y hy).1,
    tsupport_subset_tsupport_of_eq_zero fun y hy ↦ (hzero y hy).2⟩, ?_⟩
  have hk : ∀ k ∈ Finset.Ico 1 (K + 1), ∀ w : List (Fin 2), w.length ≤ i → ∀ x,
      |iteratedPartialDeriv w (fun x ↦ (a k x).re) x| ≤
          C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ i) ∧
      |iteratedPartialDeriv w (fun x ↦ (a k x).im) x| ≤
          C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ i) := by
    intro k hk w hw x
    obtain ⟨hk1, hkK⟩ := Finset.mem_Ico.1 hk
    have hbd := hak i k (by omega)
    have hle : C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ i) ≤
        C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ i) := by
      have hp : (lam / (N * l)) ^ k ≤ lam / (N * l) := by
        calc (lam / (N * l)) ^ k ≤ (lam / (N * l)) ^ 1 := pow_le_pow_of_le_one hq0 hq1 hk1
          _ = lam / (N * l) := pow_one _
      have h1 : G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ i ≤
          G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ i := by
        have : 0 ≤ G0 / (N * l) ^ 2 := by positivity
        have : 0 ≤ lam ^ i := by positivity
        have := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ G0 / (N * l) ^ 2 * lam ^ i)
        nlinarith only [this]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hbd' := hbd.trans (ENNReal.ofReal_le_ofReal hle)
    obtain ⟨h1, h2, h3, h4⟩ := hA k
    have hre_eq : Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) i
        (fun x ↦ (a k x).re) = Analysis.cnorm i (fun x ↦ (a k x).re) :=
      Analysis.cnormOn_eq_cnorm_of_tsupport_subset (h3.trans hball)
    have him_eq : Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) i
        (fun x ↦ (a k x).im) = Analysis.cnorm i (fun x ↦ (a k x).im) :=
      Analysis.cnormOn_eq_cnorm_of_tsupport_subset (h4.trans hball)
    unfold cnormOnC at hbd'
    rw [max_le_iff, hre_eq, him_eq] at hbd'
    exact ⟨Analysis.abs_iterPartial_le_of_cnorm_le hB0 hbd'.1 w hw x,
      Analysis.abs_iterPartial_le_of_cnorm_le hB0 hbd'.2 w hw x⟩
  intro w hw x
  constructor
  · rw [Analysis.iterPartial_finset_sum _ _ (fun k _ ↦ (hA k).1) w]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.Ico 1 (K + 1), |iteratedPartialDeriv w (fun x ↦ (a k x).re) x|
        ≤ ∑ _ ∈ Finset.Ico 1 (K + 1),
          C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ i) :=
          Finset.sum_le_sum fun k hk' ↦ (hk k hk' w hw x).1
      _ = K * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ i)) := by norm_num
  · rw [Analysis.iterPartial_finset_sum _ _ (fun k _ ↦ (hA k).2.1) w]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.Ico 1 (K + 1), |iteratedPartialDeriv w (fun x ↦ (a k x).im) x|
        ≤ ∑ _ ∈ Finset.Ico 1 (K + 1),
          C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ i) :=
          Finset.sum_le_sum fun k hk' ↦ (hk k hk' w hw x).2
      _ = K * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ i)) := by norm_num

/-- The tail `∑_{1 ≤ k ≤ K} parA k` of the amplitudes is smooth, supported in the envelope, with
derivatives at most `K C₁ (γ + CX) ^ e₁ G0/(N l)² (λ/(N l)) λ ^ i`. -/
private theorem frozen_bound_tail_of_parA (imax : ℕ) (C₁ : ℝ) (e₁ : ℕ) (hC₁ : 0 ≤ C₁)
    (hak : ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
        EnvHyp g ℓ' G0 lam (N * l) imax → ∀ j k : ℕ, j + 2 * k ≤ imax →
          cnormOnC (Metric.ball (0 : R2) (2 * ℓ')) j (parA N (phiL l X) g k) ≤
            ENNReal.ofReal (C₁ * (γ + CX) ^ e₁ *
              (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j)))
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (G0 lam : ℝ) (hE : EnvHyp g ℓ' G0 lam (N * l) imax)
    (i K : ℕ) (hiK : i + 2 * K ≤ imax) :
    (ContDiff ℝ ∞ (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l X) g k x).re) ∧
     ContDiff ℝ ∞ (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l X) g k x).im) ∧
     tsupport (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l X) g k x).re) ⊆ tsupport g ∧
     tsupport (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l X) g k x).im) ⊆ tsupport g) ∧
    ∀ w : List (Fin 2), w.length ≤ i → ∀ x,
      |iteratedPartialDeriv w (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1),
          (parA N (phiL l X) g k x).re) x| ≤
          K * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ i)) ∧
      |iteratedPartialDeriv w (fun x ↦ ∑ k ∈ Finset.Ico 1 (K + 1),
          (parA N (phiL l X) g k x).im) x| ≤
          K * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ i)) :=
  frozen_bound_tail_of_amp imax g (fun k ↦ parA N (phiL l X) g k) hC₁ h.one_le_γ
          h.CX_pos h.ℓ'_pos hN hl
    hE.G0_nonneg hE.one_le_lam hE.lam_le hE.supp
    (fun k ↦ contDiff_parA_re_im X M γ CX ℓ' h N hN l hl g hE.smooth hE.supp k)
    (hak X M γ CX ℓ' h N hN l hl g G0 lam hE) i K hiK

/-- Identities that rewrite the leading amplitude `parA 0` and the frozen velocity in terms of
`g/(N l)`, `qt` and the gradient of `X` at the origin. -/
theorem parA_zero_uFr_identities (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    (qt : R2 → ℝ) (hqV : ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (gradSq X y)⁻¹) :
    (∀ y (P : ℝ), -(N * l * (parA N (phiL l X) g 0 y).re) * P = g y / (N * l) * (qt y * P)) ∧
    (∀ y, (parA N (phiL l X) g 0 y).im = 0) ∧
    (∀ y, (g y / ‖(l : ℝ) • (N • gradV X 0)‖ ^ 2) * (perp ((l : ℝ) • (N • gradV X 0))) 0 =
        g y / (N * l) * ((-1) * iteratedPartialDeriv [1] X 0 * (gradSq X 0)⁻¹)) ∧
    (∀ y, (g y / ‖(l : ℝ) • (N • gradV X 0)‖ ^ 2) * (perp ((l : ℝ) • (N • gradV X 0))) 1 =
        g y / (N * l) * (1 * iteratedPartialDeriv [0] X 0 * (gradSq X 0)⁻¹)) := by
  obtain ⟨hXs, -, -, -, hgs9⟩ := phase_derivative_bounds X M γ CX ℓ' h
  have hℓ := h.ℓ'_pos
  have hN0 : 0 < N := by linarith only [hN]
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith only [hl1]
  have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
  have h0S : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.mem_ball_self (by linarith only [hℓ])
  have hgs0 : 0 < gradSq X 0 := by linarith only [hgs9 0 h0S]
  have hpdφ : ∀ (k : Fin 2) (y : R2), pd k (phiL l X) y = l * pd k X y := by
    intro k y
    unfold pd
    have : fderiv ℝ (phiL l X) y = (l : ℝ) • fderiv ℝ X y := by
      unfold phiL; exact fderiv_const_mul (hXd y) (l : ℝ)
    rw [this]; rfl
  have hgsφ : ∀ y, gradSq (phiL l X) y = (l : ℝ) ^ 2 * gradSq X y := by
    intro y; unfold gradSq; rw [hpdφ 0 y, hpdφ 1 y]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y P
    by_cases hg0 : g y = 0
    · change -(N * l * (-((g y : ℂ) / ((N ^ 2 * gradSq (phiL l X) y : ℝ) : ℂ))).re) * P = _
      rw [hg0]; simp
    · have hyT : y ∈ tsupport g := subset_tsupport _ (Function.mem_support.2 hg0)
      have hyU : y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ') :=
        (hsupp.trans (Metric.ball_subset_ball (by linarith only [hℓ]))) hyT
      have hyS : y ∈ Metric.ball (0 : R2) (2 * ℓ') :=
        (hsupp.trans (Metric.ball_subset_ball (by linarith only [hℓ]))) hyT
      have hgs : 0 < gradSq X y := by linarith only [hgs9 y hyS]
      change -(N * l * (-((g y : ℂ) / ((N ^ 2 * gradSq (phiL l X) y : ℝ) : ℂ))).re) * P = _
      rw [Complex.neg_re, Complex.div_ofReal_re, Complex.ofReal_re, hgsφ y, hqV y hyU]
      field_simp
  · intro y
    change (-((g y : ℂ) / ((N ^ 2 * gradSq (phiL l X) y : ℝ) : ℂ))).im = 0
    rw [Complex.neg_im, Complex.div_ofReal_im, Complex.ofReal_im]; simp
  · intro y
    have hn : ‖(l : ℝ) • (N • gradV X 0)‖ ^ 2 = ((l : ℝ) * N) ^ 2 * gradSq X 0 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0, abs_of_pos hN0,
        EuclideanSpace.norm_eq, mul_pow, mul_pow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp [gradV, e, Fin.sum_univ_two, gradSq, pd]
      ring
    rw [hn]
    simp only [Fin.isValue, perp, gradV, e, smul_add, PiLp.add_apply, PiLp.smul_apply, ne_eq,
        one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul, mul_zero,
        PiLp.single_eq_same, mul_one, zero_add, neg_smul, zero_ne_one, add_zero, PiLp.neg_apply,
        mul_neg, neg_mul, one_mul, neg_inj]
    have : iteratedPartialDeriv [1] X 0 = pd 1 X 0 := rfl
    rw [this]; field_simp
  · intro y
    have hn : ‖(l : ℝ) • (N • gradV X 0)‖ ^ 2 = ((l : ℝ) * N) ^ 2 * gradSq X 0 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0, abs_of_pos hN0,
        EuclideanSpace.norm_eq, mul_pow, mul_pow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp [gradV, e, Fin.sum_univ_two, gradSq, pd]
      ring
    rw [hn]
    simp only [Fin.isValue, perp, gradV, e, smul_add, PiLp.add_apply, PiLp.smul_apply, ne_eq,
        one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul, mul_zero,
        PiLp.single_eq_same, mul_one, zero_add, neg_smul, zero_ne_one, add_zero,
        PiLp.neg_apply, neg_zero, one_mul]
    have : iteratedPartialDeriv [0] X 0 = pd 0 X 0 := rfl
    rw [this]; field_simp

/-- `C^j` bound for a sum of three smooth functions from bounds on each. -/
theorem cnorm_add_add_le {j : ℕ} {A B C : R2 → ℝ} {a b c : ℝ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hB : ContDiff ℝ (⊤ : ℕ∞) B) (hC : ContDiff ℝ (⊤ : ℕ∞) C)
    (ha : ∀ w : List (Fin 2), w.length ≤ j → ∀ y, |iteratedPartialDeriv w A y| ≤ a)
    (hb0 : 0 ≤ b) (hb : Analysis.cnorm j B ≤ ENNReal.ofReal b)
    (hc0 : 0 ≤ c) (hc : Analysis.cnorm j C ≤ ENNReal.ofReal c) :
    Analysis.cnorm j (fun y ↦ A y + (B y + C y)) ≤ ENNReal.ofReal (a + b + c) := by
  refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ ?_
  have hA' := contDiff_infty.mp hA w.length
  have hB' := contDiff_infty.mp hB w.length
  have hC' := contDiff_infty.mp hC w.length
  rw [Analysis.iterPartial_add hA' (hB'.add hC') w le_rfl,
      Analysis.iterPartial_add hB' hC' w le_rfl]
  refine (abs_add_le _ _).trans ?_
  have h1 := ha w hw y
  have h2 :=
    (abs_add_le _ _).trans (add_le_add (Analysis.abs_iterPartial_le_of_cnorm_le hb0 hb w hw y)
    (Analysis.abs_iterPartial_le_of_cnorm_le hc0 hc w hw y))
  linarith only [h1, h2]

/-- `C^j` bound for a sum of two smooth functions from bounds on each. -/
theorem cnorm_add_le_ofReal {j : ℕ} {B C : R2 → ℝ} {b c : ℝ}
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) (hC : ContDiff ℝ (⊤ : ℕ∞) C)
    (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hb : Analysis.cnorm j B ≤ ENNReal.ofReal b)
    (hc : Analysis.cnorm j C ≤ ENNReal.ofReal c) :
    Analysis.cnorm j (fun y ↦ B y + C y) ≤ ENNReal.ofReal (b + c) := by
  refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ ?_
  have hB' := contDiff_infty.mp hB w.length
  have hC' := contDiff_infty.mp hC w.length
  rw [Analysis.iterPartial_add hB' hC' w le_rfl]
  exact (abs_add_le _ _).trans (add_le_add (Analysis.abs_iterPartial_le_of_cnorm_le hb0 hb w hw y)
    (Analysis.abs_iterPartial_le_of_cnorm_le hc0 hc w hw y))

/-- Final arithmetic of the frozen bound: three bounds of the forms `CM PM Z ℓ²`, `CR PR Z q`,
`C2 P2 Z q` sum to at most `(CM + CR + C2) P Z (ℓ² + q)`. -/
theorem three_bounds_add_le {a b c CM CR C2 P PM PR P2 Z ℓ2 q : ℝ}
    (hCM : 0 ≤ CM) (hCR : 0 ≤ CR) (hC2 : 0 ≤ C2) (hZ : 0 ≤ Z) (hℓ2 : 0 ≤ ℓ2) (hq : 0 ≤ q)
    (hPM : PM ≤ P) (hPR : PR ≤ P) (hP2 : P2 ≤ P) (hPM0 : 0 ≤ PM)
    (ha : a ≤ CM * PM * Z * ℓ2) (hb : b ≤ CR * PR * Z * q) (hc : c ≤ C2 * P2 * Z * q) :
    a + b + c ≤ (CM + CR + C2) * P * (Z * (ℓ2 + q)) := by
  have h1 : CM * PM * Z * ℓ2 ≤ CM * P * Z * ℓ2 := by
    have := mul_le_mul_of_nonneg_left hPM hCM
    have h0 : 0 ≤ Z * ℓ2 := mul_nonneg hZ hℓ2
    nlinarith only [this, h0]
  have h2 : CR * PR * Z * q ≤ CR * P * Z * q := by
    have := mul_le_mul_of_nonneg_left hPR hCR
    have h0 : 0 ≤ Z * q := mul_nonneg hZ hq
    nlinarith only [this, h0]
  have h3 : C2 * P2 * Z * q ≤ C2 * P * Z * q := by
    have := mul_le_mul_of_nonneg_left hP2 hC2
    have h0 : 0 ≤ Z * q := mul_nonneg hZ hq
    nlinarith only [this, h0]
  have hP : 0 ≤ P := hPM0.trans hPM
  have h4 : 0 ≤ CM * P * Z * q := by positivity
  have h5 : 0 ≤ (CR + C2) * P * Z * ℓ2 := by positivity
  nlinarith only [ha, hb, hc, h1, h2, h3, h4, h5]

/-- The main-term step of `exists_cnormV_wS_vC_le`: `2 ^ j ≤ 2 ^ imax` in the bound of the frozen
deviation. -/
private theorem cnormV_wS_vC_aux_main_le {imax j et : ℕ} {Qt γ CX ℓ' G0 L lam : ℝ}
    (hj : j ≤ imax) (hQt : 0 ≤ Qt) (hγ : 1 ≤ γ) (hCX : 0 < CX) (hG0 : 0 ≤ G0) (hL : 0 < L)
    (hlam0 : 0 ≤ lam) :
    2 ^ j * (G0 / L) * ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' ^ 2) *
      lam ^ j ≤
      (2 ^ imax * (2 ^ (imax + 1) * Qt + 2000)) * (γ + CX) ^ (et + 3) *
        (G0 / L * lam ^ j) * ℓ' ^ 2 := by
  have hb1 : 1 ≤ γ + CX := by linarith only [hγ, hCX]
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) hj
  have h0 : 0 ≤ (G0 / L) * ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' ^ 2) *
      lam ^ j := by
    positivity
  have := mul_le_mul_of_nonneg_right h2j h0
  calc 2 ^ j * (G0 / L) *
        ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' ^ 2) * lam ^ j
      = 2 ^ j * ((G0 / L) *
        ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' ^ 2) * lam ^ j) := by
        linarith
    _ ≤ 2 ^ imax * ((G0 / L) *
        ((2 ^ (imax + 1) * Qt + 2000) * (γ + CX) ^ (et + 3) * ℓ' ^ 2) * lam ^ j) :=
        this
    _ = _ := by ring

/-- The tail step of `exists_cnormV_wS_vC_le`: the bound on the terms `k ≥ 1` of the amplitude
series, multiplied by the phase gradient, has the gain `λ/L`. -/
private theorem cnormV_wS_vC_aux_tail_le {imax j K e₁ : ℕ} {γ CX C₁ G0 L lam : ℝ}
    (hjK : j + 2 * K + 2 ≤ imax) (hγ : 1 ≤ γ) (hCX : 0 < CX) (hC₁ : 0 ≤ C₁) (hG0 : 0 ≤ G0)
    (hL : 0 < L) (hlam0 : 0 ≤ lam) :
    2 ^ j * (2 * γ + CX) * ((j + 1) * (|(-L)| *
      (K * (C₁ * (γ + CX) ^ e₁ * (G0 / L ^ 2 * (lam / L) * lam ^ j))))) ≤
      (2 ^ (imax + 1) * (imax + 1) ^ 2 * C₁) * (γ + CX) ^ (e₁ + 1) * (G0 / L * lam ^ j) *
        (lam / L) := by
  have hb1 : 1 ≤ γ + CX := by linarith only [hγ, hCX]
  have hjI : (j : ℝ) + 1 ≤ imax + 1 := by exact_mod_cast (by omega : j + 1 ≤ imax + 1)
  have hKI : (K : ℝ) ≤ imax + 1 := by exact_mod_cast (by omega : K ≤ imax + 1)
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [abs_neg, abs_of_pos hL]
  have e1 : 2 ^ j * (2 * γ + CX) * ((j + 1) * (L *
      (K * (C₁ * (γ + CX) ^ e₁ * (G0 / L ^ 2 * (lam / L) * lam ^ j))))) =
      (2 ^ j * (j + 1) * K) * ((2 * γ + CX) * (γ + CX) ^ e₁) *
        (C₁ * (G0 / L * lam ^ j) * (lam / L)) := by
    field_simp
  have e2 : (2 ^ (imax + 1) * (imax + 1) ^ 2 * C₁) * (γ + CX) ^ (e₁ + 1) *
      (G0 / L * lam ^ j) * (lam / L) =
      (2 ^ imax * (imax + 1) * (imax + 1)) * ((2 * (γ + CX)) * (γ + CX) ^ e₁) *
        (C₁ * (G0 / L * lam ^ j) * (lam / L)) := by ring
  rw [e1, e2]
  have hA : (2 : ℝ) ^ j * (j + 1) * K ≤ 2 ^ imax * (imax + 1) * (imax + 1) :=
    mul_le_mul (mul_le_mul h2j hjI (by positivity) (by positivity)) hKI (by positivity)
      (by positivity)
  have hB : (2 * γ + CX) * (γ + CX) ^ e₁ ≤ (2 * (γ + CX)) * (γ + CX) ^ e₁ :=
    mul_le_mul_of_nonneg_right (by linarith only [hCX]) (by positivity)
  have hCc : 0 ≤ C₁ * (G0 / L * lam ^ j) * (lam / L) := by positivity
  exact mul_le_mul (mul_le_mul hA hB (by positivity) (by positivity)) le_rfl hCc (by positivity)

/-- The local velocity is close to the frozen plane wave velocity: `wS` and `vC` are at most
`C (γ + CX) ^ e G0/(N l) (ℓ'² + λ/(N l)) λ ^ j` in `C^j` for `j + 2K + 2 ≤ imax`. Compared with
`exists_cnormV_vParts_le` the gain is `ℓ'² + λ/(N l)`. -/
theorem exists_cnormV_wS_vC_le : ∀ imax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHyp g ℓ' G0 lam (N * l) imax →
      ∀ j K : ℕ, j + 2 * K + 2 ≤ imax →
        cnormV j (wS N l X g K) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e * (G0 / (N * l) * (ℓ' ^ 2 + lam / (N * l)) * lam ^ j)) ∧
        cnormV j (vC N l X g K) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e *
            (G0 / (N * l) * (ℓ' ^ 2 + lam / (N * l)) * lam ^ j)) := by
  intro imax
  obtain ⟨C₁, hC₁, e₁, hak⟩ := exists_cnormOnC_parA_le imax
  obtain ⟨Qt, hQt, et, hqt⟩ := exists_smooth_inv_gradSq imax
  obtain ⟨C₂, hC₂, e₂, hsb⟩ := exists_cnormV_vParts_le imax
  refine ⟨2 ^ imax * (2 ^ (imax + 1) * Qt + 2000) + 2 ^ (imax + 1) * (imax + 1) ^ 2 * C₁ + C₂,
    by positivity, (et + 3) + (e₁ + 1) + e₂, ?_⟩
  intro X M γ CX ℓ' h N hN l hl g G0 lam hE j K hjK
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hℓ := h.ℓ'_pos
  have hb1 : 1 ≤ γ + CX := by linarith only [hγ, hCX]
  have hN0 : 0 < N := by linarith only [hN]
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl : 0 < N * l := by nlinarith only [hN0, hl1]
  have hG0 := hE.G0_nonneg
  have hlam1 := hE.one_le_lam
  have hlam0 : 0 ≤ lam := by linarith only [hlam1]
  have hq0 : 0 ≤ lam / (N * l) := div_nonneg hlam0 hNl.le
  obtain ⟨qt, hqs, hqV, hqB⟩ := hqt X M γ CX ℓ' h
  have hM := fun (s : ℝ) (hs : |s| = 1) (i : Fin 2) ↦
    abs_iteratedPartialDeriv_frozen_main_term_le imax Qt et hQt X M γ CX ℓ' h qt hqs hqV hqB N hN l
      hl g G0 lam hE j (by omega) s hs i
  obtain ⟨⟨hreS, himS, hreT, himT⟩, htail⟩ := frozen_bound_tail_of_parA imax C₁ e₁ hC₁ hak
    X M γ CX ℓ' h N hN l hl g G0 lam hE j K (by omega)
  obtain ⟨-, -, hsbQS, hsbQC⟩ := hsb X M γ CX ℓ' h N hN l hl g G0 lam hE j K hjK
  obtain ⟨hI1, hI0, hF0, hF1⟩ :=
    parA_zero_uFr_identities X M γ CX ℓ' h N hN l hl g hE.supp qt hqV
  obtain ⟨hAKre, hAKim, -, -, hAKre_sum, hAKim_sum⟩ :=
    contDiff_parAK_re_im X M γ CX ℓ' h N hN l hl g hE.smooth hE.supp K
  have hsplit_re : ∀ y, (parAK N (phiL l X) g K y).re =
      (parA N (phiL l X) g 0 y).re + ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l X) g k y).re := by
    intro y
    have := congrFun hAKre_sum y
    rw [this, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos K)]
  have hsplit_im : ∀ y, (parAK N (phiL l X) g K y).im =
      ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l X) g k y).im := by
    intro y
    have := congrFun hAKim_sum y
    rw [this, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos K), hI0 y, zero_add]
  have hBT0 : 0 ≤ (K : ℝ) *
      (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ j)) := by
    positivity
  have hRre := fun (s : ℝ) (hs : |s| = 1) (i : Fin 2) ↦
    cnorm_mul_pd_phase_le_of_phaseHyp X M γ CX ℓ' h hreS (hreT.trans hE.supp) hBT0
      (fun w hw x ↦ (htail w hw x).1) (-(N * l)) s hs i
  have hRim := fun (s : ℝ) (hs : |s| = 1) (i : Fin 2) ↦
    cnorm_mul_pd_phase_le_of_phaseHyp X M γ CX ℓ' h himS (himT.trans hE.supp) hBT0
      (fun w hw x ↦ (htail w hw x).2) (-(N * l)) s hs i
  have hs1 : |(1 : ℝ)| = 1 := abs_one
  have hsm1 : |(-1 : ℝ)| = 1 := by norm_num
  have hpd : ∀ (i : Fin 2) (f : R2 → ℝ) (x : R2), pd i f x = iteratedPartialDeriv [i] f x :=
    fun _ _ _ ↦ rfl
  have eQS0 : (fun x ↦ vPerpS N l X g K x 0) =
      fun x ↦ (1 : ℝ) * iteratedPartialDeriv [1] (fun y ↦ (parAK N (phiL l X) g K y).im) x := by
    funext x; unfold vPerpS perpGrad; simp [e, hpd]
  have eQS1 : (fun x ↦ vPerpS N l X g K x 1) =
      fun x ↦ (-1 : ℝ) * iteratedPartialDeriv [0] (fun y ↦ (parAK N (phiL l X) g K y).im) x := by
    funext x; unfold vPerpS perpGrad; simp [e, hpd]
  have eQC0 : (fun x ↦ vPerpC N l X g K x 0) =
      fun x ↦ (-1 : ℝ) * iteratedPartialDeriv [1] (fun y ↦ (parAK N (phiL l X) g K y).re) x := by
    funext x; unfold vPerpC perpGrad; simp [e, hpd]
  have eQC1 : (fun x ↦ vPerpC N l X g K x 1) =
      fun x ↦ (1 : ℝ) * iteratedPartialDeriv [0] (fun y ↦ (parAK N (phiL l X) g K y).re) x := by
    funext x; unfold vPerpC perpGrad; simp [e, hpd]
  have hQS0s : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ vPerpS N l X g K x 0) := by
    rw [eQS0]; exact contDiff_const.mul (contDiff_top_iteratedPartialDeriv hAKim [1])
  have hQS1s : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ vPerpS N l X g K x 1) := by
    rw [eQS1]; exact contDiff_const.mul (contDiff_top_iteratedPartialDeriv hAKim [0])
  have hQC0s : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ vPerpC N l X g K x 0) := by
    rw [eQC0]; exact contDiff_const.mul (contDiff_top_iteratedPartialDeriv hAKre [1])
  have hQC1s : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ vPerpC N l X g K x 1) := by
    rw [eQC1]; exact contDiff_const.mul (contDiff_top_iteratedPartialDeriv hAKre [0])
  have hBQ0 : 0 ≤ C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j) := by positivity
  have hQS0 : Analysis.cnorm j (fun x ↦ vPerpS N l X g K x 0) ≤
      ENNReal.ofReal (C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) := by
    have := hsbQS; unfold cnormV at this; exact le_trans (le_max_left _ _) this
  have hQS1 : Analysis.cnorm j (fun x ↦ vPerpS N l X g K x 1) ≤
      ENNReal.ofReal (C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) := by
    have := hsbQS; unfold cnormV at this; exact le_trans (le_max_right _ _) this
  have hQC0 : Analysis.cnorm j (fun x ↦ vPerpC N l X g K x 0) ≤
      ENNReal.ofReal (C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) := by
    have := hsbQC; unfold cnormV at this; exact le_trans (le_max_left _ _) this
  have hQC1 : Analysis.cnorm j (fun x ↦ vPerpC N l X g K x 1) ≤
      ENNReal.ofReal (C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) := by
    have := hsbQC; unfold cnormV at this; exact le_trans (le_max_right _ _) this
  have hpg0 : ∀ y, (perpGrad X y) 0 = (-1) * iteratedPartialDeriv [1] X y := by
    intro y; unfold perpGrad; simp [e, hpd]
  have hpg1 : ∀ y, (perpGrad X y) 1 = 1 * iteratedPartialDeriv [0] X y := by
    intro y; unfold perpGrad; simp [e, hpd]
  have eWS0 : (fun y ↦ wS N l X g K y 0) = fun y ↦
      g y / (N * l) * (qt y * ((-1) * iteratedPartialDeriv [1] X y) -
        (-1) * iteratedPartialDeriv [1] X 0 * (gradSq X 0)⁻¹) +
      ((-(N * l) * ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l X) g k y).re) *
          ((-1) * iteratedPartialDeriv [1] X y) + vPerpS N l X g K y 0) := by
    funext y
    unfold wS vS vParS
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpg0, hsplit_re y, hF0 y]
    linear_combination hI1 y ((-1) * iteratedPartialDeriv [1] X y)
  have eWS1 : (fun y ↦ wS N l X g K y 1) = fun y ↦
      g y / (N * l) * (qt y * (1 * iteratedPartialDeriv [0] X y) -
        1 * iteratedPartialDeriv [0] X 0 * (gradSq X 0)⁻¹) +
      ((-(N * l) * ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l X) g k y).re) *
          (1 * iteratedPartialDeriv [0] X y) + vPerpS N l X g K y 1) := by
    funext y
    unfold wS vS vParS
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpg1, hsplit_re y, hF1 y]
    linear_combination hI1 y (1 * iteratedPartialDeriv [0] X y)
  have eVC0 : (fun y ↦ vC N l X g K y 0) = fun y ↦
      (-(N * l) * ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l X) g k y).im) *
          ((-1) * iteratedPartialDeriv [1] X y) + vPerpC N l X g K y 0 := by
    funext y
    unfold vC vParC
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpg0, hsplit_im y]
    ring
  have eVC1 : (fun y ↦ vC N l X g K y 1) = fun y ↦
      (-(N * l) * ∑ k ∈ Finset.Ico 1 (K + 1), (parA N (phiL l X) g k y).im) *
          (1 * iteratedPartialDeriv [0] X y) + vPerpC N l X g K y 1 := by
    funext y
    unfold vC vParC
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpg1, hsplit_im y]
    ring
  have hZ0 : 0 ≤ G0 / (N * l) * lam ^ j := by positivity
  have ha := cnormV_wS_vC_aux_main_le (et := et) (ℓ' := ℓ') (by omega : j ≤ imax) hQt hγ hCX hG0
    hNl hlam0
  have hb := cnormV_wS_vC_aux_tail_le (K := K) (e₁ := e₁) hjK hγ hCX hC₁ hG0 hNl hlam0
  have hc : C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j) ≤
      C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * lam ^ j) * (lam / (N * l)) := by linarith
  have hPM : (γ + CX) ^ (et + 3) ≤ (γ + CX) ^ ((et + 3) + (e₁ + 1) + e₂) :=
    pow_le_pow_right₀ hb1 (by omega)
  have hPR : (γ + CX) ^ (e₁ + 1) ≤ (γ + CX) ^ ((et + 3) + (e₁ + 1) + e₂) :=
    pow_le_pow_right₀ hb1 (by omega)
  have hP2 : (γ + CX) ^ e₂ ≤ (γ + CX) ^ ((et + 3) + (e₁ + 1) + e₂) :=
    pow_le_pow_right₀ hb1 (by omega)
  have hfinS :=
    three_bounds_add_le (by positivity : (0 : ℝ) ≤ 2 ^ imax * (2 ^ (imax + 1) * Qt + 2000))
    (by positivity : (0 : ℝ) ≤ 2 ^ (imax + 1) * (imax + 1) ^ 2 * C₁) hC₂ hZ0
      (pow_nonneg hℓ.le 2) hq0
    hPM hPR hP2 (by positivity) ha hb hc
  have ha' : (0 : ℝ) ≤ (2 ^ imax * (2 ^ (imax + 1) * Qt + 2000)) * (γ + CX) ^ (et + 3) *
      (G0 / (N * l) * lam ^ j) * ℓ' ^ 2 := by positivity
  have hfinC :=
    three_bounds_add_le (by positivity : (0 : ℝ) ≤ 2 ^ imax * (2 ^ (imax + 1) * Qt + 2000))
    (by positivity : (0 : ℝ) ≤ 2 ^ (imax + 1) * (imax + 1) ^ 2 * C₁) hC₂ hZ0
      (pow_nonneg hℓ.le 2) hq0
    hPM hPR hP2 (by positivity) ha' hb hc
  rw [zero_add] at hfinC
  have hRb0 : 0 ≤ 2 ^ j * (2 * γ + CX) * ((j + 1) * (|(-(N * l))| *
      (K * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) * lam ^ j))))) := by positivity
  have hS0 := cnorm_add_add_le (hM (-1) hsm1 1).1 (hRre (-1) hsm1 1).1 hQS0s
    (hM (-1) hsm1 1).2 hRb0 (hRre (-1) hsm1 1).2 hBQ0 hQS0
  have hS1 := cnorm_add_add_le (hM 1 hs1 0).1 (hRre 1 hs1 0).1 hQS1s
    (hM 1 hs1 0).2 hRb0 (hRre 1 hs1 0).2 hBQ0 hQS1
  have hC0 := cnorm_add_le_ofReal (hRim (-1) hsm1 1).1 hQC0s hRb0 hBQ0
      (hRim (-1) hsm1 1).2 hQC0
  have hC1 := cnorm_add_le_ofReal (hRim 1 hs1 0).1 hQC1s hRb0 hBQ0 (hRim 1 hs1 0).2 hQC1
  unfold cnormV
  rw [eWS0, eWS1, eVC0, eVC1]
  refine ⟨max_le (hS0.trans (ENNReal.ofReal_le_ofReal ?_))
      (hS1.trans (ENNReal.ofReal_le_ofReal ?_)),
    max_le (hC0.trans (ENNReal.ofReal_le_ofReal ?_)) (hC1.trans (ENNReal.ofReal_le_ofReal ?_))⟩
  · linarith only [hfinS]
  · linarith only [hfinS]
  · linarith only [hfinC]
  · linarith only [hfinC]

end Layer
end BoussinesqBlowup
