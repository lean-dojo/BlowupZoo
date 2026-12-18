/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Layer.Velocity.Expansion
import BoussinesqBlowup.Lit.PotentialTheory

/-!
# The size of the velocity error, Lemma 4.2

Lemma 4.2 of the paper, `exists_cnormV_biotSavart_packet_sub_uK_le`, bounds the Biot–Savart
velocity of the packet minus `uK` in `C^j` by `C (γ + CX) ^ e G0 (2 N l) ^ j (λ/(N l)) ^ (K + 1)`,
so each term of the expansion gains a factor `λ/(N l)`. The proof bounds the amplitudes
(`exists_cnormOnC_parA_le`) and the remainder (`exists_cnorm_rK_le`) and uses the potential theory
of `Lit.potential_theory_R2` (`cnormV_biotSavart_packet_sub_uK_le_cnorm_rK`). `uK_eq_sin_add_cos`
splits `uK` into its sine and cosine parts, `uK = sin (N l X + ϑ) vS + cos (N l X + ϑ) vC`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The case `k = 0` of `exists_abs_iteratedPartialDeriv_parA_re_im_le`. -/
private theorem exists_abs_iteratedPartialDeriv_parA_re_im_le_zero (imax : ℕ) : ∃ C : ℝ,
    0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHyp g ℓ' G0 lam (N * l) imax →
      ∀ w : List (Fin 2), w.length + 2 * 0 ≤ imax → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦ (parA N (phiL l X) g 0 x).re) y| ≤
            C * (γ + CX) ^ e * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ 0) * lam ^ w.length ∧
        |iteratedPartialDeriv w (fun x ↦ (parA N (phiL l X) g 0 x).im) y| ≤
            C * (γ + CX) ^ e * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ 0) * lam ^ w.length := by
  obtain ⟨Qt, hQt0, et, hset⟩ := exists_smooth_inv_gradSq imax
  refine ⟨2 ^ imax * Qt, by positivity, et,
    fun X M γ CX ℓ' h N hN l hl g G0 lam hEnv w hw y _ ↦ ?_⟩
  obtain ⟨qt, hqts, hqtV, hqtB⟩ := hset X M γ CX ℓ' h
  have hℓ := h.ℓ'_pos
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hN0 : 0 < N := by linarith
  have hNne : N ≠ 0 := hN0.ne'
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : 0 < (l : ℝ) := by linarith
  have hlne : (l : ℝ) ≠ 0 := hl0.ne'
  have hG0 := hEnv.G0_nonneg
  have hlam1 := hEnv.one_le_lam
  obtain ⟨hXs, -⟩ := abs_iteratedPartialDeriv_phase_le X M γ CX ℓ' h
  have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
  set V : Set R2 := Metric.ball (0 : R2) (3 / 2 * ℓ')
  have hTV : tsupport g ⊆ V := hEnv.supp.trans (Metric.ball_subset_ball (by linarith))
  have hVS : V ⊆ Metric.ball (0 : R2) (2 * ℓ') := Metric.ball_subset_ball (by linarith)
  have hpos := one_ninth_le_gradSq X M γ CX ℓ' h
  obtain ⟨-, -, hreT, -⟩ :=
    contDiff_parA_re_im X M γ CX ℓ' h N hN l hl g hEnv.smooth hEnv.supp 0
  have hgsφ := gradSq_phiL hXd l
  have hu0V : ∀ z ∈ V, (parA N (phiL l X) g 0 z).re = (-(1 / (N * l) ^ 2)) * (qt z * g z) := by
    intro z hz
    have hne : gradSq X z ≠ 0 := by have := hpos z (hVS hz); linarith
    change (-((g z : ℂ) / ((N ^ 2 * gradSq (phiL l X) z : ℝ) : ℂ))).re = _
    rw [← Complex.ofReal_div, ← Complex.ofReal_neg, Complex.ofReal_re, hgsφ, hqtV z hz]
    field_simp
  have hv0 : (fun x ↦ (parA N (phiL l X) g 0 x).im) = fun _ ↦ (0 : ℝ) := by
    funext z
    change (-((g z : ℂ) / ((N ^ 2 * gradSq (phiL l X) z : ℝ) : ℂ))).im = 0
    rw [← Complex.ofReal_div, ← Complex.ofReal_neg, Complex.ofReal_im]
  have hgb : ∀ v : List (Fin 2), v.length ≤ imax → ∀ z ∈ V,
      |iteratedPartialDeriv v g z| ≤ G0 * lam ^ v.length := by
    intro v hv z _
    have hr : 0 ≤ G0 * lam ^ v.length := by positivity
    exact Analysis.abs_iterPartial_le_of_cnorm_le hr (hEnv.bound v.length hv) v le_rfl z
  have hprod := abs_iteratedPartialDeriv_mul_le_pow V imax qt g (Qt * (γ + CX) ^ et) G0 lam
      hqts hEnv.smooth
    (by positivity) hG0 hlam1 hqtB hgb
  have hRHS : 0 ≤ 2 ^ imax * Qt * (γ + CX) ^ et * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ 0) *
      lam ^ w.length := by positivity
  refine ⟨abs_iterPartial_le_of_eqOn_mul Metric.isOpen_ball hu0V (hreT.trans hTV) w
      (fun z hz ↦ ?_) hRHS y,
    by rw [hv0, Analysis.iterPartial_zero, abs_zero]; exact hRHS⟩
  rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N * l) ^ 2)]
  calc 1 / (N * l) ^ 2 * |iteratedPartialDeriv w (fun z ↦ qt z * g z) z|
      ≤ 1 / (N * l) ^ 2 * (2 ^ imax * (Qt * (γ + CX) ^ et) * G0 * lam ^ w.length) :=
        mul_le_mul_of_nonneg_left (hprod w (by omega) z hz) (by positivity)
    _ = 2 ^ imax * Qt * (γ + CX) ^ et * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ 0) *
          lam ^ w.length := by ring

/-- Induction on `k` for the amplitude bounds: the derivatives of order `w` of the real and
imaginary parts of `parA k` on the ball of radius `2ℓ'` are at most
`C (γ + CX) ^ e G0/(N l)² (λ/(N l)) ^ k λ ^ |w|` while `|w| + 2k ≤ imax`. -/
private theorem exists_abs_iteratedPartialDeriv_parA_re_im_le (imax : ℕ) : ∀ k : ℕ, ∃ C : ℝ,
    0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHyp g ℓ' G0 lam (N * l) imax →
      ∀ w : List (Fin 2), w.length + 2 * k ≤ imax → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦ (parA N (phiL l X) g k x).re) y| ≤
            C * (γ + CX) ^ e * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k) * lam ^ w.length ∧
        |iteratedPartialDeriv w (fun x ↦ (parA N (phiL l X) g k x).im) y| ≤
            C * (γ + CX) ^ e * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k) * lam ^ w.length
  | 0 => exists_abs_iteratedPartialDeriv_parA_re_im_le_zero imax
  | k + 1 => by
      obtain ⟨Qt, hQt0, et, hset⟩ := exists_smooth_inv_gradSq imax
      obtain ⟨C, hC0, e, hC⟩ := exists_abs_iteratedPartialDeriv_parA_re_im_le imax k
      refine ⟨16 * 2 ^ imax * 2 ^ imax * C * Qt, by positivity, e + et + 1,
        fun X M γ CX ℓ' h N hN l hl g G0 lam hEnv w hw y hy ↦ ?_⟩
      obtain ⟨qt, hqts, hqtV, hqtB⟩ := hset X M γ CX ℓ' h
      have hℓ := h.ℓ'_pos
      have hγ := h.one_le_γ
      have hCX := h.CX_pos
      have hN0 : 0 < N := by linarith
      have hNne : N ≠ 0 := hN0.ne'
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
      have hl0 : 0 < (l : ℝ) := by linarith
      have hlne : (l : ℝ) ≠ 0 := hl0.ne'
      have hG0 := hEnv.G0_nonneg
      have hlam1 := hEnv.one_le_lam
      have hlamN := hEnv.lam_le
      obtain ⟨hXs, hXb⟩ := abs_iteratedPartialDeriv_phase_le X M γ CX ℓ' h
      have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
      set S : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
      set V : Set R2 := Metric.ball (0 : R2) (3 / 2 * ℓ')
      have hTV : tsupport g ⊆ V := hEnv.supp.trans (Metric.ball_subset_ball (by linarith))
      have hVS : V ⊆ S := Metric.ball_subset_ball (by linarith)
      have hpos := one_ninth_le_gradSq X M γ CX ℓ' h
      set φl := phiL l X
      have hφs : ContDiff ℝ (⊤ : ℕ∞) φl := contDiff_const.mul hXs
      obtain ⟨huks, hvks, -, -⟩ :=
        contDiff_parA_re_im X M γ CX ℓ' h N hN l hl g hEnv.smooth hEnv.supp k
      obtain ⟨-, -, hreT, himT⟩ :=
        contDiff_parA_re_im X M γ CX ℓ' h N hN l hl g hEnv.smooth hEnv.supp (k + 1)
      set uk : R2 → ℝ := fun x ↦ (parA N φl g k x).re
      set vk : R2 → ℝ := fun x ↦ (parA N φl g k x).im
      have hak : ContDiff ℝ ∞ (parA N φl g k) := by
        have h' : ContDiff ℝ ∞ (fun x ↦ ((uk x : ℝ) : ℂ) + ((vk x : ℝ) : ℂ) * Complex.I) :=
          (Complex.ofRealCLM.contDiff.comp huks).add
            ((Complex.ofRealCLM.contDiff.comp hvks).mul contDiff_const)
        have : parA N φl g k = fun x ↦ ((uk x : ℝ) : ℂ) + ((vk x : ℝ) : ℂ) * Complex.I :=
          funext fun x ↦ (Complex.re_add_im _).symm
        rw [this]; exact h'
      set IHC : ℝ := C * (γ + CX) ^ e * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k) with hIHC
      have hIHC0 : 0 ≤ IHC := by positivity
      have IH := hC X M γ CX ℓ' h N hN l hl g G0 lam hEnv
      have hub : ∀ v : List (Fin 2), v.length ≤ w.length + 2 → ∀ z ∈ S,
          |iteratedPartialDeriv v uk z| ≤ IHC * lam ^ v.length := fun v hv z hz ↦
        (IH v (by omega) z hz).1
      have hvb : ∀ v : List (Fin 2), v.length ≤ w.length + 2 → ∀ z ∈ S,
          |iteratedPartialDeriv v vk z| ≤ IHC * lam ^ v.length := fun v hv z hz ↦
        (IH v (by omega) z hz).2
      set B : ℝ := 2 * (γ + CX) with hB
      have hB1 : 1 ≤ B := by linarith
      have hφ0s : ContDiff ℝ (⊤ : ℕ∞) (pd 0 φl) := contDiff_top_iteratedPartialDeriv hφs [0]
      have hφ1s : ContDiff ℝ (⊤ : ℕ∞) (pd 1 φl) := contDiff_top_iteratedPartialDeriv hφs [1]
      have hlapf : ∀ {f : R2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) (lap f) := by
        intro f hf
        have : lap f = fun z ↦ iteratedPartialDeriv [0, 0] f z + iteratedPartialDeriv [1, 1] f z :=
          funext fun _ ↦ rfl
        rw [this]; exact (contDiff_top_iteratedPartialDeriv hf _).add
            (contDiff_top_iteratedPartialDeriv hf _)
      have hLs : ContDiff ℝ (⊤ : ℕ∞) (lap φl) := hlapf hφs
      obtain ⟨hφib, hLb⟩ := phiL_pd_lap_iterPartial_le (S := S) (B := B) l hXs fun u hu z hz ↦
        (hXb u hu z hz).trans (by linarith)
      set RT : R2 → ℝ := fun z ↦
          lap uk z + (-2) * N * (pd 0 φl z * pd 0 vk z + pd 1 φl z * pd 1 vk z)
          + (-1) * N * (vk z * lap φl z) with hRT
      set IT : R2 → ℝ := fun z ↦ lap vk z + 2 * N * (pd 0 φl z * pd 0 uk z + pd 1 φl z * pd 1 uk z)
          + 1 * N * (uk z * lap φl z) with hIT
      have hRTeq : ∀ z, (parT N φl (parA N φl g k) z).re = RT z := fun z ↦ by
        rw [(parT_re_im N φl hak z).1, hRT]; ring
      have hITeq : ∀ z, (parT N φl (parA N φl g k) z).im = IT z := fun z ↦ by
        rw [(parT_re_im N φl hak z).2, hIT]; ring
      have hRTs : ContDiff ℝ (⊤ : ℕ∞) RT := by
        rw [hRT]
        exact ((hlapf huks).add (contDiff_const.mul
            ((hφ0s.mul (contDiff_top_iteratedPartialDeriv hvks [0])).add
          (hφ1s.mul (contDiff_top_iteratedPartialDeriv hvks [1]))))).add (contDiff_const.mul
            (hvks.mul hLs))
      have hITs : ContDiff ℝ (⊤ : ℕ∞) IT := by
        rw [hIT]
        exact ((hlapf hvks).add (contDiff_const.mul
            ((hφ0s.mul (contDiff_top_iteratedPartialDeriv huks [0])).add
          (hφ1s.mul (contDiff_top_iteratedPartialDeriv huks [1]))))).add (contDiff_const.mul
            (huks.mul hLs))
      set ART : ℝ := IHC * (N * l) * lam * (8 * 2 ^ w.length * B) with hART
      have hART0 : 0 ≤ ART := by positivity
      have hRTb := abs_iteratedPartialDeriv_parT_expr_le S w.length N l lam IHC B (-2) (-1) uk vk
          (pd 0 φl) (pd 1 φl)
        (lap φl) huks hvks hφ0s hφ1s hLs hN hl1 hlam1 hlamN hIHC0 hB1 (by norm_num) (by norm_num)
        hub (fun v hv z hz ↦ hvb v (by omega) z hz) (fun v _ ↦ hφib 0 v) (fun v _ ↦ hφib 1 v)
          (fun v _ ↦ hLb v)
      have hITb := abs_iteratedPartialDeriv_parT_expr_le S w.length N l lam IHC B 2 1 vk uk
          (pd 0 φl) (pd 1 φl)
        (lap φl) hvks huks hφ0s hφ1s hLs hN hl1 hlam1 hlamN hIHC0 hB1 (by norm_num) (by norm_num)
        hvb (fun v hv z hz ↦ hub v (by omega) z hz) (fun v _ ↦ hφib 0 v) (fun v _ ↦ hφib 1 v)
          (fun v _ ↦ hLb v)
      have hgsφ : ∀ z, gradSq φl z = (l : ℝ) ^ 2 * gradSq X z := gradSq_phiL hXd l
      have hreV : ∀ z ∈ V, (parA N φl g (k + 1) z).re = (1 / (N * l) ^ 2) * (qt z * RT z) := by
        intro z hz
        have hne : gradSq X z ≠ 0 := by have := hpos z (hVS hz); linarith
        change (parT N φl (parA N φl g k) z / ((N ^ 2 * gradSq φl z : ℝ) : ℂ)).re = _
        rw [Complex.div_ofReal_re, hRTeq z, hgsφ, hqtV z hz]
        field_simp
      have himV : ∀ z ∈ V, (parA N φl g (k + 1) z).im = (1 / (N * l) ^ 2) * (qt z * IT z) := by
        intro z hz
        have hne : gradSq X z ≠ 0 := by have := hpos z (hVS hz); linarith
        change (parT N φl (parA N φl g k) z / ((N ^ 2 * gradSq φl z : ℝ) : ℂ)).im = _
        rw [Complex.div_ofReal_im, hITeq z, hgsφ, hqtV z hz]
        field_simp
      have hqtB' : ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ V,
          |iteratedPartialDeriv v qt z| ≤ Qt * (γ + CX) ^ et :=
            fun v hv z hz ↦ hqtB v (by omega) z hz
      have hpR := abs_iteratedPartialDeriv_mul_le_pow V w.length qt RT (Qt * (γ + CX) ^ et)
          ART lam hqts hRTs
        (by positivity) hART0 hlam1 hqtB' (fun v hv z hz ↦ hRTb v hv z (hVS hz))
      have hpI := abs_iteratedPartialDeriv_mul_le_pow V w.length qt IT (Qt * (γ + CX) ^ et)
          ART lam hqts hITs
        (by positivity) hART0 hlam1 hqtB' (fun v hv z hz ↦ hITb v hv z (hVS hz))
      have hfin : 1 / (N * l) ^ 2 * (2 ^ w.length * (Qt * (γ + CX) ^ et) * ART * lam ^ w.length) ≤
          16 * 2 ^ imax * 2 ^ imax * C * Qt * (γ + CX) ^ (e + et + 1) *
            (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) * lam ^ w.length := by
        have h2w : (2 : ℝ) ^ w.length ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) (by omega)
        have heq : 1 / (N * l) ^ 2 * (2 ^ imax * (Qt * (γ + CX) ^ et) *
            (IHC * (N * l) * lam * (8 * 2 ^ imax * B)) * lam ^ w.length) =
            16 * 2 ^ imax * 2 ^ imax * C * Qt * (γ + CX) ^ (e + et + 1) *
              (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) * lam ^ w.length := by
          rw [hIHC, hB, pow_succ (lam / (N * l)) k]
          set rk : ℝ := (lam / (N * l)) ^ k
          field_simp
          ring
        rw [← heq]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hART]
        have : 0 ≤ Qt * (γ + CX) ^ et := by positivity
        have : 0 ≤ IHC * (N * l) * lam := by positivity
        gcongr
      have hRHS : 0 ≤ 16 * 2 ^ imax * 2 ^ imax * C * Qt * (γ + CX) ^ (e + et + 1) *
          (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) * lam ^ w.length := by positivity
      have hc : |1 / (N * l) ^ 2| = 1 / (N * l) ^ 2 := abs_of_nonneg (by positivity)
      exact ⟨abs_iterPartial_le_of_eqOn_mul Metric.isOpen_ball hreV (hreT.trans hTV)
          w (fun z hz ↦ by
          rw [hc]; exact (mul_le_mul_of_nonneg_left (hpR w le_rfl z hz) (by positivity)).trans
              hfin) hRHS y,
        abs_iterPartial_le_of_eqOn_mul Metric.isOpen_ball himV (himT.trans hTV) w (fun z hz ↦ by
          rw [hc]; exact (mul_le_mul_of_nonneg_left (hpI w le_rfl z hz) (by positivity)).trans
              hfin) hRHS y⟩

/-- Amplitude bounds of Lemma 4.2: `cnormOnC` of order `j` of `parA k` on the ball of radius `2ℓ'`
is at most `C (γ + CX) ^ e G0/(N l)² (λ/(N l)) ^ k λ ^ j` for `j + 2k ≤ imax`, with `C` and `e`
depending only on `imax`. -/
theorem exists_cnormOnC_parA_le : ∀ imax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHyp g ℓ' G0 lam (N * l) imax →
      ∀ j k : ℕ, j + 2 * k ≤ imax →
        cnormOnC (Metric.ball (0 : R2) (2 * ℓ')) j (parA N (phiL l X) g k) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e *
            (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j)) := by
  intro imax
  choose Cf hCf0 ef hCf using exists_abs_iteratedPartialDeriv_parA_re_im_le imax
  have hCs0 : 0 ≤ ∑ k ∈ Finset.range (imax + 1), Cf k := Finset.sum_nonneg fun k _ ↦ hCf0 k
  refine ⟨∑ k ∈ Finset.range (imax + 1), Cf k, hCs0, ∑ k ∈ Finset.range (imax + 1), ef k, ?_⟩
  intro X M γ CX ℓ' h N hN l hl g G0 lam hEnv j k hjk
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hb1 : 1 ≤ γ + CX := by linarith
  have hG0 := hEnv.G0_nonneg
  have hlam0 : 0 ≤ lam := by linarith [hEnv.one_le_lam]
  have hk : k ∈ Finset.range (imax + 1) := Finset.mem_range.mpr (by omega)
  have hle : Cf k * (γ + CX) ^ ef k ≤
      (∑ k ∈ Finset.range (imax + 1), Cf k) * (γ + CX) ^ (∑ k ∈ Finset.range (imax + 1), ef k) :=
    mul_le_mul (Finset.single_le_sum (fun k _ ↦ hCf0 k) hk)
      (pow_le_pow_right₀ hb1 (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (ef k)) hk))
      (by positivity) hCs0
  have key : ∀ w : List (Fin 2), w.length ≤ j →
      Cf k * (γ + CX) ^ ef k * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k) * lam ^ w.length ≤
        (∑ k ∈ Finset.range (imax + 1), Cf k) * (γ + CX) ^ (∑ k ∈ Finset.range (imax + 1), ef k) *
          (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j) := by
    intro w hw
    have hlw : lam ^ w.length ≤ lam ^ j := pow_le_pow_right₀ hEnv.one_le_lam hw
    calc Cf k * (γ + CX) ^ ef k * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k) * lam ^ w.length
        ≤ (∑ k ∈ Finset.range (imax + 1), Cf k) * (γ + CX) ^ (∑ k ∈ Finset.range (imax + 1), ef k) *
            (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k) * lam ^ j :=
          mul_le_mul (mul_le_mul_of_nonneg_right hle (by positivity)) hlw (by positivity)
            (by positivity)
      _ = _ := by ring
  unfold cnormOnC
  refine max_le ?_ ?_
  · exact Analysis.cnormOn_le_of_forall fun w hw y hy ↦
      ((hCf k X M γ CX ℓ' h N hN l hl g G0 lam hEnv w (by omega) y hy).1).trans (key w hw)
  · exact Analysis.cnormOn_le_of_forall fun w hw y hy ↦
      ((hCf k X M γ CX ℓ' h N hN l hl g G0 lam hEnv w (by omega) y hy).2).trans (key w hw)

/-- The real and imaginary amplitudes `u`, `v` of the remainder `rK`, multiplied by
`N ^ 2 * |∇ φ_l| ^ 2`, are smooth and supported in the ball of radius `ℓ'`, and their `C^i` norms
weighted by `(N * l) ^ (j - i)` add up to at most `2 ^ j * Wb * (2 * N * l) ^ j`, given the size
bounds on `u` and `v` from `exists_cnormOnC_parA_le`. -/
theorem rK_amplitude_bounds (imax j : ℕ) (hj : j ≤ imax) (X : R2 → ℝ) (l : ℕ) (g u v : R2 → ℝ)
    {γ CX ℓ' N lam Cak G0 : ℝ} {eak K : ℕ} (hγ : 1 ≤ γ) (hCX : 0 < CX) (hℓ : 0 < ℓ') (hN : 1 ≤ N)
    (hl : 1 ≤ l) (hlam0 : 0 ≤ lam) (hlamN : lam ≤ N * l) (hCak0 : 0 ≤ Cak) (hG0 : 0 ≤ G0)
    (hXs : ContDiff ℝ (⊤ : ℕ∞) X)
    (hXb : ∀ w : List (Fin 2), 1 ≤ w.length → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w X y| ≤ 2 * γ + CX)
    (hgsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (hus : ContDiff ℝ ∞ u) (hvs : ContDiff ℝ ∞ v)
    (huT : tsupport u ⊆ tsupport g) (hvT : tsupport v ⊆ tsupport g)
    (huv : ∀ i, i ≤ j → ∀ w : List (Fin 2), w.length ≤ i → ∀ z ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w u z| ≤
          Cak * (γ + CX) ^ eak * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ (K + 1) * lam ^ i) ∧
        |iteratedPartialDeriv w v z| ≤
          Cak * (γ + CX) ^ eak * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ (K + 1) * lam ^ i)) :
    ContDiff ℝ ∞ (fun y ↦ N ^ 2 * gradSq (phiL l X) y * u y) ∧
      ContDiff ℝ ∞ (fun y ↦ (-1 : ℝ) * (N ^ 2 * gradSq (phiL l X) y * v y)) ∧
      tsupport (fun y ↦ N ^ 2 * gradSq (phiL l X) y * u y) ⊆ Metric.ball (0 : R2) ℓ' ∧
      tsupport (fun y ↦ (-1 : ℝ) * (N ^ 2 * gradSq (phiL l X) y * v y)) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∑ i ∈ Finset.range (j + 1), Analysis.cn i (fun y ↦ N ^ 2 * gradSq (phiL l X) y * u y) *
            (N * l) ^ (j - i) ≤
        2 ^ j * (2 ^ (imax + 3) * Cak * (γ + CX) ^ (eak + 2) * (G0 * (lam / (N * l)) ^ (K + 1))) *
          (2 * N * l) ^ j ∧
      ∑ i ∈ Finset.range (j + 1),
          Analysis.cn i (fun y ↦ (-1 : ℝ) * (N ^ 2 * gradSq (phiL l X) y * v y)) *
            (N * l) ^ (j - i) ≤
        2 ^ j * (2 ^ (imax + 3) * Cak * (γ + CX) ^ (eak + 2) * (G0 * (lam / (N * l)) ^ (K + 1))) *
          (2 * N * l) ^ j := by
  set S : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
  have hTS : tsupport g ⊆ S := hgsupp.trans (Metric.ball_subset_ball (by linarith))
  set φl := phiL l X
  have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
  set Rak : ℕ → ℝ := fun i ↦
      Cak * (γ + CX) ^ eak * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ (K + 1) * lam ^ i)
    with hRak
  set BX : ℝ := 2 * γ + CX
  have hBX0 : 0 ≤ BX := by linarith
  have hBX2 : BX ≤ 2 * (γ + CX) := by linarith
  set D : R2 → ℝ := fun y ↦ N ^ 2 * gradSq φl y with hD
  have hgsφ : ∀ z, gradSq φl z = (l : ℝ) ^ 2 * gradSq X z := gradSq_phiL hXd l
  have hDeq : D = fun y ↦ (N * l) ^ 2 * (pd 0 X y * pd 0 X y + pd 1 X y * pd 1 X y) := by
    funext y; rw [hD]; simp only [hgsφ]; unfold gradSq; ring
  have hP : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ pd 0 X y * pd 0 X y + pd 1 X y * pd 1 X y) :=
    ((contDiff_top_partialDeriv (i := 0) hXs).mul (contDiff_top_partialDeriv (i := 0) hXs)).add
      ((contDiff_top_partialDeriv (i := 1) hXs).mul (contDiff_top_partialDeriv (i := 1) hXs))
  have hDs : ContDiff ℝ (⊤ : ℕ∞) D := by rw [hDeq]; exact contDiff_const.mul hP
  have hXi : ∀ (i : Fin 2) (w : List (Fin 2)), w.length ≤ imax → ∀ z ∈ S,
      |iteratedPartialDeriv w (pd i X) z| ≤ BX := by
    intro i w _ z hz
    have := hXb (w ++ [i]) (by simp) z hz
    rwa [Analysis.iterPartial_append] at this
  have hP0 := abs_iteratedPartialDeriv_mul_le S imax (pd 0 X) (pd 0 X) BX BX
    (contDiff_top_partialDeriv (i := 0) hXs) (contDiff_top_partialDeriv (i := 0) hXs)
      (hXi 0) (hXi 0)
  have hP1 := abs_iteratedPartialDeriv_mul_le S imax (pd 1 X) (pd 1 X) BX BX
    (contDiff_top_partialDeriv (i := 1) hXs) (contDiff_top_partialDeriv (i := 1) hXs)
      (hXi 1) (hXi 1)
  set KD : ℝ := (N * l) ^ 2 * (2 ^ (imax + 1) * BX ^ 2) with hKD
  have hDb : ∀ w : List (Fin 2), w.length ≤ imax → ∀ z ∈ S, |iteratedPartialDeriv w D z| ≤ KD := by
    intro w hw z hz
    have c0 : ContDiff ℝ (w.length : ℕ) (fun y ↦ pd 0 X y * pd 0 X y) :=
      ((contDiff_top_partialDeriv (i := 0) hXs).mul (contDiff_top_partialDeriv (i := 0) hXs)).of_le
        (by exact_mod_cast le_top)
    have c1 : ContDiff ℝ (w.length : ℕ) (fun y ↦ pd 1 X y * pd 1 X y) :=
      ((contDiff_top_partialDeriv (i := 1) hXs).mul (contDiff_top_partialDeriv (i := 1) hXs)).of_le
        (by exact_mod_cast le_top)
    rw [hDeq, Analysis.iterPartial_const_mul]
    change |(N * l) ^ 2 * iteratedPartialDeriv w (fun y ↦
        pd 0 X y * pd 0 X y + pd 1 X y * pd 1 X y) z| ≤ _
    rw [Analysis.iterPartial_add c0 c1 w le_rfl, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N * l) ^ 2)]
    have h0 := hP0 w hw z hz
    have h1 := hP1 w hw z hz
    rw [hKD]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc |iteratedPartialDeriv w (fun y ↦ pd 0 X y * pd 0 X y) z +
          iteratedPartialDeriv w (fun y ↦ pd 1 X y * pd 1 X y) z|
        ≤ 2 ^ imax * BX * BX + 2 ^ imax * BX * BX := (abs_add_le _ _).trans (add_le_add h0 h1)
      _ = 2 ^ (imax + 1) * BX ^ 2 := by ring
  set bR : R2 → ℝ := fun y ↦ D y * u y
  set bS : R2 → ℝ := fun y ↦ (-1 : ℝ) * (D y * v y) with hbS
  have hbRs : ContDiff ℝ ∞ bR := hDs.mul hus
  have hbSs : ContDiff ℝ ∞ bS := contDiff_const.mul (hDs.mul hvs)
  have hbRT : tsupport bR ⊆ tsupport g :=
    (tsupport_mul_subset_right (f := D) (g := u)).trans huT
  have hbST : tsupport bS ⊆ tsupport g :=
    ((tsupport_mul_subset_right (f := fun _ ↦ (-1 : ℝ)) (g := fun y ↦ D y * v y)).trans
      (tsupport_mul_subset_right (f := D) (g := v))).trans hvT
  have hbRsupp : tsupport bR ⊆ Metric.ball (0 : R2) ℓ' := hbRT.trans hgsupp
  have hbSsupp : tsupport bS ⊆ Metric.ball (0 : R2) ℓ' := hbST.trans hgsupp
  set Wb : ℝ := 2 ^ (imax + 3) * Cak * (γ + CX) ^ (eak + 2) * (G0 * (lam / (N * l)) ^ (K + 1))
  have hKR : ∀ i, i ≤ j → 2 ^ i * KD * Rak i ≤ Wb * 2 ^ i * lam ^ i := by
    intro i _
    have hBXsq : BX ^ 2 ≤ (2 * (γ + CX)) ^ 2 := pow_le_pow_left₀ hBX0 hBX2 2
    have heq : Wb * 2 ^ i * lam ^ i =
        2 ^ i * ((N * l) ^ 2 * (2 ^ (imax + 1) * (2 * (γ + CX)) ^ 2)) *
        (Cak * (γ + CX) ^ eak * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ (K + 1) * lam ^ i)) := by
      grind
    rw [heq, hKD, hRak]
    have : 0 ≤ Cak * (γ + CX) ^ eak * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ (K + 1) * lam ^ i) := by
      positivity
    gcongr
  have hcnR : ∀ i, i ≤ j → Analysis.cn i bR ≤ Wb * 2 ^ i * lam ^ i := by
    intro i hi
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
        (Analysis.cnorm_le_of_forall_le fun w hw z ↦ ?_)
    by_cases hz : z ∈ S
    · have := abs_iteratedPartialDeriv_mul_le S i D u KD (Rak i) hDs hus
        (fun w' hw' z' hz' ↦ hDb w' (by omega) z' hz') (fun w' hw' z' hz' ↦
          (huv i hi w' hw' z' hz').1) w hw z hz
      exact this.trans (hKR i hi)
    · rw [iteratedPartialDeriv_eq_zero_of_notMem (hbRT.trans hTS) w hz, abs_zero]; positivity
  have hcnS : ∀ i, i ≤ j → Analysis.cn i bS ≤ Wb * 2 ^ i * lam ^ i := by
    intro i hi
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
        (Analysis.cnorm_le_of_forall_le fun w hw z ↦ ?_)
    by_cases hz : z ∈ S
    · have := abs_iteratedPartialDeriv_mul_le S i D v KD (Rak i) hDs hvs
        (fun w' hw' z' hz' ↦ hDb w' (by omega) z' hz') (fun w' hw' z' hz' ↦
          (huv i hi w' hw' z' hz').2) w hw z hz
      rw [hbS, Analysis.iterPartial_const_mul]
      change |(-1 : ℝ) * iteratedPartialDeriv w (fun y ↦ D y * v y) z| ≤ _
      rw [abs_mul, abs_neg, abs_one, one_mul]
      exact this.trans (hKR i hi)
    · rw [iteratedPartialDeriv_eq_zero_of_notMem (hbST.trans hTS) w hz, abs_zero]; positivity
  have hsum : ∀ (b : R2 → ℝ), (∀ i, i ≤ j → Analysis.cn i b ≤ Wb * 2 ^ i * lam ^ i) →
      ∑ i ∈ Finset.range (j + 1), Analysis.cn i b * (N * l) ^ (j - i) ≤
        2 ^ j * Wb * (2 * N * l) ^ j := by
    intro b hb
    have hterm : ∀ i ∈ Finset.range (j + 1), Analysis.cn i b * (N * l) ^ (j - i) ≤
        Wb * 2 ^ j * (N * l) ^ j := by
      intro i hi
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 := hb i hi'
      have h2 : lam ^ i ≤ (N * l) ^ i := pow_le_pow_left₀ hlam0 hlamN i
      have h3 : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hi'
      calc Analysis.cn i b * (N * l) ^ (j - i) ≤ (Wb * 2 ^ i * lam ^ i) * (N * l) ^ (j - i) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (Wb * 2 ^ j * (N * l) ^ i) * (N * l) ^ (j - i) := by gcongr
        _ = Wb * 2 ^ j * (N * l) ^ j := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi']
    calc ∑ i ∈ Finset.range (j + 1), Analysis.cn i b * (N * l) ^ (j - i)
        ≤ ∑ i ∈ Finset.range (j + 1), Wb * 2 ^ j * (N * l) ^ j := Finset.sum_le_sum hterm
      _ = (j + 1) * (Wb * 2 ^ j * (N * l) ^ j) := by rw [Finset.sum_const, Finset.card_range]; simp
      _ ≤ 2 ^ j * (Wb * 2 ^ j * (N * l) ^ j) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Nat.succ_le_of_lt Nat.lt_two_pow_self : j + 1 ≤ 2 ^ j)
      _ = 2 ^ j * Wb * (2 * N * l) ^ j := by ring
  exact ⟨hbRs, hbSs, hbRsupp, hbSsupp, hsum _ hcnR, hsum _ hcnS⟩

/-- Bound on the remainder of the expansion:
`cnorm j (rK) ≤ C (γ + CX) ^ e G0 (2 N l) ^ j (λ/(N l)) ^ (K + 1)` for `j + 2K + 2 ≤ imax`. -/
private theorem exists_cnorm_rK_le : ∀ imax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHyp g ℓ' G0 lam (N * l) imax →
      ∀ (j K : ℕ) (ϑ : ℝ), j + 2 * K + 2 ≤ imax →
        Analysis.cnorm j (rK N (phiL l X) ϑ g K) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e *
            (G0 * (2 * N * l) ^ j * (lam / (N * l)) ^ (K + 1))) := by
  intro imax
  obtain ⟨Cak, hCak0, eak, hCak⟩ := exists_cnormOnC_parA_le imax
  choose C45 hC450 e45 hC45 using exists_cnorm_mul_sin_cos_phase_le
  set C45s : ℝ := ∑ j ∈ Finset.range (imax + 1), C45 j
  set e45s : ℕ := ∑ j ∈ Finset.range (imax + 1), e45 j
  have hC45s0 : 0 ≤ C45s := Finset.sum_nonneg fun j _ ↦ hC450 j
  refine ⟨2 * C45s * 2 ^ imax * (2 ^ (imax + 3) * Cak), by positivity, e45s + (eak + 2), ?_⟩
  intro X M γ CX ℓ' h N hN l hl g G0 lam hEnv j K ϑ hjK
  have hℓ := h.ℓ'_pos
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hb1 : 1 ≤ γ + CX := by linarith
  have hG0 := hEnv.G0_nonneg
  have hlam1 := hEnv.one_le_lam
  have hlam0 : 0 ≤ lam := by linarith
  have hlamN := hEnv.lam_le
  have hj : j ≤ imax := by omega
  have hjm : j ∈ Finset.range (imax + 1) := Finset.mem_range.mpr (by omega)
  set S : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
  set φl := phiL l X
  obtain ⟨hXs, hXb⟩ := abs_iteratedPartialDeriv_phase_le X M γ CX ℓ' h
  obtain ⟨hus, hvs, huT, hvT⟩ :=
    contDiff_parA_re_im X M γ CX ℓ' h N hN l hl g hEnv.smooth hEnv.supp (K + 1)
  set u : R2 → ℝ := fun x ↦ (parA N φl g (K + 1) x).re with hu
  set v : R2 → ℝ := fun x ↦ (parA N φl g (K + 1) x).im with hv
  have huv : ∀ i, i ≤ j → ∀ w : List (Fin 2), w.length ≤ i → ∀ z ∈ S,
      |iteratedPartialDeriv w u z| ≤
          Cak * (γ + CX) ^ eak * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ (K + 1) * lam ^ i) ∧
        |iteratedPartialDeriv w v z| ≤
          Cak * (γ + CX) ^ eak * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ (K + 1) * lam ^ i) := by
    intro i hi w hw z hz
    have hb := hCak X M γ CX ℓ' h N hN l hl g G0 lam hEnv i (K + 1) (by omega)
    have h0 : 0 ≤ Cak * (γ + CX) ^ eak *
        (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ (K + 1) * lam ^ i) := by
      positivity
    exact ⟨Analysis.abs_iteratedPartialDeriv_le_of_cnormOn h0
        ((le_max_left _ _).trans hb) w hw z hz,
      Analysis.abs_iteratedPartialDeriv_le_of_cnormOn h0 ((le_max_right _ _).trans hb) w hw z hz⟩
  obtain ⟨hbRs, hbSs, hbRsupp, hbSsupp, hsR, hsS⟩ :=
    rK_amplitude_bounds imax j hj X l g u v hγ hCX hℓ hN hl
    hlam0 hlamN hCak0 hG0 hXs hXb hEnv.supp hus hvs huT hvT huv
  set bR : R2 → ℝ := fun y ↦ N ^ 2 * gradSq φl y * u y
  set bS : R2 → ℝ := fun y ↦ (-1 : ℝ) * (N ^ 2 * gradSq φl y * v y)
  set Wb : ℝ := 2 ^ (imax + 3) * Cak * (γ + CX) ^ (eak + 2) *
      (G0 * (lam / (N * l)) ^ (K + 1)) with hWb
  have hrK : rK N φl ϑ g K = fun y ↦
      bR y * Real.cos (phaseΦ N l X ϑ y) + bS y * Real.sin (phaseΦ N l X ϑ y) := by
    funext y
    change (Complex.exp (Complex.I * ((N * φl y + ϑ : ℝ) : ℂ)) * ((N ^ 2 * gradSq φl y : ℝ) : ℂ) *
      parA N φl g (K + 1) y).re = N ^ 2 * gradSq φl y * u y * Real.cos (N * φl y + ϑ) +
        (-1) * (N ^ 2 * gradSq φl y * v y) * Real.sin (N * φl y + ϑ)
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, hu, hv]
    ring
  obtain ⟨_, h45c⟩ := hC45 j X M γ CX ℓ' h N hN l hl ϑ bR hbRs hbRsupp
  obtain ⟨h45s', _⟩ := hC45 j X M γ CX ℓ' h N hN l hl ϑ bS hbSs hbSsupp
  set Wj : ℝ := C45 j * (γ + CX) ^ e45 j * (2 ^ j * Wb * (2 * N * l) ^ j) with hWj
  have hWj0 : 0 ≤ Wj := by have := hC450 j; positivity
  have hcos : Analysis.cnorm j (fun x ↦ bR x * Real.cos (phaseΦ N l X ϑ x)) ≤ ENNReal.ofReal Wj :=
    h45c.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsR
      (by have := hC450 j; positivity)))
  have hsin : Analysis.cnorm j (fun x ↦ bS x * Real.sin (phaseΦ N l X ϑ x)) ≤ ENNReal.ofReal Wj :=
    h45s'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsS
      (by have := hC450 j; positivity)))
  have hΦs : ContDiff ℝ (⊤ : ℕ∞) (phaseΦ N l X ϑ) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ N * ((l : ℝ) * X y) + ϑ)
    exact (contDiff_const.mul (contDiff_const.mul hXs)).add contDiff_const
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ bR x * Real.cos (phaseΦ N l X ϑ x)) := hbRs.mul hΦs.cos
  have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ bS x * Real.sin (phaseΦ N l X ϑ x)) := hbSs.mul hΦs.sin
  have hfinal : 2 * Wj ≤ 2 * C45s * 2 ^ imax * (2 ^ (imax + 3) * Cak) * (γ + CX) ^
      (e45s + (eak + 2)) *
      (G0 * (2 * N * l) ^ j * (lam / (N * l)) ^ (K + 1)) := by
    have h1 : C45 j ≤ C45s := Finset.single_le_sum (fun k _ ↦ hC450 k) hjm
    have h2 : (γ + CX) ^ e45 j ≤ (γ + CX) ^ e45s :=
      pow_le_pow_right₀ hb1 (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (e45 k)) hjm)
    have h3 : (2 : ℝ) ^ j ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) hj
    have heq : 2 * C45s * 2 ^ imax * (2 ^ (imax + 3) * Cak) * (γ + CX) ^ (e45s + (eak + 2)) *
        (G0 * (2 * N * l) ^ j * (lam / (N * l)) ^ (K + 1)) =
        2 * (C45s * (γ + CX) ^ e45s * (2 ^ imax * (2 ^ (imax + 3) * Cak * (γ + CX) ^ (eak + 2) *
          (G0 * (lam / (N * l)) ^ (K + 1))) * (2 * N * l) ^ j)) := by ring
    rw [heq, hWj, hWb]
    have : 0 ≤ 2 ^ (imax + 3) * Cak * (γ + CX) ^ (eak + 2) * (G0 * (lam / (N * l)) ^ (K + 1)) := by
      positivity
    gcongr
  rw [hrK]
  refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ ?_
  rw [Analysis.iterPartial_add (hc1.of_le (by exact_mod_cast le_top))
      (hc2.of_le (by exact_mod_cast le_top)) w le_rfl]
  have e1 := Analysis.abs_iterPartial_le_of_cnorm_le hWj0 hcos w hw y
  have e2 := Analysis.abs_iterPartial_le_of_cnorm_le hWj0 hsin w hw y
  calc |iteratedPartialDeriv w (fun x ↦ bR x * Real.cos (phaseΦ N l X ϑ x)) y +
        iteratedPartialDeriv w (fun x ↦ bS x * Real.sin (phaseΦ N l X ϑ x)) y|
      ≤ Wj + Wj := (abs_add_le _ _).trans (add_le_add e1 e2)
    _ = 2 * Wj := by ring
    _ ≤ _ := hfinal

/-- The remainder `rK` is smooth with support in the support of the envelope. -/
theorem contDiff_rK_tsupport_subset (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (ϑ : ℝ) :
    ContDiff ℝ ∞ (rK N (phiL l X) ϑ g K) ∧ tsupport (rK N (phiL l X) ϑ g K) ⊆ tsupport g := by
  have hXs := contDiff_of_phaseHyp X M γ CX ℓ' h
  have hφ : ContDiff ℝ ∞ (phiL l X) := contDiff_const.mul hXs
  obtain ⟨h1, h2, h3, h4⟩ := contDiff_parA_re_im X M γ CX ℓ' h N hN l hl g hg hsupp (K + 1)
  have hA : ContDiff ℝ ∞ (parA N (phiL l X) g (K + 1)) := contDiff_of_re_im h1 h2
  have hE : ContDiff ℝ ∞ (fun y ↦ Complex.exp (Complex.I * ((N * phiL l X y + ϑ : ℝ) : ℂ))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul hφ).add contDiff_const))).cexp
  have hpd : ∀ i, ContDiff ℝ ∞ (pd i (phiL l X)) := fun i ↦ contDiff_top_iteratedPartialDeriv hφ [i]
  have hgsq : ContDiff ℝ ∞ (fun y ↦ ((N ^ 2 * gradSq (phiL l X) y : ℝ) : ℂ)) := by
    refine Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ?_)
    unfold gradSq
    exact ((hpd 0).pow 2).add ((hpd 1).pow 2)
  refine ⟨Complex.reCLM.contDiff.comp ((hE.mul hgsq).mul hA),
      tsupport_subset_of_eq_zero_off (isClosed_tsupport g) ?_⟩
  intro x hx
  have ha0 : parA N (phiL l X) g (K + 1) x = 0 := by
    apply Complex.ext
    · exact image_eq_zero_of_notMem_tsupport (f := fun x ↦ (parA N (phiL l X) g (K + 1) x).re)
        fun h' ↦ hx (h3 h')
    · exact image_eq_zero_of_notMem_tsupport (f := fun x ↦ (parA N (phiL l X) g (K + 1) x).im)
        fun h' ↦ hx (h4 h')
  change (_ * parA N (phiL l X) g (K + 1) x).re = 0
  rw [ha0]; simp

/-- The `C^j` norm of the velocity error `BS(packet) - uK` is at most `4` times that of the
remainder `rK`, by the Biot–Savart bounds of `Lit.potential_theory_R2` on the ball of radius
`ℓ'`. -/
private theorem cnormV_biotSavart_packet_sub_uK_le_cnorm_rK (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseHyp X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ)
    (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (ϑ : ℝ) (j : ℕ) :
    cnormV j (fun x ↦ biotSavart (packet N l X ϑ g) x - uK N (phiL l X) ϑ g K x) ≤
      4 * Analysis.cnorm j (rK N (phiL l X) ϑ g K) := by
  have hP := Lit.potential_theory_R2
  have hℓ1 : ℓ' ≤ 1 := h.ℓ'_le.trans (min_le_left _ _)
  set r := rK N (phiL l X) ϑ g K
  obtain ⟨hrs, hrT⟩ := contDiff_rK_tsupport_subset X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ
  have hrsupp : tsupport r ⊆ Metric.ball (0 : R2) 2 :=
    (hrT.trans hsupp).trans (Metric.ball_subset_ball (by linarith))
  have hrc : HasCompactSupport r :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) 2) (isClosed_tsupport r)
      (hrsupp.trans Metric.ball_subset_closedBall)
  have hid : (fun x ↦ biotSavart (packet N l X ϑ g) x - uK N (phiL l X) ϑ g K x) = fun x ↦
      -biotSavart r x :=
    funext (biotSavart_packet_sub_uK X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ)
  rw [hid]
  by_cases htop : Analysis.cnorm j r = ⊤
  · rw [htop, ENNReal.mul_top (by norm_num)]; exact le_top
  set Mr : ℝ := Analysis.cn j r with hMr
  have hbd : ∀ w : List (Fin 2), w.length ≤ j → ∀ y, |iteratedPartialDeriv w r y| ≤ Mr :=
    fun w hw y ↦ Analysis.abs_iterPartial_le_cn htop w hw y
  have hcomp : ∀ (i : Fin 2) (w : List (Fin 2)), w.length ≤ j → ∀ x,
      |iteratedPartialDeriv w (fun x ↦ (-biotSavart r x) i) x| ≤ 4 * Mr := by
    intro i w hw x
    have hζs : ContDiff ℝ ∞ (iteratedPartialDeriv w r) := contDiff_top_iteratedPartialDeriv hrs w
    have hζsupp : tsupport (iteratedPartialDeriv w r) ⊆ Metric.ball (0 : R2) 2 :=
      (tsupport_iteratedPartialDeriv_subset w _).trans hrsupp
    have hsup := biotSavart_sup hP 2 two_pos (iteratedPartialDeriv w r) hζs hζsupp Mr (hbd w hw) x
    have hfun : (fun x ↦ (-biotSavart r x) i) = fun x ↦
        (-1 : ℝ) * (fun x ↦ biotSavart r x i) x := by
      norm_num
    rw [hfun, Analysis.iterPartial_const_mul]
    change |(-1 : ℝ) * iteratedPartialDeriv w (fun x ↦ biotSavart r x i) x| ≤ _
    rw [abs_mul, abs_neg, abs_one, one_mul, biotSavart_iterPartial_comm hP r hrs hrc w i]
    have hc : |biotSavart (iteratedPartialDeriv w r) x i| ≤
        ‖biotSavart (iteratedPartialDeriv w r) x‖ := by
      have := PiLp.norm_apply_le (biotSavart (iteratedPartialDeriv w r) x) i
      rwa [Real.norm_eq_abs] at this
    linarith
  have h4 : ENNReal.ofReal (4 * Mr) = 4 * Analysis.cnorm j r := by
    rw [ENNReal.ofReal_mul (by norm_num), hMr, Analysis.cn, ENNReal.ofReal_toReal htop]
    norm_num
  unfold cnormV
  rw [← h4]
  exact max_le (Analysis.cnorm_le_of_forall_le fun w hw x ↦ hcomp 0 w hw x)
    (Analysis.cnorm_le_of_forall_le fun w hw x ↦ hcomp 1 w hw x)

/-- Lemma 4.2. Under `PhaseHyp` and `EnvHyp`, the Biot–Savart velocity of the packet
`g cos (N l X + ϑ)` minus its local expansion `uK` with `K + 1` terms satisfies
`cnormV j ≤ C (γ + CX) ^ e G0 (2 N l) ^ j (λ/(N l)) ^ (K + 1)` for `j + 2K + 2 ≤ imax`. The
constants `C`, `e` depend only on `imax`. -/
theorem exists_cnormV_biotSavart_packet_sub_uK_le : ∀ imax : ℕ, ∃ C : ℝ,
    0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHyp g ℓ' G0 lam (N * l) imax →
      ∀ (j K : ℕ) (ϑ : ℝ), j + 2 * K + 2 ≤ imax →
        cnormV j (fun x ↦ biotSavart (packet N l X ϑ g) x - uK N (phiL l X) ϑ g K x) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e *
            (G0 * (2 * N * l) ^ j * (lam / (N * l)) ^ (K + 1))) := by
  intro imax
  obtain ⟨C, hC0, e, hC⟩ := exists_cnorm_rK_le imax
  refine ⟨4 * C, by positivity, e, fun X M γ CX ℓ' h N hN l hl g G0 lam hEnv j K ϑ hjK ↦ ?_⟩
  have h1 := cnormV_biotSavart_packet_sub_uK_le_cnorm_rK X M γ CX ℓ' h N hN l hl g hEnv.smooth
      hEnv.supp K ϑ j
  have h2 := hC X M γ CX ℓ' h N hN l hl g G0 lam hEnv j K ϑ hjK
  have h3 : (4 : ℝ≥0∞) * ENNReal.ofReal
      (C * (γ + CX) ^ e * (G0 * (2 * N * l) ^ j * (lam / (N * l)) ^ (K + 1))) =
      ENNReal.ofReal (4 * C * (γ + CX) ^ e *
        (G0 * (2 * N * l) ^ j * (lam / (N * l)) ^ (K + 1))) := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [← h3]
  exact h1.trans (mul_le_mul_right h2 4)

/-- The truncated amplitude `parAK` of a smooth envelope is smooth. -/
theorem contDiff_parAK (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseHyp X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ)
    (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) :
    ContDiff ℝ ∞ (parAK N (phiL l X) g K) := by
  have hA : ∀ k, ContDiff ℝ ∞ (parA N (phiL l X) g k) := fun k ↦ by
    obtain ⟨h1, h2, -, -⟩ := contDiff_parA_re_im X M γ CX ℓ' h N hN l hl g hg hsupp k
    exact contDiff_of_re_im h1 h2
  change ContDiff ℝ ∞ (fun x ↦ ∑ k ∈ Finset.range (K + 1), parA N (phiL l X) g k x)
  exact ContDiff.sum fun k _ ↦ hA k

/-- The partial derivative of the imaginary part of a differentiable complex function is the
imaginary part of its complex partial derivative. -/
theorem pd_im_apply_eq_im_pdC {f : R2 → ℂ} {x : R2} (hf : DifferentiableAt ℝ f x)
    (i : Fin 2) : pd i (fun y ↦ (f y).im) x = (pdC i f x).im := by
  unfold pd pdC
  rw [show (fun y ↦ (f y).im) = Complex.imCLM ∘ f from rfl,
    fderiv_comp x Complex.imCLM.differentiableAt hf, Complex.imCLM.fderiv]
  rfl

/-- The partial derivative of `e^(i (N ψ + ϑ))` is `e^(i (N ψ + ϑ)) · i N ∂ᵢψ`. -/
theorem pdC_exp_I_mul_add {ψ : R2 → ℝ} {x : R2} (i : Fin 2) (N ϑ : ℝ)
    (hψ : DifferentiableAt ℝ ψ x) :
    DifferentiableAt ℝ (fun y ↦ Complex.exp (Complex.I * ((N * ψ y + ϑ : ℝ) : ℂ))) x ∧
    pdC i (fun y ↦ Complex.exp (Complex.I * ((N * ψ y + ϑ : ℝ) : ℂ))) x =
      Complex.exp (Complex.I * ((N * ψ x + ϑ : ℝ) : ℂ)) *
        (Complex.I * ((N * pd i ψ x : ℝ) : ℂ)) := by
  have h1 : HasFDerivAt (fun y ↦ N * ψ y + ϑ) (N • fderiv ℝ ψ x) x :=
    (hψ.hasFDerivAt.const_mul N).add_const ϑ
  have h2 : HasFDerivAt (fun y ↦ ((N * ψ y + ϑ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (N • fderiv ℝ ψ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h1
  have h3 := (h2.const_mul Complex.I).cexp
  refine ⟨h3.differentiableAt, ?_⟩
  unfold pdC pd; rw [h3.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]

/-- The partial derivatives of `psiK` written with the real and imaginary parts of `parAK`, their
derivatives, and the sine and cosine of the phase. -/
private theorem pd_psiK (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseHyp X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ)
    (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (ϑ : ℝ)
    (i : Fin 2) (x : R2) :
    pd i (psiK N (phiL l X) ϑ g K) x =
      pd i (fun y ↦ (parAK N (phiL l X) g K y).re) x * Real.cos (phaseΦ N l X ϑ x)
        - pd i (fun y ↦ (parAK N (phiL l X) g K y).im) x * Real.sin (phaseΦ N l X ϑ x)
        - N * l * ((parAK N (phiL l X) g K x).re * Real.sin (phaseΦ N l X ϑ x)
            + (parAK N (phiL l X) g K x).im * Real.cos (phaseΦ N l X ϑ x)) * pd i X x := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hXd : Differentiable ℝ X := (contDiff_of_phaseHyp X M γ CX ℓ' h).differentiable hinf
  have hAd : Differentiable ℝ (parAK N (phiL l X) g K) :=
    (contDiff_parAK X M γ CX ℓ' h N hN l hl g hg hsupp K).differentiable hinf
  have hφd : DifferentiableAt ℝ (phiL l X) x := (hXd x).const_mul (l : ℝ)
  obtain ⟨hEd, hEp⟩ := pdC_exp_I_mul_add i N ϑ hφd
  have hφp : pd i (phiL l X) x = l * pd i X x := pd_const_mul (l : ℝ) _ i _
  have hre := pd_re_apply_eq_re_pdC (hAd x) i
  have him := pd_im_apply_eq_im_pdC (hAd x) i
  have hprod : DifferentiableAt ℝ (fun y ↦ parAK N (phiL l X) g K y *
      Complex.exp (Complex.I * ((N * phiL l X y + ϑ : ℝ) : ℂ))) x := (hAd x).fun_mul hEd
  unfold psiK
  rw [pd_re_apply_eq_re_pdC hprod i,
    pdC_mul_apply i (hAd x) hEd, hEp, hφp]
  have hE : Complex.exp (Complex.I * ((N * phiL l X x + ϑ : ℝ) : ℂ)) =
      (Real.cos (phaseΦ N l X ϑ x) : ℂ) + (Real.sin (phaseΦ N l X ϑ x) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; rfl
  rw [hE]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rw [← hre, ← him]
  ring

/-- The local velocity splits into a sine and a cosine part:
`uK = sin (N l X + ϑ) vS + cos (N l X + ϑ) vC`. -/
theorem uK_eq_sin_add_cos (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (ϑ : ℝ) :
    ∀ x, uK N (phiL l X) ϑ g K x =
      Real.sin (phaseΦ N l X ϑ x) • vS N l X g K x + Real.cos (phaseΦ N l X ϑ x) •
        vC N l X g K x := by
  intro x
  have h0 := pd_psiK X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ 0 x
  have h1 := pd_psiK X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ 1 x
  unfold uK perpGrad
  rw [h0, h1]
  unfold vS vC vParS vParC vPerpS vPerpC perpGrad
  ext j
  fin_cases j <;> simp [e] <;> ring

/-- Off the support of the envelope the real and imaginary parts of `parAK` vanish. -/
private theorem parAK_re_im_eq_zero_of_notMem (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseHyp X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ)
    (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) :
    ∀ y, y ∉ tsupport g → (parAK N (phiL l X) g K y).re = 0 ∧
    (parAK N (phiL l X) g K y).im = 0 := by
  intro y hy
  have hk : ∀ k, (parA N (phiL l X) g k y).re = 0 ∧ (parA N (phiL l X) g k y).im = 0 := by
    intro k
    obtain ⟨-, -, h3, h4⟩ := contDiff_parA_re_im X M γ CX ℓ' h N hN l hl g hg hsupp k
    exact ⟨image_eq_zero_of_notMem_tsupport (f := fun x ↦ (parA N (phiL l X) g k x).re)
        (fun hx ↦ hy (h3 hx)),
      image_eq_zero_of_notMem_tsupport (f := fun x ↦ (parA N (phiL l X) g k x).im)
        (fun hx ↦ hy (h4 hx))⟩
  unfold parAK
  rw [Complex.re_sum, Complex.im_sum]
  exact ⟨Finset.sum_eq_zero fun k _ ↦ (hk k).1, Finset.sum_eq_zero fun k _ ↦ (hk k).2⟩

/-- Off the support of the envelope the four parts `vParS`, `vParC`, `vPerpS`, `vPerpC` of the local
velocity vanish. -/
theorem vParts_eq_zero_of_notMem (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) :
    ∀ x, x ∉ tsupport g →
      vParS N l X g K x = 0 ∧ vParC N l X g K x = 0 ∧ vPerpS N l X g K x = 0 ∧
      vPerpC N l X g K x = 0 := by
  have hAK := parAK_re_im_eq_zero_of_notMem X M γ CX ℓ' h N hN l hl g hg hsupp K
  have hV : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
  have hre0 : ∀ i, ∀ y ∈ (tsupport g)ᶜ, pd i (fun y ↦ (parAK N (phiL l X) g K y).re) y = 0 :=
    fun i ↦ pd_eq_zero_of_eqOn_zero hV (fun y hy ↦ (hAK y hy).1) i
  have him0 : ∀ i, ∀ y ∈ (tsupport g)ᶜ, pd i (fun y ↦ (parAK N (phiL l X) g K y).im) y = 0 :=
    fun i ↦ pd_eq_zero_of_eqOn_zero hV (fun y hy ↦ (hAK y hy).2) i
  intro x hx
  obtain ⟨hre, him⟩ := hAK x hx
  unfold vParS vParC vPerpS vPerpC perpGrad
  rw [hre, him, hre0 0 x hx, hre0 1 x hx, him0 0 x hx, him0 1 x hx]
  simp

/-- A function that vanishes wherever `g` is outside its support has its support in that of `g`. -/
theorem tsupport_subset_tsupport_of_eq_zero {f g : R2 → ℝ} (h : ∀ y, y ∉ tsupport g → f y = 0) :
    tsupport f ⊆ tsupport g :=
  closure_minimal (fun y hy ↦ by_contra fun hy' ↦ hy (h y hy')) (isClosed_tsupport g)

/-- The real and imaginary parts of `parAK` are smooth, supported in the support of the envelope,
and equal to the sums of the parts of the `parA k`. -/
theorem contDiff_parAK_re_im (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseHyp X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ)
    (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) :
    ContDiff ℝ ∞ (fun x ↦ (parAK N (phiL l X) g K x).re) ∧
    ContDiff ℝ ∞ (fun x ↦ (parAK N (phiL l X) g K x).im) ∧
    tsupport (fun x ↦ (parAK N (phiL l X) g K x).re) ⊆ tsupport g ∧
    tsupport (fun x ↦ (parAK N (phiL l X) g K x).im) ⊆ tsupport g ∧
    ((fun x ↦ (parAK N (phiL l X) g K x).re) =
      fun x ↦ ∑ k ∈ Finset.range (K + 1), (parA N (phiL l X) g k x).re) ∧
    ((fun x ↦ (parAK N (phiL l X) g K x).im) =
      fun x ↦ ∑ k ∈ Finset.range (K + 1), (parA N (phiL l X) g k x).im) := by
  have hA := fun k ↦ contDiff_parA_re_im X M γ CX ℓ' h N hN l hl g hg hsupp k
  have hre : (fun x ↦ (parAK N (phiL l X) g K x).re) =
      fun x ↦ ∑ k ∈ Finset.range (K + 1), (parA N (phiL l X) g k x).re := by
    funext x; unfold parAK; exact Complex.re_sum _ _
  have him : (fun x ↦ (parAK N (phiL l X) g K x).im) =
      fun x ↦ ∑ k ∈ Finset.range (K + 1), (parA N (phiL l X) g k x).im := by
    funext x; unfold parAK; exact Complex.im_sum _ _
  have hzero : ∀ y, y ∉ tsupport g →
      (parAK N (phiL l X) g K y).re = 0 ∧ (parAK N (phiL l X) g K y).im = 0 := by
    intro y hy
    have hk : ∀ k, (parA N (phiL l X) g k y).re = 0 ∧ (parA N (phiL l X) g k y).im = 0 := by
      intro k
      obtain ⟨-, -, h3, h4⟩ := hA k
      exact ⟨image_eq_zero_of_notMem_tsupport (f := fun x ↦ (parA N (phiL l X) g k x).re)
          (fun hx ↦ hy (h3 hx)),
        image_eq_zero_of_notMem_tsupport (f := fun x ↦ (parA N (phiL l X) g k x).im)
          (fun hx ↦ hy (h4 hx))⟩
    unfold parAK
    rw [Complex.re_sum, Complex.im_sum]
    exact ⟨Finset.sum_eq_zero fun k _ ↦ (hk k).1, Finset.sum_eq_zero fun k _ ↦ (hk k).2⟩
  refine ⟨?_, ?_, tsupport_subset_tsupport_of_eq_zero fun y hy ↦ (hzero y hy).1,
    tsupport_subset_tsupport_of_eq_zero fun y hy ↦ (hzero y hy).2, hre, him⟩
  · rw [hre]; exact ContDiff.sum fun k _ ↦ (hA k).1
  · rw [him]; exact ContDiff.sum fun k _ ↦ (hA k).2.1

end Layer
end BoussinesqBlowup
