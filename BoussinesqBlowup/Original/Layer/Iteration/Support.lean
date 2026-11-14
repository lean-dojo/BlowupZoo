/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Original.Basic

public import BoussinesqBlowup.Original.Layer.Iteration.Support.SeedSupport

/-!
# The quadratic bound

Bounds the `C^m` norm of the quadratic term of two packets whose coefficients satisfy the envelope
hypothesis (`exists_cnorm_quad_pres_le`). The proof combines the velocity packets of a coefficient
pair (`quad_pres_packets_combine`), writes the coefficients of a dot product of presentations as a
sum over pairs of harmonics (`pres_dot_coef_eq`, `pres_dot_g_cnorm_le`) and collects the constants
(`quad_bound_arith`, `polylog_absorb`). The seed support and the supports of the pieces are in
`BoussinesqBlowup.Layer.Iteration.Support.SeedSupport`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Layer
variable {κ : ℝ} {M : ℕ} {B : Background}

/-- `C^m` bounds on the parts of the velocity packets of every harmonic, from
`exists_cnormV_vParts_le`. -/
private theorem exists_cnorm_quad_pres_le_aux_pieces (imax : ℕ) (Cs : ℝ) (es : ℕ) (hCs : 0 ≤ Cs)
    (hst : ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
        EnvHyp g ℓ' G0 lam (N * l) imax →
        ∀ j K : ℕ, j + 2 * K + 2 ≤ imax →
          cnormV j (vParS N l X g K) ≤
            ENNReal.ofReal (Cs * (γ + CX) ^ es * (G0 / (N * l) * lam ^ j)) ∧
          cnormV j (vParC N l X g K) ≤
            ENNReal.ofReal (Cs * (γ + CX) ^ es * (G0 / (N * l) * lam ^ j)) ∧
          cnormV j (vPerpS N l X g K) ≤
            ENNReal.ofReal (Cs * (γ + CX) ^ es * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) ∧
          cnormV j (vPerpC N l X g K) ≤
            ENNReal.ofReal (Cs * (γ + CX) ^ es * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)))
    (X : R2 → ℝ) (Mt : ℕ) (γ CX ℓ' : ℝ) (hX : PhaseHyp X Mt γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (G₁ lam : ℝ) (hG₁ : 0 ≤ G₁)
    (hE : EnvHyp g ℓ' (G₁ * l) lam (N * l) imax) (m : ℕ) (hm : m + 2 * Mt + 2 ≤ imax) :
    (ContDiff ℝ ∞ (vParS N l X g Mt) ∧ ContDiff ℝ ∞ (vParC N l X g Mt) ∧
      ContDiff ℝ ∞ (vPerpS N l X g Mt) ∧ ContDiff ℝ ∞ (vPerpC N l X g Mt)) ∧
    (∀ x, x ∉ tsupport g → vParS N l X g Mt x = 0 ∧ vParC N l X g Mt x = 0 ∧
      vPerpS N l X g Mt x = 0 ∧ vPerpC N l X g Mt x = 0) ∧
    (∀ i ≤ m, ∀ k : Fin 2,
      Analysis.cn i (fun x ↦ vParS N l X g Mt x k) ≤ Cs * (γ + CX) ^ es * (G₁ / N) * lam ^ i ∧
      Analysis.cn i (fun x ↦ vParC N l X g Mt x k) ≤ Cs * (γ + CX) ^ es * (G₁ / N) * lam ^ i ∧
      Analysis.cn i (fun x ↦ vPerpS N l X g Mt x k) ≤
        Cs * (γ + CX) ^ es * (G₁ / N * (lam / (N * l))) * lam ^ i ∧
      Analysis.cn i (fun x ↦ vPerpC N l X g Mt x k) ≤
        Cs * (γ + CX) ^ es * (G₁ / N * (lam / (N * l))) * lam ^ i) := by
  have hγ := hX.one_le_γ
  have hCX := hX.CX_pos
  have hg := hE.smooth
  have hsupp := hE.supp
  have hlam0 : 0 ≤ lam := by linarith [hE.one_le_lam]
  obtain ⟨hre, him, -, -, -, -⟩ :=
    contDiff_parAK_re_im X Mt γ CX ℓ' hX N hN l hl g hg hsupp Mt
  have hXs := contDiff_of_phaseHyp X Mt γ CX ℓ' hX
  have hPX := contDiff_perpGrad hXs
  have hParS : ContDiff ℝ ∞ (vParS N l X g Mt) := by
    unfold vParS
    fun_prop
  have hParC : ContDiff ℝ ∞ (vParC N l X g Mt) := by
    unfold vParC
    fun_prop
  have hPerpS : ContDiff ℝ ∞ (vPerpS N l X g Mt) := by
    unfold vPerpS; exact (contDiff_perpGrad him).neg
  have hPerpC : ContDiff ℝ ∞ (vPerpC N l X g Mt) := by
    unfold vPerpC; exact contDiff_perpGrad hre
  have hsup := vParts_eq_zero_of_notMem X Mt γ CX ℓ' hX N hN l hl g hg hsupp Mt
  refine ⟨⟨hParS, hParC, hPerpS, hPerpC⟩, hsup, fun i hi k ↦ ?_⟩
  obtain ⟨hPS, hPC, hQS, hQC⟩ := hst X Mt γ CX ℓ' hX N hN l hl g _ lam hE i Mt (by omega)
  have hGl : G₁ * l / (N * l) = G₁ / N := by field_simp
  rw [hGl] at hPS hPC hQS hQC
  have hA0 : 0 ≤ Cs * (γ + CX) ^ es * (G₁ / N * lam ^ i) := by positivity
  have hB0 : 0 ≤ Cs * (γ + CX) ^ es * (G₁ / N * (lam / (N * l)) * lam ^ i) := by positivity
  have hcomp_le : ∀ (F : R2 → R2) (r : ℝ), 0 ≤ r → cnormV i F ≤ ENNReal.ofReal r →
      Analysis.cn i (fun x ↦ F x k) ≤ r := by
    intro F r hr hF
    apply cn_le_of_cnorm_le hr
    refine le_trans ?_ hF
    unfold cnormV
    fin_cases k
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hcomp_le _ _ hA0 hPS).trans (le_of_eq (by ring))
  · exact (hcomp_le _ _ hA0 hPC).trans (le_of_eq (by ring))
  · exact (hcomp_le _ _ hB0 hQS).trans (le_of_eq (by ring))
  · exact (hcomp_le _ _ hB0 hQC).trans (le_of_eq (by ring))

/-- The combined velocity packets `w₀ = S g₀ - C g₁` and `w₁ = C g₀ + S g₁` of a coefficient pair,
where each packet `S g = PS g + QS g`, `C g = PC g + QC g` splits into a part `PS`, `PC` along `∇⊥X`
and a transverse part `QS`, `QC`. If the four parts of `g₀` and of `g₁` are smooth, vanish off the
supports of `g₀` and `g₁` (which lie in the ball of radius `ℓ'`), and have `C^i` norms at most
`A * lam ^ i` along `∇⊥X` and `B * lam ^ i` transverse, with `B ≤ A`, then the combinations and
their transverse parts are smooth and supported in the ball, have `C^i` norms at most
`4 * A * lam ^ i` and `2 * B * lam ^ i`, and have the same component along `∇X`. -/
theorem quad_pres_packets_combine {PS PC QS QC : (R2 → ℝ) → R2 → R2} {X g₀ g₁ : R2 → ℝ}
    {ℓ' A B lam : ℝ}
    {m : ℕ} (hBA : B ≤ A) (hlam0 : 0 ≤ lam)
    (hE₀ : tsupport g₀ ⊆ Metric.ball (0 : R2) ℓ') (hE₁ : tsupport g₁ ⊆ Metric.ball (0 : R2) ℓ')
    (hp0 : (ContDiff ℝ ∞ (PS g₀) ∧ ContDiff ℝ ∞ (PC g₀) ∧ ContDiff ℝ ∞ (QS g₀) ∧
      ContDiff ℝ ∞ (QC g₀)) ∧
      (∀ x, x ∉ tsupport g₀ → PS g₀ x = 0 ∧ PC g₀ x = 0 ∧ QS g₀ x = 0 ∧ QC g₀ x = 0) ∧
      (∀ i ≤ m, ∀ k : Fin 2,
        Analysis.cn i (fun x ↦ PS g₀ x k) ≤ A * lam ^ i ∧
        Analysis.cn i (fun x ↦ PC g₀ x k) ≤ A * lam ^ i ∧
        Analysis.cn i (fun x ↦ QS g₀ x k) ≤ B * lam ^ i ∧
        Analysis.cn i (fun x ↦ QC g₀ x k) ≤ B * lam ^ i))
    (hp1 : (ContDiff ℝ ∞ (PS g₁) ∧ ContDiff ℝ ∞ (PC g₁) ∧ ContDiff ℝ ∞ (QS g₁) ∧
      ContDiff ℝ ∞ (QC g₁)) ∧
      (∀ x, x ∉ tsupport g₁ → PS g₁ x = 0 ∧ PC g₁ x = 0 ∧ QS g₁ x = 0 ∧ QC g₁ x = 0) ∧
      (∀ i ≤ m, ∀ k : Fin 2,
        Analysis.cn i (fun x ↦ PS g₁ x k) ≤ A * lam ^ i ∧
        Analysis.cn i (fun x ↦ PC g₁ x k) ≤ A * lam ^ i ∧
        Analysis.cn i (fun x ↦ QS g₁ x k) ≤ B * lam ^ i ∧
        Analysis.cn i (fun x ↦ QC g₁ x k) ≤ B * lam ^ i))
    (hortS : ∀ g x, PS g x 0 * pd 0 X x + PS g x 1 * pd 1 X x = 0)
    (hortC : ∀ g x, PC g x 0 * pd 0 X x + PC g x 1 * pd 1 X x = 0) :
    let w0 : R2 → R2 := fun x ↦ (PS g₀ x + QS g₀ x) - (PC g₁ x + QC g₁ x)
    let w1 : R2 → R2 := fun x ↦ (PC g₀ x + QC g₀ x) + (PS g₁ x + QS g₁ x)
    let wp0 : R2 → R2 := fun x ↦ QS g₀ x - QC g₁ x
    let wp1 : R2 → R2 := fun x ↦ QC g₀ x + QS g₁ x
    (ContDiff ℝ ∞ w0 ∧ ContDiff ℝ ∞ w1 ∧ ContDiff ℝ ∞ wp0 ∧ ContDiff ℝ ∞ wp1) ∧
    (∀ k : Fin 2, tsupport (fun x ↦ w0 x k) ⊆ Metric.ball (0 : R2) ℓ' ∧
      tsupport (fun x ↦ w1 x k) ⊆ Metric.ball (0 : R2) ℓ' ∧
      tsupport (fun x ↦ wp0 x k) ⊆ Metric.ball (0 : R2) ℓ' ∧
      tsupport (fun x ↦ wp1 x k) ⊆ Metric.ball (0 : R2) ℓ') ∧
    (∀ i ≤ m, ∀ k : Fin 2,
      Analysis.cn i (fun x ↦ w0 x k) ≤ 4 * A * lam ^ i ∧ Analysis.cn i (fun x ↦ w1 x k) ≤
        4 * A * lam ^ i ∧
      Analysis.cn i (fun x ↦ wp0 x k) ≤ 2 * B * lam ^ i ∧ Analysis.cn i (fun x ↦ wp1 x k) ≤
        2 * B * lam ^ i) ∧
    (∀ x, w0 x 0 * pd 0 X x + w0 x 1 * pd 1 X x = wp0 x 0 * pd 0 X x + wp0 x 1 * pd 1 X x) ∧
    (∀ x, w1 x 0 * pd 0 X x + w1 x 1 * pd 1 X x = wp1 x 0 * pd 0 X x + wp1 x 1 * pd 1 X x) := by
  intro w0 w1 wp0 wp1
  obtain ⟨⟨hPS0, hPC0, hQS0, hQC0⟩, hsup0, hb0⟩ := hp0
  obtain ⟨⟨hPS1, hPC1, hQS1, hQC1⟩, hsup1, hb1⟩ := hp1
  have hvS0 : ContDiff ℝ ∞ (fun x ↦ PS g₀ x + QS g₀ x) := hPS0.add hQS0
  have hvC0 : ContDiff ℝ ∞ (fun x ↦ PC g₀ x + QC g₀ x) := hPC0.add hQC0
  have hvS1 : ContDiff ℝ ∞ (fun x ↦ PS g₁ x + QS g₁ x) := hPS1.add hQS1
  have hvC1 : ContDiff ℝ ∞ (fun x ↦ PC g₁ x + QC g₁ x) := hPC1.add hQC1
  have hU : tsupport g₀ ∪ tsupport g₁ ⊆ Metric.ball (0 : R2) ℓ' := Set.union_subset hE₀ hE₁
  have hclosed : IsClosed (tsupport g₀ ∪ tsupport g₁) :=
    (isClosed_tsupport _).union (isClosed_tsupport _)
  have hts : ∀ (f : R2 → ℝ), (∀ x, x ∉ tsupport g₀ ∪ tsupport g₁ → f x = 0) →
      tsupport f ⊆ Metric.ball (0 : R2) ℓ' := by
    intro f hf
    refine (closure_minimal (fun x hx ↦ ?_) hclosed).trans hU
    by_contra hxg; exact hx (hf x hxg)
  have hz : ∀ x, x ∉ tsupport g₀ ∪ tsupport g₁ → ∀ k : Fin 2,
      w0 x k = 0 ∧ w1 x k = 0 ∧ wp0 x k = 0 ∧ wp1 x k = 0 := by
    intro x hx k
    rw [Set.mem_union, not_or] at hx
    obtain ⟨a1, a2, a3, a4⟩ := hsup0 x hx.1
    obtain ⟨b1, b2, b3, b4⟩ := hsup1 x hx.2
    have e0 : w0 x = 0 := by
      change PS g₀ x + QS g₀ x - (PC g₁ x + QC g₁ x) = 0; rw [a1, a3, b2, b4]; simp
    have e1 : w1 x = 0 := by grind
    have e2 : wp0 x = 0 := by change QS g₀ x - QC g₁ x = 0; rw [a3, b4]; simp
    have e3 : wp1 x = 0 := by change QC g₀ x + QS g₁ x = 0; rw [a4, b3]; simp
    rw [e0, e1, e2, e3]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hfin : ∀ (F : R2 → R2), ContDiff ℝ ∞ F → (∀ x, x ∉ tsupport g₀ ∪ tsupport g₁ → F x = 0) →
      ∀ (i : ℕ) (k : Fin 2), ContDiff ℝ i (fun x ↦ F x k) ∧
      Analysis.cnorm i (fun x ↦ F x k) ≠ ⊤ := by
    intro F hF hF0 i k
    have hs : ContDiff ℝ i (fun x ↦ F x k) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).contDiff.comp hF).of_le
        (by exact_mod_cast le_top)
    have hT : tsupport (fun x ↦ F x k) ⊆ Metric.ball (0 : R2) ℓ' :=
      hts _ fun x hx ↦ by rw [hF0 x hx]; rfl
    exact ⟨hs, (Analysis.cnorm_lt_top hs (hasCompactSupport_of_tsupport_subset_ball hT)).ne⟩
  have zPS0 : ∀ x, x ∉ tsupport g₀ ∪ tsupport g₁ → PS g₀ x = 0 := fun x hx ↦
    (hsup0 x (fun h ↦ hx (Or.inl h))).1
  have zPC0 : ∀ x, x ∉ tsupport g₀ ∪ tsupport g₁ → PC g₀ x = 0 := fun x hx ↦
    (hsup0 x (fun h ↦ hx (Or.inl h))).2.1
  have zQS0 : ∀ x, x ∉ tsupport g₀ ∪ tsupport g₁ → QS g₀ x = 0 := fun x hx ↦
    (hsup0 x (fun h ↦ hx (Or.inl h))).2.2.1
  have zQC0 : ∀ x, x ∉ tsupport g₀ ∪ tsupport g₁ → QC g₀ x = 0 := fun x hx ↦
    (hsup0 x (fun h ↦ hx (Or.inl h))).2.2.2
  have zPS1 : ∀ x, x ∉ tsupport g₀ ∪ tsupport g₁ → PS g₁ x = 0 := fun x hx ↦
    (hsup1 x (fun h ↦ hx (Or.inr h))).1
  have zPC1 : ∀ x, x ∉ tsupport g₀ ∪ tsupport g₁ → PC g₁ x = 0 := fun x hx ↦
    (hsup1 x (fun h ↦ hx (Or.inr h))).2.1
  have zQS1 : ∀ x, x ∉ tsupport g₀ ∪ tsupport g₁ → QS g₁ x = 0 := fun x hx ↦
    (hsup1 x (fun h ↦ hx (Or.inr h))).2.2.1
  have zQC1 : ∀ x, x ∉ tsupport g₀ ∪ tsupport g₁ → QC g₁ x = 0 := fun x hx ↦
    (hsup1 x (fun h ↦ hx (Or.inr h))).2.2.2
  have hsum4 : ∀ (i : ℕ) (k : Fin 2) (F1 F2 F3 F4 : R2 → R2) (s3 s4 : ℝ),
      (ContDiff ℝ i (fun x ↦ F1 x k) ∧ Analysis.cnorm i (fun x ↦ F1 x k) ≠ ⊤) →
      (ContDiff ℝ i (fun x ↦ F2 x k) ∧ Analysis.cnorm i (fun x ↦ F2 x k) ≠ ⊤) →
      (ContDiff ℝ i (fun x ↦ F3 x k) ∧ Analysis.cnorm i (fun x ↦ F3 x k) ≠ ⊤) →
      (ContDiff ℝ i (fun x ↦ F4 x k) ∧ Analysis.cnorm i (fun x ↦ F4 x k) ≠ ⊤) →
      |s3| = 1 → |s4| = 1 →
      Analysis.cn i (fun x ↦ (F1 x k + F2 x k) + (s3 * F3 x k + s4 * F4 x k)) ≤
        Analysis.cn i (fun x ↦ F1 x k) + Analysis.cn i (fun x ↦ F2 x k) +
          (Analysis.cn i (fun x ↦ F3 x k) + Analysis.cn i (fun x ↦ F4 x k)) := by
    intro i k F1 F2 F3 F4 s3 s4 h1 h2 h3 h4 hs3 hs4
    have h3' : ContDiff ℝ i (fun x ↦ s3 * F3 x k) := contDiff_const.mul h3.1
    have h4' : ContDiff ℝ i (fun x ↦ s4 * F4 x k) := contDiff_const.mul h4.1
    have e3 : Analysis.cn i (fun x ↦ s3 * F3 x k) = Analysis.cn i (fun x ↦ F3 x k) := by
      rw [Analysis.cn_smul, hs3, one_mul]
    have e4 : Analysis.cn i (fun x ↦ s4 * F4 x k) = Analysis.cn i (fun x ↦ F4 x k) := by
      rw [Analysis.cn_smul, hs4, one_mul]
    have f3 : Analysis.cnorm i (fun x ↦ s3 * F3 x k) ≠ ⊤ :=
      ne_top_of_le_ne_top h3.2 (cnorm_const_mul_le_of_abs_le_one _ (by rw [hs3]))
    have f4 : Analysis.cnorm i (fun x ↦ s4 * F4 x k) ≠ ⊤ :=
      ne_top_of_le_ne_top h4.2 (cnorm_const_mul_le_of_abs_le_one _ (by rw [hs4]))
    have f12 : Analysis.cnorm i (fun x ↦ F1 x k + F2 x k) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h1.2, h2.2⟩)
          (Analysis.cnorm_add_le h1.1 h2.1)
    have f34 : Analysis.cnorm i (fun x ↦ s3 * F3 x k + s4 * F4 x k) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨f3, f4⟩) (Analysis.cnorm_add_le h3' h4')
    calc Analysis.cn i (fun x ↦ (F1 x k + F2 x k) + (s3 * F3 x k + s4 * F4 x k))
        ≤ Analysis.cn i (fun x ↦ F1 x k + F2 x k) + Analysis.cn i (fun x ↦
          s3 * F3 x k + s4 * F4 x k) :=
          Analysis.cn_add_le (h1.1.add h2.1) (h3'.add h4') f12 f34
      _ ≤ (Analysis.cn i (fun x ↦ F1 x k) + Analysis.cn i (fun x ↦ F2 x k)) +
            (Analysis.cn i (fun x ↦ s3 * F3 x k) + Analysis.cn i (fun x ↦ s4 * F4 x k)) :=
          add_le_add (Analysis.cn_add_le h1.1 h2.1 h1.2 h2.2) (Analysis.cn_add_le h3' h4' f3 f4)
      _ = _ := by rw [e3, e4]
  refine ⟨⟨hvS0.sub hvC1, hvC0.add hvS1, hQS0.sub hQC1, hQC0.add hQS1⟩, fun k ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun i hi k ↦ ⟨?_, ?_, ?_, ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact hts _ fun x hx ↦ (hz x hx k).1
  · exact hts _ fun x hx ↦ (hz x hx k).2.1
  · exact hts _ fun x hx ↦ (hz x hx k).2.2.1
  · exact hts _ fun x hx ↦ (hz x hx k).2.2.2
  · obtain ⟨c1, -, c3, -⟩ := hb0 i hi k
    obtain ⟨-, d2, -, d4⟩ := hb1 i hi k
    have hfun : (fun x ↦ w0 x k) = fun x ↦ (PS g₀ x k + QS g₀ x k) +
        ((-1) * PC g₁ x k + (-1) * QC g₁ x k) := by
      funext x
      change ((PS g₀ x + QS g₀ x) - (PC g₁ x + QC g₁ x)) k = _
      simp only [PiLp.sub_apply, PiLp.add_apply]; ring
    rw [hfun]
    refine (hsum4 i k _ _ _ _ (-1) (-1) (hfin _ hPS0 zPS0 i k) (hfin _ hQS0 zQS0 i k)
        (hfin _ hPC1 zPC1 i k)
      (hfin _ hQC1 zQC1 i k) (by norm_num) (by norm_num)).trans ?_
    have t3 : B * lam ^ i ≤ A * lam ^ i := mul_le_mul_of_nonneg_right hBA (pow_nonneg hlam0 _)
    linarith [c1, c3.trans t3, d2, d4.trans t3]
  · obtain ⟨-, c2, -, c4⟩ := hb0 i hi k
    obtain ⟨d1, -, d3, -⟩ := hb1 i hi k
    have hfun : (fun x ↦ w1 x k) = fun x ↦ (PC g₀ x k + QC g₀ x k) +
        (1 * PS g₁ x k + 1 * QS g₁ x k) := by
      funext x
      change ((PC g₀ x + QC g₀ x) + (PS g₁ x + QS g₁ x)) k = _
      simp only [PiLp.add_apply]; ring
    rw [hfun]
    refine (hsum4 i k _ _ _ _ 1 1 (hfin _ hPC0 zPC0 i k) (hfin _ hQC0 zQC0 i k)
        (hfin _ hPS1 zPS1 i k)
      (hfin _ hQS1 zQS1 i k) (by norm_num) (by norm_num)).trans ?_
    have t3 : B * lam ^ i ≤ A * lam ^ i := mul_le_mul_of_nonneg_right hBA (pow_nonneg hlam0 _)
    linarith [c2, c4.trans t3, d1, d3.trans t3]
  · obtain ⟨-, -, c3, -⟩ := hb0 i hi k
    obtain ⟨-, -, -, d4⟩ := hb1 i hi k
    have hfun : (fun x ↦ wp0 x k) = fun x ↦ QS g₀ x k + (-1) * QC g₁ x k := by
      funext x; change (QS g₀ x - QC g₁ x) k = _
      simp only [PiLp.sub_apply]; ring
    rw [hfun]
    obtain ⟨s1, f1⟩ := hfin _ hQS0 zQS0 i k
    obtain ⟨s2, f2⟩ := hfin _ hQC1 zQC1 i k
    have s2' : ContDiff ℝ i (fun x ↦ (-1) * QC g₁ x k) := contDiff_const.mul s2
    have f2' : Analysis.cnorm i (fun x ↦ (-1) * QC g₁ x k) ≠ ⊤ :=
      ne_top_of_le_ne_top f2 (cnorm_const_mul_le_of_abs_le_one _ (by norm_num))
    calc Analysis.cn i (fun x ↦ QS g₀ x k + (-1) * QC g₁ x k)
        ≤ Analysis.cn i (fun x ↦ QS g₀ x k) + Analysis.cn i (fun x ↦ (-1) * QC g₁ x k) :=
          Analysis.cn_add_le s1 s2' f1 f2'
      _ = Analysis.cn i (fun x ↦ QS g₀ x k) + Analysis.cn i (fun x ↦ QC g₁ x k) := by
          rw [Analysis.cn_smul]; norm_num
      _ ≤ _ := by linarith [c3, d4]
  · obtain ⟨-, -, -, c4⟩ := hb0 i hi k
    obtain ⟨-, -, d3, -⟩ := hb1 i hi k
    have hfun : (fun x ↦ wp1 x k) = fun x ↦ QC g₀ x k + QS g₁ x k := by rfl
    rw [hfun]
    obtain ⟨s1, f1⟩ := hfin _ hQC0 zQC0 i k
    obtain ⟨s2, f2⟩ := hfin _ hQS1 zQS1 i k
    calc Analysis.cn i (fun x ↦ QC g₀ x k + QS g₁ x k)
        ≤ Analysis.cn i (fun x ↦ QC g₀ x k) + Analysis.cn i (fun x ↦ QS g₁ x k) :=
          Analysis.cn_add_le s1 s2 f1 f2
      _ ≤ _ := by linarith [c4, d3]
  · change ((PS g₀ x + QS g₀ x) - (PC g₁ x + QC g₁ x)) 0 * pd 0 X x +
        ((PS g₀ x + QS g₀ x) - (PC g₁ x + QC g₁ x)) 1 * pd 1 X x =
      (QS g₀ x - QC g₁ x) 0 * pd 0 X x + (QS g₀ x - QC g₁ x) 1 * pd 1 X x
    simp only [PiLp.sub_apply, PiLp.add_apply]
    linear_combination hortS g₀ x - hortC g₁ x
  · change ((PC g₀ x + QC g₀ x) + (PS g₁ x + QS g₁ x)) 0 * pd 0 X x +
        ((PC g₀ x + QC g₀ x) + (PS g₁ x + QS g₁ x)) 1 * pd 1 X x =
      (QC g₀ x + QS g₁ x) 0 * pd 0 X x + (QC g₀ x + QS g₁ x) 1 * pd 1 X x
    simp only [PiLp.add_apply]
    linear_combination hortC g₀ x + hortS g₁ x

/-- Bounds on the combined velocity packets of a coefficient pair, from the bounds on their
parts. -/
private theorem exists_cnorm_quad_pres_le_aux_W (imax : ℕ) (Cs : ℝ) (es : ℕ) (hCs : 0 ≤ Cs)
    (hst : ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
        EnvHyp g ℓ' G0 lam (N * l) imax →
        ∀ j K : ℕ, j + 2 * K + 2 ≤ imax →
          cnormV j (vParS N l X g K) ≤
            ENNReal.ofReal (Cs * (γ + CX) ^ es * (G0 / (N * l) * lam ^ j)) ∧
          cnormV j (vParC N l X g K) ≤
            ENNReal.ofReal (Cs * (γ + CX) ^ es * (G0 / (N * l) * lam ^ j)) ∧
          cnormV j (vPerpS N l X g K) ≤
            ENNReal.ofReal (Cs * (γ + CX) ^ es * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) ∧
          cnormV j (vPerpC N l X g K) ≤
            ENNReal.ofReal (Cs * (γ + CX) ^ es * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)))
    (X : R2 → ℝ) (Mt : ℕ) (γ CX ℓ' : ℝ) (hX : PhaseHyp X Mt γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l) (g₀ g₁ : R2 → ℝ) (G₁ lam : ℝ) (hG₁ : 0 ≤ G₁)
    (hE₀ : EnvHyp g₀ ℓ' (G₁ * l) lam (N * l) imax) (hE₁ : EnvHyp g₁ ℓ' (G₁ * l) lam (N * l) imax)
    (m : ℕ) (hm : m + 2 * Mt + 2 ≤ imax) :
    let w0 : R2 → R2 := fun x ↦ vS N l X g₀ Mt x - vC N l X g₁ Mt x
    let w1 : R2 → R2 := fun x ↦ vC N l X g₀ Mt x + vS N l X g₁ Mt x
    let wp0 : R2 → R2 := fun x ↦ vPerpS N l X g₀ Mt x - vPerpC N l X g₁ Mt x
    let wp1 : R2 → R2 := fun x ↦ vPerpC N l X g₀ Mt x + vPerpS N l X g₁ Mt x
    (ContDiff ℝ ∞ w0 ∧ ContDiff ℝ ∞ w1 ∧ ContDiff ℝ ∞ wp0 ∧ ContDiff ℝ ∞ wp1) ∧
    (∀ k : Fin 2, tsupport (fun x ↦ w0 x k) ⊆ Metric.ball (0 : R2) ℓ' ∧
      tsupport (fun x ↦ w1 x k) ⊆ Metric.ball (0 : R2) ℓ' ∧
      tsupport (fun x ↦ wp0 x k) ⊆ Metric.ball (0 : R2) ℓ' ∧
      tsupport (fun x ↦ wp1 x k) ⊆ Metric.ball (0 : R2) ℓ') ∧
    (∀ i ≤ m, ∀ k : Fin 2,
      Analysis.cn i (fun x ↦ w0 x k) ≤ 4 * Cs * (γ + CX) ^ es * (G₁ / N) * lam ^ i ∧
      Analysis.cn i (fun x ↦ w1 x k) ≤ 4 * Cs * (γ + CX) ^ es * (G₁ / N) * lam ^ i ∧
      Analysis.cn i (fun x ↦ wp0 x k) ≤
        2 * Cs * (γ + CX) ^ es * (G₁ / N * (lam / (N * l))) * lam ^ i ∧
      Analysis.cn i (fun x ↦ wp1 x k) ≤
        2 * Cs * (γ + CX) ^ es * (G₁ / N * (lam / (N * l))) * lam ^ i) ∧
    (∀ x, w0 x 0 * pd 0 X x + w0 x 1 * pd 1 X x = wp0 x 0 * pd 0 X x + wp0 x 1 * pd 1 X x) ∧
    (∀ x, w1 x 0 * pd 0 X x + w1 x 1 * pd 1 X x = wp1 x 0 * pd 0 X x + wp1 x 1 * pd 1 X x) ∧
    (∀ (k : Fin 2) (x : R2),
      requad 0 (uMpacket Mt N (fun y ↦ (l : ℝ) * X y) g₀ k x).1
        (uMpacket Mt N (fun y ↦ (l : ℝ) * X y) g₀ k x).2 0
        + requad 1 (uMpacket Mt N (fun y ↦ (l : ℝ) * X y) g₁ k x).1
            (uMpacket Mt N (fun y ↦ (l : ℝ) * X y) g₁ k x).2 0 = w0 x k ∧
      requad 0 (uMpacket Mt N (fun y ↦ (l : ℝ) * X y) g₀ k x).1
        (uMpacket Mt N (fun y ↦ (l : ℝ) * X y) g₀ k x).2 1
        + requad 1 (uMpacket Mt N (fun y ↦ (l : ℝ) * X y) g₁ k x).1
            (uMpacket Mt N (fun y ↦ (l : ℝ) * X y) g₁ k x).2 1 = w1 x k) := by
  intro w0 w1 wp0 wp1
  have hlam1 := hE₀.one_le_lam
  have hratio : lam / (N * l) ≤ 1 := (div_le_one (by positivity)).mpr hE₀.lam_le
  have hBA : Cs * (γ + CX) ^ es * (G₁ / N * (lam / (N * l))) ≤ Cs * (γ + CX) ^ es * (G₁ / N) := by
    have := hX.one_le_γ; have := hX.CX_pos
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc G₁ / N * (lam / (N * l)) ≤ G₁ / N * 1 := by gcongr
      _ = G₁ / N := mul_one _
  obtain ⟨hs, hsupp, hb, hd0, hd1⟩ := quad_pres_packets_combine (X := X) (lam := lam)
    (PS := fun g ↦ vParS N l X g Mt) (PC := fun g ↦ vParC N l X g Mt)
      (QS := fun g ↦ vPerpS N l X g Mt)
    (QC := fun g ↦ vPerpC N l X g Mt) hBA (zero_le_one.trans hlam1) hE₀.supp hE₁.supp
    (exists_cnorm_quad_pres_le_aux_pieces imax Cs es hCs hst X Mt γ CX ℓ' hX N hN l hl
      g₀ G₁ lam hG₁ hE₀ m hm)
    (exists_cnorm_quad_pres_le_aux_pieces imax Cs es hCs hst X Mt γ CX ℓ' hX N hN l hl
      g₁ G₁ lam hG₁ hE₁ m hm)
    (fun g x ↦ by
      simp only [vParS, PiLp.smul_apply, smul_eq_mul]
      linear_combination (-(N * l * (parAK N (phiL l X) g Mt x).re)) *
          perpGrad_dot_grad_eq_zero X x)
    (fun g x ↦ by
      simp only [vParC, PiLp.smul_apply, smul_eq_mul]
      linear_combination (-(N * l * (parAK N (phiL l X) g Mt x).im)) *
          perpGrad_dot_grad_eq_zero X x)
  refine ⟨hs, hsupp, fun i hi k ↦ ?_, hd0, hd1, fun k x ↦ ?_⟩
  · obtain ⟨b1, b2, b3, b4⟩ := hb i hi k
    exact ⟨b1.trans_eq (by ring), b2.trans_eq (by ring), b3.trans_eq (by ring),
        b4.trans_eq (by ring)⟩
  · rw [uMpacket_eq_vS_vC X Mt γ CX ℓ' hX N hN l hl g₀ hE₀.smooth hE₀.supp k x,
      uMpacket_eq_vS_vC X Mt γ CX ℓ' hX N hN l hl g₁ hE₁.smooth hE₁.supp k x]
    unfold requad
    simp only [ite_true, one_ne_zero, ite_false]
    constructor
    · change vS N l X g₀ Mt x k + -vC N l X g₁ Mt x k = (vS N l X g₀ Mt x - vC N l X g₁ Mt x) k
      rw [PiLp.sub_apply]; ring
    · change vC N l X g₀ Mt x k + vS N l X g₁ Mt x k = (vC N l X g₀ Mt x + vS N l X g₁ Mt x) k
      rw [PiLp.add_apply]

/-- The coefficients of the dot product of two vector presentations with the same number of
harmonics, written as the sum over pairs of harmonics `l₁ + l₂ = l` and `|l₁ - l₂| = l` with the
product to sum weights. -/
theorem pres_dot_coef_eq (U V : Fin 2 → Analysis.Pres) (hU : (U 1).L = (U 0).L)
    (hV : (V 1).L = (V 0).L) (t : ℝ) (l : ℕ) (s : Fin 2) (x : R2) :
    (Analysis.Pres.dot U V).g l s t x =
      if l ≤ (U 0).L + (V 0).L then
        ∑ l₁ ∈ Finset.range ((U 0).L + 1), ∑ l₂ ∈ Finset.range ((V 0).L + 1),
          (if s = 0 then
            ((if l₁ + l₂ = l then
                (((U 0).g l₁ 0 t x * (V 0).g l₂ 1 t x + (U 1).g l₁ 0 t x * (V 1).g l₂ 1 t x) +
                  ((U 0).g l₁ 1 t x * (V 0).g l₂ 0 t x + (U 1).g l₁ 1 t x * (V 1).g l₂ 0 t x)) /
                    2 else 0) +
             (if ((l₁ : ℤ) - l₂).natAbs = l then
                (((l₁ : ℤ) - l₂).sign : ℝ) *
                  (((U 0).g l₁ 0 t x * (V 0).g l₂ 1 t x + (U 1).g l₁ 0 t x * (V 1).g l₂ 1 t x) -
                    ((U 0).g l₁ 1 t x * (V 0).g l₂ 0 t x + (U 1).g l₁ 1 t x * (V 1).g l₂ 0 t x)) /
                      2 else 0))
          else
            ((if l₁ + l₂ = l then
                (((U 0).g l₁ 1 t x * (V 0).g l₂ 1 t x + (U 1).g l₁ 1 t x * (V 1).g l₂ 1 t x) -
                  ((U 0).g l₁ 0 t x * (V 0).g l₂ 0 t x + (U 1).g l₁ 0 t x * (V 1).g l₂ 0 t x)) /
                    2 else 0) +
             (if ((l₁ : ℤ) - l₂).natAbs = l then
                (((U 0).g l₁ 1 t x * (V 0).g l₂ 1 t x + (U 1).g l₁ 1 t x * (V 1).g l₂ 1 t x) +
                    ((U 0).g l₁ 0 t x * (V 0).g l₂ 0 t x + (U 1).g l₁ 0 t x * (V 1).g l₂ 0 t x)) /
                      2 else 0)))
      else 0 := by
  unfold Analysis.Pres.dot Analysis.Pres.add Analysis.Pres.coef Analysis.Pres.mul
  simp only [hU, hV]
  by_cases hl : l ≤ (U 0).L + (V 0).L
  · simp only [hl, ite_true]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
    have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    rcases hs with rfl | rfl
    · simp only [ite_true]
      split_ifs <;> ring
    · simp only [one_ne_zero, ite_false]
      split_ifs <;> ring
  · simp only [hl, ite_false, add_zero]

/-- Arithmetic of the quadratic bound: the two contributions add up to a constant times
`(γ + CX) ^ (es + 1) G₁ G₂ λ ^ (m + 1)/N`. -/
theorem quad_bound_arith (m L l₁ l₂ : ℕ) (N lam G1 G2 Cs b γ CX : ℝ) (es : ℕ)
    (hN : 0 < N) (hlam : 1 ≤ lam) (hG1 : 0 ≤ G1) (hG2 : 0 ≤ G2) (hCs : 0 ≤ Cs) (hb : b = γ + CX)
    (hγ : 1 ≤ γ) (hCX : 0 < CX) (hl₁ : 1 ≤ l₁) (hl₂ : l₂ ≤ L) :
    2 * (2 ^ m * (((m : ℝ) + 1) * (G2 * (4 * Cs * b ^ es * (G1 / N)) * lam ^ (m + 1)))) +
      2 * (4 ^ m * (((m : ℝ) + 1) ^ 2 *
        (N * l₂ * (2 * γ + CX) * G2 * (2 * Cs * b ^ es * (G1 / N * (lam / (N * l₁)))) * lam ^ m))) ≤
      ((8 * 2 ^ m * ((m : ℝ) + 1) + 8 * 4 ^ m * ((m : ℝ) + 1) ^ 2) * Cs) * b ^ (es + 1) *
        (G1 * G2 * ((L : ℝ) + 1) / N * lam ^ (m + 1)) := by
  have hb1 : 1 ≤ b := by rw [hb]; linarith
  have hb0 : 0 ≤ b := by linarith
  have hl₁R : (1 : ℝ) ≤ l₁ := by exact_mod_cast hl₁
  have hl₂R : (l₂ : ℝ) ≤ L := by exact_mod_cast hl₂
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hbes : b ^ es ≤ b ^ (es + 1) := by
    rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hb1
  have tA : 2 * (2 ^ m * (((m : ℝ) + 1) * (G2 * (4 * Cs * b ^ es * (G1 / N)) * lam ^ (m + 1)))) ≤
      (8 * 2 ^ m * ((m : ℝ) + 1) * Cs) * b ^ (es + 1) *
        (G1 * G2 * ((L : ℝ) + 1) / N * lam ^ (m + 1)) := by
    have e : 2 * (2 ^ m * (((m : ℝ) + 1) * (G2 * (4 * Cs * b ^ es * (G1 / N)) * lam ^ (m + 1)))) =
        (8 * 2 ^ m * ((m : ℝ) + 1) * Cs) * b ^ es * (G1 * G2 * 1 / N * lam ^ (m + 1)) := by ring
    rw [e]
    apply mul_le_mul (mul_le_mul_of_nonneg_left hbes (by positivity)) _ (by positivity)
        (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_right _ hN.le
    exact mul_le_mul_of_nonneg_left hL1 (by positivity)
  have tB : 2 * (4 ^ m * (((m : ℝ) + 1) ^ 2 *
        (N * l₂ * (2 * γ + CX) * G2 * (2 * Cs * b ^ es * (G1 / N * (lam / (N * l₁)))) * lam ^ m))) ≤
      (8 * 4 ^ m * ((m : ℝ) + 1) ^ 2 * Cs) * b ^ (es + 1) *
        (G1 * G2 * ((L : ℝ) + 1) / N * lam ^ (m + 1)) := by
    have e : 2 * (4 ^ m * (((m : ℝ) + 1) ^ 2 *
        (N * l₂ * (2 * γ + CX) * G2 * (2 * Cs * b ^ es * (G1 / N * (lam / (N * l₁)))) * lam ^ m))) =
        (4 * 4 ^ m * ((m : ℝ) + 1) ^ 2 * Cs) * ((2 * γ + CX) * b ^ es) *
          (G1 * G2 * ((l₂ : ℝ) / l₁) / N * lam ^ (m + 1)) * (N / N) := by ring
    rw [e, div_self hN.ne', mul_one]
    have h1 : (2 * γ + CX) * b ^ es ≤ 2 * b ^ (es + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg hb0 es]
    have h2 : (l₂ : ℝ) / l₁ ≤ (L : ℝ) + 1 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc (4 * 4 ^ m * ((m : ℝ) + 1) ^ 2 * Cs) * ((2 * γ + CX) * b ^ es) *
          (G1 * G2 * ((l₂ : ℝ) / l₁) / N * lam ^ (m + 1))
        ≤ (4 * 4 ^ m * ((m : ℝ) + 1) ^ 2 * Cs) * (2 * b ^ (es + 1)) *
          (G1 * G2 * ((L : ℝ) + 1) / N * lam ^ (m + 1)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) _ (by positivity)
              (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply div_le_div_of_nonneg_right _ hN.le
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  calc _ ≤ _ := add_le_add tA tB
    _ = _ := by ring

/-- The product to sum weights `1/2 ± σ/2` with `|σ| ≤ 1` are at most 1. -/
theorem abs_product_to_sum_weights_le (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂] (σ : ℝ)
    (hσ : |σ| ≤ 1) :
    |(if c₁ then (1 / 2 : ℝ) else 0) + (if c₂ then σ / 2 else 0)| ≤ 1 ∧
    |(if c₁ then (1 / 2 : ℝ) else 0) - (if c₂ then σ / 2 else 0)| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hσ
  constructor <;> split_ifs <;> (rw [abs_le]; constructor <;> linarith)

/-- The sign of an integer has absolute value at most 1. -/
theorem abs_int_sign_le_one (z : ℤ) : |((z.sign : ℤ) : ℝ)| ≤ 1 := by
  rcases lt_trichotomy z 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
  · rw [h, Int.sign_zero]; norm_num
  · rw [Int.sign_eq_one_of_pos h]; norm_num

/-- A combination `α f + β g` with `|α|, |β| ≤ 1` of smooth functions is smooth with `C^m` norm at
most the sum. -/
theorem cnorm_combination_le {m : ℕ} {f g : R2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {α β : ℝ} (hα : |α| ≤ 1) (hβ : |β| ≤ 1) :
    ContDiff ℝ ∞ (fun x ↦ α * f x + β * g x) ∧
    Analysis.cnorm m (fun x ↦ α * f x + β * g x) ≤ Analysis.cnorm m f + Analysis.cnorm m g := by
  refine ⟨(contDiff_const.mul hf).add (contDiff_const.mul hg), ?_⟩
  have hm : ∀ {F : R2 → ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ m F :=
    fun hF ↦ hF.of_le (by exact_mod_cast le_top)
  exact (Analysis.cnorm_add_le (hm (contDiff_const.mul hf)) (hm (contDiff_const.mul hg))).trans
    (add_le_add (cnorm_const_mul_le_of_abs_le_one f hα) (cnorm_const_mul_le_of_abs_le_one g hβ))

/-- The coefficients of the dot product `Pres.dot U V` of two presentations with at most `L` bands,
from bounds on the pairwise products `U₀ V₀ + U₁ V₁` of their coefficients: if every such product is
smooth with `C^m` norm at most `cb`, then every coefficient of the dot product is smooth with `C^m`
norm at most `(L + 1) ^ 2 * (cb + cb)`. -/
theorem pres_dot_g_cnorm_le (U V : Fin 2 → Analysis.Pres) (hU : (U 1).L = (U 0).L)
    (hV : (V 1).L = (V 0).L)
    {t cb : ℝ} {m L : ℕ} (hUL : (U 0).L ≤ L) (hVL : (V 0).L ≤ L)
    (hPi : ∀ l₁ ≤ (U 0).L, ∀ l₂ ≤ (V 0).L, ∀ a b : Fin 2,
      ContDiff ℝ ∞ (fun x ↦ (U 0).g l₁ a t x * (V 0).g l₂ b t x +
        (U 1).g l₁ a t x * (V 1).g l₂ b t x) ∧
      Analysis.cnorm m (fun x ↦ (U 0).g l₁ a t x * (V 0).g l₂ b t x +
        (U 1).g l₁ a t x * (V 1).g l₂ b t x) ≤
        ENNReal.ofReal cb) (l : ℕ) (s : Fin 2) :
    ContDiff ℝ ∞ ((Analysis.Pres.dot U V).g l s t) ∧
      Analysis.cnorm m ((Analysis.Pres.dot U V).g l s t) ≤
        ENNReal.ofReal (((L : ℝ) + 1) ^ 2 * (cb + cb)) := by
  set Pi : Fin 2 → Fin 2 → ℕ → ℕ → R2 → ℝ := fun a b l₁ l₂ x ↦
    (U 0).g l₁ a t x * (V 0).g l₂ b t x + (U 1).g l₁ a t x * (V 1).g l₂ b t x
  set E : ℕ → ℕ → R2 → ℝ := fun l₁ l₂ x ↦
    (if s = 0 then
      ((if l₁ + l₂ = l then (Pi 0 1 l₁ l₂ x + Pi 1 0 l₁ l₂ x) / 2 else 0) +
       (if ((l₁ : ℤ) - l₂).natAbs = l then
          (((l₁ : ℤ) - l₂).sign : ℝ) * (Pi 0 1 l₁ l₂ x - Pi 1 0 l₁ l₂ x) / 2 else 0))
    else
      ((if l₁ + l₂ = l then (Pi 1 1 l₁ l₂ x - Pi 0 0 l₁ l₂ x) / 2 else 0) +
       (if ((l₁ : ℤ) - l₂).natAbs =
          l then (Pi 1 1 l₁ l₂ x + Pi 0 0 l₁ l₂ x) / 2 else 0))) with hEdef
  have hE : ∀ l₁ ≤ (U 0).L, ∀ l₂ ≤ (V 0).L, ContDiff ℝ ∞ (E l₁ l₂) ∧
      Analysis.cnorm m (E l₁ l₂) ≤ ENNReal.ofReal cb + ENNReal.ofReal cb := by
    intro l₁ hl₁ l₂ hl₂
    have hσ := abs_int_sign_le_one ((l₁ : ℤ) - l₂)
    have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    rcases hs with rfl | rfl
    · obtain ⟨w1, w2⟩ := abs_product_to_sum_weights_le (l₁ + l₂ = l)
          (((l₁ : ℤ) - l₂).natAbs = l) _ hσ
      obtain ⟨f1, f2⟩ := hPi l₁ hl₁ l₂ hl₂ 0 1
      obtain ⟨g1, g2⟩ := hPi l₁ hl₁ l₂ hl₂ 1 0
      have hfun : E l₁ l₂ = fun x ↦
          ((if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) + (if ((l₁ : ℤ) - l₂).natAbs = l then
              (((l₁ : ℤ) - l₂).sign : ℝ) / 2 else 0)) * Pi 0 1 l₁ l₂ x +
          ((if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) - (if ((l₁ : ℤ) - l₂).natAbs = l then
              (((l₁ : ℤ) - l₂).sign : ℝ) / 2 else 0)) * Pi 1 0 l₁ l₂ x := by grind
      rw [hfun]
      obtain ⟨c1, c2⟩ := cnorm_combination_le (m := m) f1 g1 w1 w2
      exact ⟨c1, c2.trans (add_le_add f2 g2)⟩
    · obtain ⟨w1, w2⟩ := abs_product_to_sum_weights_le (l₁ + l₂ = l)
          (((l₁ : ℤ) - l₂).natAbs = l) 1
        (by norm_num)
      obtain ⟨f1, f2⟩ := hPi l₁ hl₁ l₂ hl₂ 1 1
      obtain ⟨g1, g2⟩ := hPi l₁ hl₁ l₂ hl₂ 0 0
      have hfun : E l₁ l₂ = fun x ↦
          ((if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) + (if ((l₁ : ℤ) - l₂).natAbs = l then
              (1 : ℝ) / 2 else 0)) * Pi 1 1 l₁ l₂ x +
          (-((if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) - (if ((l₁ : ℤ) - l₂).natAbs = l then
              (1 : ℝ) / 2 else 0))) * Pi 0 0 l₁ l₂ x := by grind
      rw [hfun]
      obtain ⟨c1, c2⟩ := cnorm_combination_le (m := m) f1 g1 w1
          (by rw [abs_neg]; exact w2)
      exact ⟨c1, c2.trans (add_le_add f2 g2)⟩
  have hexp : ∀ x, (Analysis.Pres.dot U V).g l s t x = if l ≤ (U 0).L + (V 0).L then
      ∑ l₁ ∈ Finset.range ((U 0).L + 1), ∑ l₂ ∈ Finset.range ((V 0).L + 1), E l₁ l₂ x else 0 := by
    intro x
    rw [pres_dot_coef_eq U V hU hV t l s x]
  by_cases hl : l ≤ (U 0).L + (V 0).L
  swap
  · have hz : (Analysis.Pres.dot U V).g l s t = fun _ ↦ 0 := by
      funext x; rw [hexp x, ite_eq_right hl]
    rw [hz, Analysis.cnorm_zero]
    exact ⟨contDiff_const, bot_le⟩
  have hfunD : (Analysis.Pres.dot U V).g l s t =
      fun x ↦ ∑ l₁ ∈ Finset.range ((U 0).L + 1), ∑ l₂ ∈ Finset.range ((V 0).L + 1), E l₁ l₂ x := by
    grind
  rw [hfunD]
  have hEs : ∀ l₁ < (U 0).L + 1, ∀ l₂ < (V 0).L + 1, ContDiff ℝ ∞ (E l₁ l₂) := fun l₁ h1 l₂ h2 ↦
    (hE l₁ (by omega) l₂ (by omega)).1
  have hinner : ∀ l₁ < (U 0).L + 1,
      ContDiff ℝ ∞ (fun x ↦ ∑ l₂ ∈ Finset.range ((V 0).L + 1), E l₁ l₂ x) :=
    fun l₁ h1 ↦ ContDiff.sum fun l₂ h2 ↦ hEs l₁ h1 l₂ (Finset.mem_range.mp h2)
  refine ⟨ContDiff.sum fun l₁ h1 ↦ hinner l₁ (Finset.mem_range.mp h1), ?_⟩
  have hm : ∀ {F : R2 → ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ m F :=
    fun hF ↦ hF.of_le (by exact_mod_cast le_top)
  have hsumE : Analysis.cnorm m
      (fun x ↦ ∑ l₁ ∈ Finset.range ((U 0).L + 1), ∑ l₂ ∈ Finset.range ((V 0).L + 1), E l₁ l₂ x) ≤
        ∑ _ ∈ Finset.range ((U 0).L + 1), ∑ _ ∈ Finset.range ((V 0).L + 1),
          (ENNReal.ofReal cb + ENNReal.ofReal cb) := by
    refine (Analysis.cnorm_finset_sum_le m (fun l₁ x ↦ ∑ l₂ ∈ Finset.range ((V 0).L + 1), E l₁ l₂ x)
      ((U 0).L + 1) (fun l₁ h1 ↦ hm (hinner l₁ h1))).trans (Finset.sum_le_sum fun l₁ h1 ↦ ?_)
    have h1' := Finset.mem_range.mp h1
    refine (Analysis.cnorm_finset_sum_le m (fun l₂ ↦ E l₁ l₂) ((V 0).L + 1)
      (fun l₂ h2 ↦ hm (hEs l₁ h1' l₂ h2))).trans (Finset.sum_le_sum fun l₂ h2 ↦ ?_)
    exact (hE l₁ (by omega) l₂ (by have := Finset.mem_range.mp h2; omega)).2
  refine hsumE.trans ?_
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range]
  rcases le_or_gt 0 cb with hcb0 | hcbneg
  · rw [← ENNReal.ofReal_add hcb0 hcb0, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hPQ : ((((U 0).L + 1) * ((V 0).L + 1) : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by
      have h1 : (((U 0).L + 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hUL
      have h2 : (((V 0).L + 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hVL
      push_cast at h1 h2 ⊢
      nlinarith [h1, h2, (by positivity : (0 : ℝ) ≤ ((U 0).L : ℝ) + 1),
        (by positivity : (0 : ℝ) ≤ ((V 0).L : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_right hPQ (by linarith)
  · rw [ENNReal.ofReal_of_nonpos hcbneg.le, add_zero, smul_zero, smul_zero]
    exact bot_le

/-- The quadratic bound of Lemma 4.7. For presentations `P`, `Q` with at most `L` harmonics, none on
harmonic 0, and envelopes of sizes `G₁ l` and `G₂` on harmonic `l`, every coefficient of the
transport `uM(P) · ∇Q` in presentation form is smooth and at most
`C (γ + CX) ^ e G₁ G₂ (L + 1)³ λ ^ (m + 1)/N` in `C^m`, with `C` and `e` depending only on `m`, `Mt`
and `L`. -/
theorem exists_cnorm_quad_pres_le : ∀ (m Mt L : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (Xt : ℝ → R2 → ℝ) (t : ℝ) (γ CX ℓ' : ℝ), PhaseHyp (Xt t) Mt γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (P Q : Analysis.Pres) (G1 G2 lam : ℝ), 0 ≤ G1 → 0 ≤ G2 →
      P.L ≤ L → Q.L ≤ L →
      (∀ s : Fin 2, P.g 0 s t = fun _ ↦ 0) → (∀ s : Fin 2, Q.g 0 s t = fun _ ↦ 0) →
      (∀ l : ℕ, 1 ≤ l → l ≤ P.L → ∀ s : Fin 2,
          EnvHyp (P.g l s t) ℓ' (G1 * l) lam (N * l) (m + 2 * Mt + 2)) →
      (∀ l : ℕ, 1 ≤ l → l ≤ Q.L → ∀ s : Fin 2,
          EnvHyp (Q.g l s t) ℓ' G2 lam (N * l) (m + 2 * Mt + 2)) →
      ∀ (l : ℕ) (s : Fin 2),
        ContDiff ℝ ∞
          ((Analysis.Pres.dot (fun q ↦ uMpres Mt Xt N P q) (fun q ↦ presGrad Xt N q Q)).g l s t) ∧
        Analysis.cnorm m
          ((Analysis.Pres.dot (fun q ↦ uMpres Mt Xt N P q) (fun q ↦ presGrad Xt N q Q)).g l s t) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e *
            (G1 * G2 * ((L : ℝ) + 1) ^ 3 / N * lam ^ (m + 1))) := by
  intro m Mt L
  obtain ⟨Cs, hCs, es, hst⟩ := exists_cnormV_vParts_le (m + 2 * Mt + 2)
  set κ : ℝ := (8 * 2 ^ m * ((m : ℝ) + 1) + 8 * 4 ^ m * ((m : ℝ) + 1) ^ 2) * Cs
  refine ⟨2 * κ, by positivity, es + 1, ?_⟩
  intro Xt t γ CX ℓ' hX N hN P Q G1 G2 lam hG1 hG2 hPL hQL hP0 hQ0 hEP hEQ l s
  have hγ := hX.one_le_γ
  have hCX := hX.CX_pos
  obtain ⟨hXsm, hXbd⟩ := abs_iteratedPartialDeriv_phase_le (Xt t) Mt γ CX ℓ' hX
  have hN0 : 0 < N := by linarith
  have hUg : ∀ (q : Fin 2) (l₁ : ℕ) (a : Fin 2) (x : R2), (uMpres Mt Xt N P q).g l₁ a t x =
      ∑ q' : Fin 2, requad q' (uMpacket Mt N (fun y ↦ (l₁ : ℝ) * Xt t y) (P.g l₁ q' t) q x).1
        (uMpacket Mt N (fun y ↦ (l₁ : ℝ) * Xt t y) (P.g l₁ q' t) q x).2 a := fun q l₁ a x ↦ rfl
  have hVg0 : ∀ (q : Fin 2) (l₂ : ℕ) (x : R2), (presGrad Xt N q Q).g l₂ 0 t x =
      pd q (Q.g l₂ 0 t) x - Q.g l₂ 1 t x * (N * l₂ * pd q (Xt t) x) := fun q l₂ x ↦ rfl
  have hVg1 : ∀ (q : Fin 2) (l₂ : ℕ) (x : R2), (presGrad Xt N q Q).g l₂ 1 t x =
      pd q (Q.g l₂ 1 t) x + Q.g l₂ 0 t x * (N * l₂ * pd q (Xt t) x) := fun q l₂ x ↦ rfl
  have hU0 : ∀ (q : Fin 2) (a : Fin 2) (x : R2), (uMpres Mt Xt N P q).g 0 a t x = 0 := by
    intro q a x
    rw [hUg]
    have hz : ∀ q' : Fin 2, uMpacket Mt N (fun y ↦ ((0 : ℕ) : ℝ) * Xt t y) (P.g 0 q' t) q x =
        (0, 0) :=
      fun q' ↦ uMpacket_eq_zero_off isClosed_empty (fun y _ ↦ by rw [hP0 q']) N _ Mt q x
        (Set.notMem_empty x)
    simp only [Fin.sum_univ_two, hz, requad, ite_true, one_ne_zero, ite_false, neg_zero]
    split_ifs <;> simp
  have hV0 : ∀ (q : Fin 2) (b : Fin 2) (x : R2), (presGrad Xt N q Q).g 0 b t x = 0 := by
    intro q b x
    have hpd : ∀ b', pd q (Q.g 0 b' t) x = 0 := fun b' ↦ by rw [hQ0 b']; simp [pd]
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · rw [hVg0, hpd, hQ0 1]; simp
    · rw [hVg1, hpd, hQ0 0]; simp
  set Pi : Fin 2 → Fin 2 → ℕ → ℕ → R2 → ℝ := fun a b l₁ l₂ x ↦
    (uMpres Mt Xt N P 0).g l₁ a t x * (presGrad Xt N 0 Q).g l₂ b t x +
      (uMpres Mt Xt N P 1).g l₁ a t x * (presGrad Xt N 1 Q).g l₂ b t x with hPidef
  set cb : ℝ := κ * (γ + CX) ^ (es + 1) * (G1 * G2 * ((L : ℝ) + 1) / N * lam ^ (m + 1)) with hcb
  have hPi : ∀ l₁ ≤ P.L, ∀ l₂ ≤ Q.L, ∀ a b : Fin 2,
      ContDiff ℝ ∞ (Pi a b l₁ l₂) ∧ Analysis.cnorm m (Pi a b l₁ l₂) ≤ ENNReal.ofReal cb := by
    intro l₁ hl₁ l₂ hl₂ a b
    rcases Nat.eq_zero_or_pos l₁ with h10 | h1p
    · subst h10
      have : Pi a b 0 l₂ = fun _ ↦ 0 := by funext x; rw [hPidef]; simp only [hU0]; ring
      rw [this]; exact ⟨contDiff_const, by rw [Analysis.cnorm_zero]; exact bot_le⟩
    rcases Nat.eq_zero_or_pos l₂ with h20 | h2p
    · subst h20
      have : Pi a b l₁ 0 = fun _ ↦ 0 := by funext x; rw [hPidef]; simp only [hV0]; ring
      rw [this]; exact ⟨contDiff_const, by rw [Analysis.cnorm_zero]; exact bot_le⟩
    have hlam : 1 ≤ lam := (hEP l₁ h1p hl₁ 0).one_le_lam
    obtain ⟨⟨sw0, sw1, swp0, swp1⟩, hsupW, hbW, hpar0, hpar1, hid⟩ :=
      exists_cnorm_quad_pres_le_aux_W (m + 2 * Mt + 2) Cs es hCs hst (Xt t) Mt γ CX ℓ' hX N hN l₁
        h1p (P.g l₁ 0 t) (P.g l₁ 1 t) G1 lam hG1 (hEP l₁ h1p hl₁ 0) (hEP l₁ h1p hl₁ 1) m le_rfl
    have hQd : ∀ b' : Fin 2, ContDiff ℝ ∞ (Q.g l₂ b' t) ∧ tsupport (Q.g l₂ b' t) ⊆
        Metric.ball (0 : R2) ℓ' ∧
        ∀ i ≤ m + 1, Analysis.cn i (Q.g l₂ b' t) ≤ G2 * lam ^ i := by
      intro b'
      have hE := hEQ l₂ h2p hl₂ b'
      refine ⟨hE.smooth, hE.supp, fun i hi ↦ ?_⟩
      exact cn_le_of_cnorm_le (by positivity) (hE.bound i (by omega))
    set Bw : ℝ := 4 * Cs * (γ + CX) ^ es * (G1 / N)
    set Bp : ℝ := 2 * Cs * (γ + CX) ^ es * (G1 / N * (lam / (N * l₁)))
    have hBw0 : 0 ≤ Bw := by positivity
    have hBp0 : 0 ≤ Bp := by positivity
    have harith := quad_bound_arith m L l₁ l₂ N lam G1 G2 Cs (γ + CX) γ CX es
        hN0 hlam hG1 hG2
      hCs rfl hγ hCX h1p (hl₂.trans hQL)
    have hUW : ∀ (k : Fin 2) (x : R2),
        (uMpres Mt Xt N P k).g l₁ 0 t x =
          (vS N l₁ (Xt t) (P.g l₁ 0 t) Mt x - vC N l₁ (Xt t) (P.g l₁ 1 t) Mt x) k ∧
        (uMpres Mt Xt N P k).g l₁ 1 t x =
          (vC N l₁ (Xt t) (P.g l₁ 0 t) Mt x + vS N l₁ (Xt t) (P.g l₁ 1 t) Mt x) k := by
      intro k x
      obtain ⟨e0, e1⟩ := hid k x
      rw [hUg, hUg, Fin.sum_univ_two, Fin.sum_univ_two]
      exact ⟨e0, e1⟩
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · obtain ⟨hh, hhs, hhb⟩ := hQd 0
      obtain ⟨hh', hh's, hh'b⟩ := hQd 1
      have hcore := cnorm_velocity_dot_grad_le (Xt t) γ CX ℓ' hγ hCX hXsm hXbd m N l₂ lam G2
          Bw Bp (-1) hN0.le hlam
        hG2 hBw0 hBp0 (by norm_num) _ _ hh hh' hhs hh's hhb hh'b _ _ sw0 swp0 (fun k ↦ (hsupW k).1)
        (fun k ↦ (hsupW k).2.2.1) (fun i hi k ↦ (hbW i hi k).1)
          (fun i hi k ↦ (hbW i hi k).2.2.1) hpar0
      have hfun : Pi 0 0 l₁ l₂ = fun x ↦ ∑ k : Fin 2,
          (vS N l₁ (Xt t) (P.g l₁ 0 t) Mt x - vC N l₁ (Xt t) (P.g l₁ 1 t) Mt x) k *
            (pd k (Q.g l₂ 0 t) x + (-1) * (Q.g l₂ 1 t x * (N * ↑l₂ * pd k (Xt t) x))) := by
        funext x; rw [hPidef, Fin.sum_univ_two]
        simp only [(hUW 0 x).1, (hUW 1 x).1, hVg0]; ring
      rw [hfun]
      exact ⟨hcore.1, hcore.2.trans (ENNReal.ofReal_le_ofReal harith)⟩
    · obtain ⟨hh, hhs, hhb⟩ := hQd 1
      obtain ⟨hh', hh's, hh'b⟩ := hQd 0
      have hcore := cnorm_velocity_dot_grad_le (Xt t) γ CX ℓ' hγ hCX hXsm hXbd m N l₂ lam G2
          Bw Bp 1 hN0.le hlam
        hG2 hBw0 hBp0 (by norm_num) _ _ hh hh' hhs hh's hhb hh'b _ _ sw0 swp0 (fun k ↦ (hsupW k).1)
        (fun k ↦ (hsupW k).2.2.1) (fun i hi k ↦ (hbW i hi k).1)
          (fun i hi k ↦ (hbW i hi k).2.2.1) hpar0
      have hfun : Pi 0 1 l₁ l₂ = fun x ↦ ∑ k : Fin 2,
          (vS N l₁ (Xt t) (P.g l₁ 0 t) Mt x - vC N l₁ (Xt t) (P.g l₁ 1 t) Mt x) k *
            (pd k (Q.g l₂ 1 t) x + 1 * (Q.g l₂ 0 t x * (N * ↑l₂ * pd k (Xt t) x))) := by cas
      rw [hfun]
      exact ⟨hcore.1, hcore.2.trans (ENNReal.ofReal_le_ofReal harith)⟩
    · obtain ⟨hh, hhs, hhb⟩ := hQd 0
      obtain ⟨hh', hh's, hh'b⟩ := hQd 1
      have hcore := cnorm_velocity_dot_grad_le (Xt t) γ CX ℓ' hγ hCX hXsm hXbd m N l₂ lam G2
          Bw Bp (-1) hN0.le hlam
        hG2 hBw0 hBp0 (by norm_num) _ _ hh hh' hhs hh's hhb hh'b _ _ sw1 swp1
          (fun k ↦ (hsupW k).2.1)
        (fun k ↦ (hsupW k).2.2.2) (fun i hi k ↦ (hbW i hi k).2.1)
          (fun i hi k ↦ (hbW i hi k).2.2.2) hpar1
      have hfun : Pi 1 0 l₁ l₂ = fun x ↦ ∑ k : Fin 2,
          (vC N l₁ (Xt t) (P.g l₁ 0 t) Mt x + vS N l₁ (Xt t) (P.g l₁ 1 t) Mt x) k *
            (pd k (Q.g l₂ 0 t) x + (-1) * (Q.g l₂ 1 t x * (N * ↑l₂ * pd k (Xt t) x))) := by
        funext x; rw [hPidef, Fin.sum_univ_two]
        simp only [(hUW 0 x).2, (hUW 1 x).2, hVg0]; ring
      rw [hfun]
      exact ⟨hcore.1, hcore.2.trans (ENNReal.ofReal_le_ofReal harith)⟩
    · obtain ⟨hh, hhs, hhb⟩ := hQd 1
      obtain ⟨hh', hh's, hh'b⟩ := hQd 0
      have hcore := cnorm_velocity_dot_grad_le (Xt t) γ CX ℓ' hγ hCX hXsm hXbd m N l₂ lam G2
          Bw Bp 1 hN0.le hlam
        hG2 hBw0 hBp0 (by norm_num) _ _ hh hh' hhs hh's hhb hh'b _ _ sw1 swp1
          (fun k ↦ (hsupW k).2.1)
        (fun k ↦ (hsupW k).2.2.2) (fun i hi k ↦ (hbW i hi k).2.1)
          (fun i hi k ↦ (hbW i hi k).2.2.2) hpar1
      have hfun : Pi 1 1 l₁ l₂ = fun x ↦ ∑ k : Fin 2,
          (vC N l₁ (Xt t) (P.g l₁ 0 t) Mt x + vS N l₁ (Xt t) (P.g l₁ 1 t) Mt x) k *
            (pd k (Q.g l₂ 1 t) x + 1 * (Q.g l₂ 0 t x * (N * ↑l₂ * pd k (Xt t) x))) := by cas
      rw [hfun]
      exact ⟨hcore.1, hcore.2.trans (ENNReal.ofReal_le_ofReal harith)⟩
  exact (pres_dot_g_cnorm_le (fun q ↦ uMpres Mt Xt N P q) (fun q ↦ presGrad Xt N q Q) rfl
      rfl hPL hQL hPi
    l s).imp id fun h ↦ h.trans_eq (congrArg ENNReal.ofReal (by rw [hcb]; ring))

/-- A power of `log N` is eventually beaten by any positive power of `N`: `a (log N) ^ e ≤ N ^ b`
for `N` large. -/
theorem polylog_absorb (a e b : ℝ) (hb : 0 < b) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → a * Real.log N ^ e ≤ N ^ b := by
  have hlo := (isLittleO_log_rpow_rpow_atTop e hb).bound (c := 1 / (|a| + 1)) (by positivity)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨max T 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have h := hT N ((le_max_left _ _).trans hN)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hN1) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h
  have ha1 : 0 < |a| + 1 := by positivity
  have hL0 : 0 ≤ Real.log N ^ e := Real.rpow_nonneg (Real.log_nonneg hN1) _
  have hNb : 0 ≤ N ^ b := Real.rpow_nonneg (by linarith) _
  calc a * Real.log N ^ e ≤ |a| * Real.log N ^ e := mul_le_mul_of_nonneg_right (le_abs_self a) hL0
    _ ≤ |a| * (1 / (|a| + 1) * N ^ b) := mul_le_mul_of_nonneg_left h (abs_nonneg a)
    _ = (|a| / (|a| + 1)) * N ^ b := by ring
    _ ≤ 1 * N ^ b := by
        apply mul_le_mul_of_nonneg_right _ hNb
        rw [div_le_one ha1]; linarith
    _ = N ^ b := one_mul _

end Layer
end BoussinesqBlowup
