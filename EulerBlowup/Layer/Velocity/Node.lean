/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.NodeJets

public import EulerBlowup.Layer.Velocity.Node.Values
public import BoussinesqBlowup.Layer.Stage.LayerSizes.Norms

/-!
# The packet velocity at the node

Sizes at the node of the fields of Lemma 4.2. The explicit packet velocity has gradient within
`C (γ + CX) ^ e G0 (λ + |Hess X| + 1/r₀) / (N l)` of the shear `g(0) cos ϑ shear(N ∇X(0))` and
value at most `C (γ + CX) ^ e G0 / (N l)` (`lemma42ringv_node_size`), one order better for a packet
that is flat at the node (`lemma42ringv_node_flat`). The same bounds hold for the true velocity
`KN Kop xc` at the site (`fderiv_KN_packet_approx`, `norm_KN_packet_zero_le`,
`lemma42ringv_site_flat`, `norm_KN_packet_zero_le_of_flat`). The values of `vKRing` and of the
second derivatives of the stream function at the node are in
`EulerBlowup.Layer.Velocity.Node.Values`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

/-- Vector identity that regroups the derivative of the packet velocity at the node. -/
private theorem lemma42ringv_node_size_aux_vec (r δ t : ℝ) (u v w : R2) (hr : r ≠ 0) :
    -(r⁻¹ • (Layer.perp u + δ • w)) - t • Layer.perp v = -(r⁻¹ • Layer.perp (u + (r * t) • v)) +
      (-(r⁻¹ * δ)) • w := by
  ext j
  fin_cases j <;> simp [Layer.perp, e] <;> field_simp <;> ring

/-- Components of `x e 0 + y e 1 + c v`. -/
private theorem lemma42ringv_node_size_aux_comp (x y c : ℝ) (v : R2) :
    (x • e 0 + y • e 1 + c • v) 0 = x + c * v 0 ∧ (x • e 0 + y • e 1 + c • v) 1 = y + c * v 1 := by
  constructor <;> simp [e]

/-- Triangle bound for the real part of a unit phase times a sum of complex terms. -/
private theorem lemma42ringv_node_size_aux_cplx (E D Da Db A S : ℂ) (hE : ‖E‖ = 1) (x y q : ℝ) :
    |(E * (D + Complex.I * (Da * x + y * Db) + Complex.I * (q : ℂ) * A - S * y * x)).re| ≤
      ‖D‖ + (‖Da‖ * |x| + |y| * ‖Db‖) + |q| * ‖A‖ + ‖S‖ * |y| * |x| := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, hE, one_mul]
  have h1 : ‖S * (y : ℂ) * (x : ℂ)‖ = ‖S‖ * |y| * |x| := by norm_num
  have h2 : ‖Complex.I * (Da * x + y * Db)‖ ≤ ‖Da‖ * |x| + |y| * ‖Db‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
  have h3 : ‖Complex.I * (q : ℂ) * A‖ = |q| * ‖A‖ := by norm_num
  calc ‖D + Complex.I * (Da * x + y * Db) + Complex.I * (q : ℂ) * A - S * y * x‖
      ≤ ‖D + Complex.I * (Da * x + y * Db) + Complex.I * (q : ℂ) * A‖ + ‖S * (y : ℂ) * (x : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ (‖D + Complex.I * (Da * x + y * Db)‖ + ‖Complex.I * (q : ℂ) * A‖) +
        ‖S * (y : ℂ) * (x : ℂ)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ((‖D‖ + ‖Complex.I * (Da * x + y * Db)‖) + ‖Complex.I * (q : ℂ) * A‖) +
        ‖S * (y : ℂ) * (x : ℂ)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ _ := by rw [h1, h3]; gcongr

/-- Triangle bound `|Re (E (Da + i A x))| ≤ ‖Da‖ + ‖A‖ |x|` for a unit `E`. -/
private theorem lemma42ringv_node_size_aux_cplx1 (E Da A : ℂ) (hE : ‖E‖ = 1) (x : ℝ) :
    |(E * (Da + Complex.I * A * x)).re| ≤ ‖Da‖ + ‖A‖ * |x| := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, hE, one_mul]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The entries of a basis vector are at most 1 in absolute value. -/
private theorem lemma42ringv_node_size_aux_delta (b : Fin 2) : |(e 1 : R2) b| ≤ 1 := by
  fin_cases b <;> simp [e]

/-- At the node the explicit packet velocity has gradient within
`C (γ + CX) ^ e G0 (λ + |Hess X| + 1/r₀) / (N l)` of the shear `g(0) cos ϑ shear(N ∇X(0))`, and its
value is at most `C (γ + CX) ^ e G0 / (N l)`. -/
private theorem lemma42ringv_node_size : ∀ (rg : RingGeom) (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHypRing rg g ℓ' G0 lam (N * l) imax →
      ∀ (K : ℕ), 2 * K + 2 ≤ imax → ∀ (ϑ : ℝ),
        ‖fderiv ℝ (vKRing rg xc N (Layer.phiL l X) ϑ g K) 0 -
          g 0 • (Real.cos ϑ • Layer.shearCLM (N • Layer.gradV X 0))‖ ≤
            C * (γ + CX) ^ e' * G0 * ((lam + hessSize X + rg.r₀⁻¹) / (N * l)) ∧
          ‖vKRing rg xc N (Layer.phiL l X) ϑ g K 0‖ ≤ C * (γ + CX) ^ e' * G0 / (N * l) := by
  intro rg imax
  obtain ⟨Ca, hCa, ea, hak⟩ := exists_cnormOnC_aRing_le rg imax
  have hr0 := rg.r₀_pos
  refine ⟨64 * rg.r₀⁻¹ * imax * Ca, by positivity, ea + 2, ?_⟩
  intro xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE K hK ϑ
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hP1 : 1 ≤ γ + CX := by linarith
  have hγ0 : 0 < γ := by linarith
  have hG0 := hE.G0_nonneg
  have hlam0 : 0 ≤ lam := le_trans (by positivity) hE.r0inv_le_lam
  have hℓ := h.ℓ'_pos
  have hN0 : 0 < N := by linarith
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hNl : 0 < N * l := by positivity
  have hq1 : lam / (N * l) ≤ 1 := (div_le_one hNl).mpr hE.lam_le
  have hq0 : 0 ≤ lam / (N * l) := by positivity
  have hK1 : (K : ℝ) + 1 ≤ imax := by
    have : K + 1 ≤ imax := by omega
    exact_mod_cast this
  have hH0 : 0 ≤ hessSize X := by unfold hessSize; positivity
  have hg := hE.smooth
  have hsupp := hE.supp
  have hXs : ContDiff ℝ ∞ X := contDiff_of_phaseHypRing _ _ _ _ _ h.hx
  have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
  obtain ⟨hrpos, hrinv⟩ := radN_zero_pos_inv_le rg xc hxc
  have hrne : rg.radN xc 0 ≠ 0 := hrpos.ne'
  have hri0 : 0 < (rg.radN xc 0)⁻¹ := inv_pos.mpr hrpos
  have hgradnorm : ‖Layer.gradV X 0‖ = gradSize X 0 := by
    unfold gradSize; rw [Layer.fderiv_eq_innerSL_gradV, innerSL_apply_norm]
  have hξlo : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Layer.gradV X 0‖ := by
    rw [hgradnorm]; exact h.hx.grad_lower
  have hξhi : ‖Layer.gradV X 0‖ ≤ γ := by rw [hgradnorm]; exact h.hx.grad_upper
  have hc0 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hξpos : 0 < ‖Layer.gradV X 0‖ := hc0.trans_le hξlo
  have hξne : Layer.gradV X 0 ≠ 0 := norm_pos_iff.1 hξpos
  have hNξne : N • Layer.gradV X 0 ≠ 0 := smul_ne_zero hN0.ne' hξne
  have hηn : ‖(l : ℝ) • (N • Layer.gradV X 0)‖ = l * N * ‖Layer.gradV X 0‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0,
        abs_of_pos hN0, mul_assoc]
  have hηγ : ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ≤ N * l * γ := by
    rw [hηn, mul_comm (l : ℝ) N]; exact mul_le_mul_of_nonneg_left hξhi hNl.le
  have hηa : ∀ a : Fin 2, |((l : ℝ) • (N • Layer.gradV X 0)) a| ≤ N * l * γ := fun a ↦
    (abs_apply_le_norm _ a).trans hηγ
  have hηsq : N ^ 2 * Layer.gradSq (Layer.phiL l X) 0 = ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2 := by
    have hpdφ : ∀ i, pd i (Layer.phiL l X) 0 = l * pd i X 0 := by
      intro i; unfold pd Layer.phiL; rw [fderiv_const_mul (hXd 0)]; rfl
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Layer.smul_smul_gradV_apply,
        Layer.smul_smul_gradV_apply]
    unfold Layer.gradSq; rw [hpdφ, hpdφ]; ring
  have ha0 : aRing rg xc N (Layer.phiL l X) g 0 0 =
      ((rg.radN xc 0 * g 0 : ℝ) : ℂ) / ((‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2 : ℝ) : ℂ) := by
    change ((rg.radN xc 0 * g 0 : ℝ) : ℂ) / ((N ^ 2 * Layer.gradSq (Layer.phiL l X) 0 : ℝ) : ℂ) = _
    rw [hηsq]
  have hAs : ∀ k, ContDiff ℝ ∞ (aRing rg xc N (Layer.phiL l X) g k) := fun k ↦ by
    obtain ⟨h1, h2, -, -⟩ := contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp k
    exact Layer.contDiff_of_re_im h1 h2
  have hAd : ∀ k, Differentiable ℝ (aRing rg xc N (Layer.phiL l X) g k) :=
    fun k ↦ (hAs k).differentiable (by simp)
  have hpdAd : ∀ k j, Differentiable ℝ (Layer.pdC j (aRing rg xc N (Layer.phiL l X) g k)) :=
    fun k j ↦
    (Layer.contDiff_pdC_tsupport_subset (hAs k) j).1.differentiable (by simp)
  have h0ball : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') := Metric.mem_ball_self (by positivity)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2) := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hjet0 : ∀ k ≤ K, ‖aRing rg xc N (Layer.phiL l X) g k 0‖ ≤ 2 * U * (lam / (N * l)) ^ k := by
    intro k hk
    have hb := hak xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE 0 k (by omega)
    have := (Layer.norm_jets_zero_le_of_cnormOnC_le (hAs k) h0ball (by positivity)).1 hb
    rw [hU]; refine this.trans_eq ?_; ring
  have hjet0' : ∀ k ≤ K, ‖aRing rg xc N (Layer.phiL l X) g k 0‖ ≤ 2 * U := by
    intro k hk
    refine (hjet0 k hk).trans ?_
    have hp : (lam / (N * l)) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
    calc 2 * U * (lam / (N * l)) ^ k ≤ 2 * U * 1 := by gcongr
      _ = 2 * U := mul_one _
  have hjet1 : ∀ k ≤ K, ∀ i, ‖Layer.pdC i (aRing rg xc N (Layer.phiL l X) g k) 0‖ ≤
      2 * U * lam := by
    intro k hk i
    have hb := hak xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE 1 k (by omega)
    have := (Layer.norm_jets_zero_le_of_cnormOnC_le (hAs k) h0ball (by positivity)).2.1 hb i
    refine this.trans ?_
    rw [hU]
    have hp : (lam / (N * l)) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
    calc 2 * (Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ 1))
        = 2 * (Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2)) * lam * (lam / (N * l)) ^ k := by ring
      _ ≤ 2 * (Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2)) * lam * 1 := by gcongr
      _ = _ := by ring
  have hjet2 : ∀ k ≤ K, ∀ i j, ‖Layer.pdC i (Layer.pdC j (aRing rg xc N (Layer.phiL l X) g k)) 0‖ ≤
      2 * U * lam ^ 2 := by
    intro k hk i j
    have hb := hak xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE 2 k (by omega)
    have := (Layer.norm_jets_zero_le_of_cnormOnC_le (hAs k) h0ball (by positivity)).2.2 hb i j
    refine this.trans ?_
    rw [hU]
    have hp : (lam / (N * l)) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
    calc 2 * (Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ 2))
        = 2 * (Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2)) * lam ^ 2 * (lam / (N * l)) ^ k := by ring
      _ ≤ 2 * (Ca * (γ + CX) ^ ea * (G0 / (N * l) ^ 2)) * lam ^ 2 * 1 := by gcongr
      _ = _ := by ring
  have hAKdef : ARing rg xc N (Layer.phiL l X) g K =
      fun x ↦ ∑ k ∈ Finset.range (K + 1), aRing rg xc N (Layer.phiL l X) g k x := rfl
  have hD1 : ∀ a, Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) =
      fun x ↦ ∑ k ∈ Finset.range (K + 1), Layer.pdC a (aRing rg xc N (Layer.phiL l X) g k) x :=
        fun a ↦ by
    rw [hAKdef]; exact Layer.pdC_finset_sum (fun k _ ↦ hAd k) a
  have hD2 : ∀ a b, Layer.pdC a (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K)) 0 =
      ∑ k ∈ Finset.range (K + 1),
        Layer.pdC a (Layer.pdC b (aRing rg xc N (Layer.phiL l X) g k)) 0 := by
    intro a b; rw [hD1 b, Layer.pdC_finset_sum (fun k _ ↦ hpdAd k b) a]
  have hmemK : ∀ k ∈ Finset.range (K + 1), k ≤ K :=
    fun k hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hnD0 : ‖ARing rg xc N (Layer.phiL l X) g K 0‖ ≤ ((K : ℝ) + 1) * (2 * U) := by
    rw [hAKdef]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (K + 1), ‖aRing rg xc N (Layer.phiL l X) g k 0‖
        ≤ ∑ k ∈ Finset.range (K + 1), 2 * U := Finset.sum_le_sum fun k hk ↦ hjet0' k (hmemK k hk)
      _ = _ := by simp
  have hnD1 : ∀ a, ‖Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0‖ ≤
      ((K : ℝ) + 1) * (2 * U * lam) := by
    intro a
    rw [hD1 a]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (K + 1), ‖Layer.pdC a (aRing rg xc N (Layer.phiL l X) g k) 0‖
        ≤ ∑ k ∈ Finset.range (K + 1), 2 * U * lam := Finset.sum_le_sum fun k hk ↦
          hjet1 k (hmemK k hk) a
      _ = _ := by simp
  have hnD2 : ∀ a b, ‖Layer.pdC a (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K)) 0‖ ≤
      ((K : ℝ) + 1) * (2 * U * lam ^ 2) := by
    intro a b
    rw [hD2 a b]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (K + 1),
          ‖Layer.pdC a (Layer.pdC b (aRing rg xc N (Layer.phiL l X) g k)) 0‖
        ≤ ∑ k ∈ Finset.range (K + 1), 2 * U * lam ^ 2 := Finset.sum_le_sum fun k hk ↦
          hjet2 k (hmemK k hk) a b
      _ = _ := by simp
  have hAK0 : ARing rg xc N (Layer.phiL l X) g K 0 =
      aRing rg xc N (Layer.phiL l X) g 0 0 + ∑ k ∈ Finset.range K,
        aRing rg xc N (Layer.phiL l X) g (k + 1) 0 := by
    change ∑ k ∈ Finset.range (K + 1), aRing rg xc N (Layer.phiL l X) g k 0 = _
    rw [Finset.sum_range_succ']; ring
  have hnS : ‖∑ k ∈ Finset.range K, aRing rg xc N (Layer.phiL l X) g (k + 1) 0‖ ≤
      (K : ℝ) * (2 * U * (lam / (N * l))) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range K, ‖aRing rg xc N (Layer.phiL l X) g (k + 1) 0‖
        ≤ ∑ k ∈ Finset.range K, 2 * U * (lam / (N * l)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk : k + 1 ≤ K := Finset.mem_range.mp hk
          refine (hjet0 (k + 1) hk).trans ?_
          rw [pow_succ]
          have hp : (lam / (N * l)) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
          calc 2 * U * ((lam / (N * l)) ^ k * (lam / (N * l))) =
                2 * U * (lam / (N * l)) * (lam / (N * l)) ^ k := by ring
            _ ≤ 2 * U * (lam / (N * l)) * 1 := by gcongr
            _ = _ := by ring
      _ = _ := by simp
  have hQab : ∀ a b : Fin 2, |pd a (pd b X) 0| ≤ hessSize X := by
    intro a b
    unfold hessSize
    calc |pd a (pd b X) 0| ≤ ∑ b' : Fin 2, |pd a (pd b' X) 0| :=
          Finset.single_le_sum (f := fun b' ↦ |pd a (pd b' X) 0|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ b)
      _ ≤ ∑ a' : Fin 2, ∑ b' : Fin 2, |pd a' (pd b' X) 0| :=
          Finset.single_le_sum (f := fun a' ↦ ∑ b' : Fin 2, |pd a' (pd b' X) 0|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
  have hE1 : ‖Complex.exp (Complex.I * ϑ)‖ = 1 := Complex.norm_exp_I_mul_ofReal ϑ
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 8 * imax * Ca * (γ + CX) ^ (ea + 2) * G0 *
      ((lam + hessSize X) / (N * l)) := ⟨_, rfl⟩
  have hV0 : 0 ≤ 2 * (Ca * (γ + CX) ^ ea * G0) := by positivity
  have hcomp : ∀ a b : Fin 2,
      |pd a (pd b (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K)) 0 +
        rg.radN xc 0 * (g 0 * Real.cos ϑ * ((l : ℝ) • (N • Layer.gradV X 0)) b / ‖(l : ℝ) •
          (N • Layer.gradV X 0)‖ ^ 2) *
          ((l : ℝ) • (N • Layer.gradV X 0)) a| ≤ B := by
    intro a b
    have hid : pd a (pd b (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K)) 0 +
        rg.radN xc 0 * (g 0 * Real.cos ϑ * ((l : ℝ) • (N • Layer.gradV X 0)) b / ‖(l : ℝ) •
          (N • Layer.gradV X 0)‖ ^ 2) *
          ((l : ℝ) • (N • Layer.gradV X 0)) a =
        (Complex.exp (Complex.I * ϑ) *
          (Layer.pdC a (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K)) 0 +
            Complex.I * (Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0 *
              ((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ) : ℂ) +
              ((((l : ℝ) • (N • Layer.gradV X 0)) a : ℝ) : ℂ) *
                Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0) +
            Complex.I * ((((l : ℝ) * N * pd a (pd b X) 0 : ℝ)) : ℂ) *
              ARing rg xc N (Layer.phiL l X) g K 0 -
            (∑ k ∈ Finset.range K, aRing rg xc N (Layer.phiL l X) g (k + 1) 0) *
              ((((l : ℝ) • (N • Layer.gradV X 0)) a : ℝ) : ℂ) *
                ((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ) : ℂ))).re := by
      have hS : ∑ k ∈ Finset.range K, aRing rg xc N (Layer.phiL l X) g (k + 1) 0 =
          ARing rg xc N (Layer.phiL l X) g K 0 - aRing rg xc N (Layer.phiL l X) g 0 0 := by
            rw [hAK0]; ring
      rw [pd_pd_PsiK_ring_zero rg xc hxc X M γ CX ℓ' h N hN l g hg hsupp K ϑ a b]
      have hsplit : Complex.exp (Complex.I * ϑ) *
          (Layer.pdC a (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K)) 0 +
            Complex.I * (Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0 *
              ((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ) : ℂ) +
              ((((l : ℝ) • (N • Layer.gradV X 0)) a : ℝ) : ℂ) *
                Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0) +
            Complex.I * ((((l : ℝ) * N * pd a (pd b X) 0 : ℝ)) : ℂ) *
              ARing rg xc N (Layer.phiL l X) g K 0 -
            ARing rg xc N (Layer.phiL l X) g K 0 *
              ((((l : ℝ) • (N • Layer.gradV X 0)) a : ℝ) : ℂ) *
                ((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ϑ) *
          (Layer.pdC a (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K)) 0 +
            Complex.I * (Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0 *
              ((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ) : ℂ) +
              ((((l : ℝ) • (N • Layer.gradV X 0)) a : ℝ) : ℂ) *
                Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0) +
            Complex.I * ((((l : ℝ) * N * pd a (pd b X) 0 : ℝ)) : ℂ) *
              ARing rg xc N (Layer.phiL l X) g K 0 -
            (∑ k ∈ Finset.range K, aRing rg xc N (Layer.phiL l X) g (k + 1) 0) *
              ((((l : ℝ) • (N • Layer.gradV X 0)) a : ℝ) : ℂ) *
                ((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ϑ) *
          (((rg.radN xc 0 * g 0 * ((l : ℝ) • (N • Layer.gradV X 0)) b / ‖(l : ℝ) •
            (N • Layer.gradV X 0)‖ ^ 2 *
            ((l : ℝ) • (N • Layer.gradV X 0)) a : ℝ)) : ℂ) := by
        rw [hS, ha0]; push_cast; ring
      rw [hsplit, Complex.sub_re, Layer.re_exp_I_mul_ofReal]; ring
    rw [hid]
    refine (lemma42ringv_node_size_aux_cplx (Complex.exp (Complex.I * ϑ))
      (Layer.pdC a (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K)) 0)
      (Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0)
        (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0)
      (ARing rg xc N (Layer.phiL l X) g K 0)
      (∑ k ∈ Finset.range K, aRing rg xc N (Layer.phiL l X) g (k + 1) 0) hE1
      (((l : ℝ) • (N • Layer.gradV X 0)) b) (((l : ℝ) • (N • Layer.gradV X 0)) a)
        ((l : ℝ) * N * pd a (pd b X) 0)).trans ?_
    have t1 := hnD2 a b
    have t2 : ‖Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0‖ *
        |((l : ℝ) • (N • Layer.gradV X 0)) b| ≤
        ((K : ℝ) + 1) * (2 * U * lam) * (N * l * γ) :=
      mul_le_mul (hnD1 a) (hηa b) (abs_nonneg _) (by positivity)
    have t3 : |((l : ℝ) • (N • Layer.gradV X 0)) a| *
        ‖Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0‖ ≤
        (N * l * γ) * (((K : ℝ) + 1) * (2 * U * lam)) :=
      mul_le_mul (hηa a) (hnD1 b) (norm_nonneg _) (by positivity)
    have tq : |(l : ℝ) * N * pd a (pd b X) 0| * ‖ARing rg xc N (Layer.phiL l X) g K 0‖ ≤
        (N * l * hessSize X) * (((K : ℝ) + 1) * (2 * U)) := by
      refine mul_le_mul ?_ hnD0 (norm_nonneg _) (by positivity)
      rw [abs_mul, abs_mul, abs_of_pos hl0, abs_of_pos hN0, mul_comm (l : ℝ) N]
      exact mul_le_mul_of_nonneg_left (hQab a b) hNl.le
    have t4 : ‖∑ k ∈ Finset.range K, aRing rg xc N (Layer.phiL l X) g (k + 1) 0‖ *
        |((l : ℝ) • (N • Layer.gradV X 0)) a| *
        |((l : ℝ) • (N • Layer.gradV X 0)) b| ≤
            (K : ℝ) * (2 * U * (lam / (N * l))) * (N * l * γ) * (N * l * γ) :=
      mul_le_mul (mul_le_mul hnS (hηa a) (abs_nonneg _) (by positivity)) (hηa b) (abs_nonneg _)
            (by positivity)
    have heq : ((K : ℝ) + 1) * (2 * U * lam ^ 2) +
        (((K : ℝ) + 1) * (2 * U * lam) * (N * l * γ) +
          (N * l * γ) * (((K : ℝ) + 1) * (2 * U * lam))) +
        (N * l * hessSize X) * (((K : ℝ) + 1) * (2 * U)) +
        (K : ℝ) * (2 * U * (lam / (N * l))) * (N * l * γ) * (N * l * γ) =
        2 * (Ca * (γ + CX) ^ ea * G0) *
          (((K : ℝ) + 1) * (lam / (N * l)) * (lam / (N * l)) + 2 * ((K : ℝ) + 1) * γ *
            (lam / (N * l)) +
            ((K : ℝ) + 1) * (hessSize X / (N * l)) + K * γ ^ 2 * (lam / (N * l))) := by
      rw [hU]; field_simp; ring
    have hbr : ((K : ℝ) + 1) * (lam / (N * l)) * (lam / (N * l)) + 2 * ((K : ℝ) + 1) * γ *
        (lam / (N * l)) +
            ((K : ℝ) + 1) * (hessSize X / (N * l)) + K * γ ^ 2 * (lam / (N * l)) ≤
        imax * (4 * (γ + CX) ^ 2) * ((lam + hessSize X) / (N * l)) := by
      have hi0 : (0 : ℝ) ≤ imax := Nat.cast_nonneg imax
      have a1 : ((K : ℝ) + 1) * (lam / (N * l)) * (lam / (N * l)) ≤ imax * 1 * (lam / (N * l)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hK1 hq1 hq0 hi0) hq0
      have a2 : ((K : ℝ) + 1) * γ * (lam / (N * l)) ≤ imax * γ * (lam / (N * l)) := by gcongr
      have hKi : (K : ℝ) ≤ imax := by linarith only [hK1]
      have a3 : (K : ℝ) * γ ^ 2 * (lam / (N * l)) ≤ imax * γ ^ 2 * (lam / (N * l)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKi (by positivity)) hq0
      have aH : ((K : ℝ) + 1) * (hessSize X / (N * l)) ≤ imax * (hessSize X / (N * l)) := by gcongr
      have g2 : γ ^ 2 ≤ (γ + CX) ^ 2 := by gcongr; linarith only [hCX]
      have g3 : (1 : ℝ) + 2 * γ + γ ^ 2 ≤ 4 * γ ^ 2 := by nlinarith only [hγ]
      have a4 : (1 : ℝ) + 2 * γ + γ ^ 2 ≤ 4 * (γ + CX) ^ 2 := by linarith only [g2, g3]
      have a5 : (1 : ℝ) ≤ 4 * (γ + CX) ^ 2 := by nlinarith only [hP1]
      have b1 : imax * (1 + 2 * γ + γ ^ 2) * (lam / (N * l)) ≤
          imax * (4 * (γ + CX) ^ 2) * (lam / (N * l)) := by gcongr
      have b2 : imax * 1 * (hessSize X / (N * l)) ≤
          imax * (4 * (γ + CX) ^ 2) * (hessSize X / (N * l)) := by gcongr
      have hsum : (lam + hessSize X) / (N * l) = lam / (N * l) + hessSize X / (N * l) :=
        add_div _ _ _
      rw [hsum]
      linarith only [a1, a2, a3, aH, b1, b2]
    calc ‖Layer.pdC a (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K)) 0‖ +
          (‖Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0‖ *
            |((l : ℝ) • (N • Layer.gradV X 0)) b| +
            |((l : ℝ) • (N • Layer.gradV X 0)) a| *
                ‖Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0‖) +
          |(l : ℝ) * N * pd a (pd b X) 0| * ‖ARing rg xc N (Layer.phiL l X) g K 0‖ +
          ‖∑ k ∈ Finset.range K, aRing rg xc N (Layer.phiL l X) g (k + 1) 0‖ *
              |((l : ℝ) • (N • Layer.gradV X 0)) a| *
            |((l : ℝ) • (N • Layer.gradV X 0)) b|
        ≤ ((K : ℝ) + 1) * (2 * U * lam ^ 2) +
          (((K : ℝ) + 1) * (2 * U * lam) * (N * l * γ) +
                (N * l * γ) * (((K : ℝ) + 1) * (2 * U * lam))) +
          (N * l * hessSize X) * (((K : ℝ) + 1) * (2 * U)) +
          (K : ℝ) * (2 * U * (lam / (N * l))) * (N * l * γ) * (N * l * γ) :=
          add_le_add (add_le_add (add_le_add t1 (add_le_add t2 t3)) tq) t4
      _ = 2 * (Ca * (γ + CX) ^ ea * G0) *
          (((K : ℝ) + 1) * (lam / (N * l)) * (lam / (N * l)) + 2 * ((K : ℝ) + 1) * γ *
            (lam / (N * l)) +
            ((K : ℝ) + 1) * (hessSize X / (N * l)) + K * γ ^ 2 * (lam / (N * l))) := heq
      _ ≤ 2 * (Ca * (γ + CX) ^ ea * G0) *
          (imax * (4 * (γ + CX) ^ 2) * ((lam + hessSize X) / (N * l))) :=
          mul_le_mul_of_nonneg_left hbr hV0
      _ = B := by rw [hB]; ring
  obtain ⟨Wb, hWb⟩ : ∃ Wb : ℝ, Wb = 4 * imax * Ca * (γ + CX) ^ (ea + 1) * G0 / (N * l) := ⟨_, rfl⟩
  have hW : ∀ a : Fin 2,
      |(Complex.exp (Complex.I * ϑ) *
          (Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0 +
            Complex.I * ARing rg xc N (Layer.phiL l X) g K 0 *
              ((((l : ℝ) • (N • Layer.gradV X 0)) a : ℝ) : ℂ))).re| ≤ Wb := by
    intro a
    refine (lemma42ringv_node_size_aux_cplx1 _ _ _ hE1 _).trans ?_
    have t1 := hnD1 a
    have t2 : ‖ARing rg xc N (Layer.phiL l X) g K 0‖ * |((l : ℝ) • (N • Layer.gradV X 0)) a| ≤
        ((K : ℝ) + 1) * (2 * U) * (N * l * γ) :=
          mul_le_mul hnD0 (hηa a) (abs_nonneg _) (by positivity)
    have heq : ((K : ℝ) + 1) * (2 * U * lam) + ((K : ℝ) + 1) * (2 * U) * (N * l * γ) =
        2 * (Ca * (γ + CX) ^ ea * G0) / (N * l) *
          (((K : ℝ) + 1) * (lam / (N * l)) + ((K : ℝ) + 1) * γ) := by
      rw [hU]; field_simp
    have hbr : ((K : ℝ) + 1) * (lam / (N * l)) + ((K : ℝ) + 1) * γ ≤ imax * (2 * (γ + CX)) := by
      have a1 : ((K : ℝ) + 1) * (lam / (N * l)) ≤ imax * 1 :=
        mul_le_mul hK1 hq1 hq0 (Nat.cast_nonneg imax)
      have a2 : ((K : ℝ) + 1) * γ ≤ imax * γ := mul_le_mul_of_nonneg_right hK1 hγ0.le
      have hi0 : (0 : ℝ) ≤ imax := Nat.cast_nonneg imax
      have h3 : 0 ≤ (imax : ℝ) * (γ - 1) := mul_nonneg hi0 (by linarith only [hγ])
      have h4 : 0 ≤ (imax : ℝ) * CX := mul_nonneg hi0 hCX.le
      linarith only [a1, a2, h3, h4]
    have h2 : 0 ≤ 2 * (Ca * (γ + CX) ^ ea * G0) / (N * l) := by positivity
    calc ‖Layer.pdC a (ARing rg xc N (Layer.phiL l X) g K) 0‖ +
          ‖ARing rg xc N (Layer.phiL l X) g K 0‖ * |((l : ℝ) • (N • Layer.gradV X 0)) a|
        ≤ ((K : ℝ) + 1) * (2 * U * lam) + ((K : ℝ) + 1) * (2 * U) * (N * l * γ) := add_le_add t1 t2
      _ = 2 * (Ca * (γ + CX) ^ ea * G0) / (N * l) *
          (((K : ℝ) + 1) * (lam / (N * l)) + ((K : ℝ) + 1) * γ) := heq
      _ ≤ 2 * (Ca * (γ + CX) ^ ea * G0) / (N * l) * (imax * (2 * (γ + CX))) :=
        mul_le_mul_of_nonneg_left hbr h2
      _ = Wb := by rw [hWb]; ring
  have hWb0 : 0 ≤ Wb := by rw [hWb]; positivity
  have hv0 : ‖vKRing rg xc N (Layer.phiL l X) ϑ g K 0‖ ≤ (rg.radN xc 0)⁻¹ * (2 * Wb) := by
    rw [vK_ring_apply_zero rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ,
        norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos hri0]
    refine mul_le_mul_of_nonneg_left ?_ hri0.le
    refine (Layer.norm_perp_le_abs_add_abs _).trans ?_
    have h0 := hW 0
    have h1 := hW 1
    obtain ⟨e0, e1⟩ := e_comb_apply
      (Complex.exp (Complex.I * ϑ) * (Layer.pdC 0 (ARing rg xc N (Layer.phiL l X) g K) 0 +
        Complex.I * ARing rg xc N (Layer.phiL l X) g K 0 *
          ((((l : ℝ) • (N • Layer.gradV X 0)) 0 : ℝ) : ℂ))).re
      (Complex.exp (Complex.I * ϑ) * (Layer.pdC 1 (ARing rg xc N (Layer.phiL l X) g K) 0 +
        Complex.I * ARing rg xc N (Layer.phiL l X) g K 0 *
          ((((l : ℝ) • (N • Layer.gradV X 0)) 1 : ℝ) : ℂ))).re
    rw [e0, e1]
    linarith only [h0, h1]
  have hv0' : ‖vKRing rg xc N (Layer.phiL l X) ϑ g K 0‖ ≤ 2 * rg.r₀⁻¹ * (2 * Wb) :=
    hv0.trans (mul_le_mul_of_nonneg_right hrinv (by positivity))
  have hcol : ∀ b : Fin 2,
      ‖(fderiv ℝ (vKRing rg xc N (Layer.phiL l X) ϑ g K) 0 -
        g 0 • (Real.cos ϑ • Layer.shearCLM (N • Layer.gradV X 0))) (e b)‖ ≤
        2 * rg.r₀⁻¹ * (2 * B) + 2 * rg.r₀⁻¹ * (2 * rg.r₀⁻¹ * (2 * Wb)) := by
    intro b
    rw [_root_.sub_apply, fderiv_vK_ring_zero_apply rg xc hxc X M γ CX ℓ' h N hN l hl g
        hg hsupp K ϑ b,
      Layer.smul_shearCLM_apply_e hNξne hl0.ne' (g 0) (Real.cos ϑ) b,
      lemma42ringv_node_size_aux_vec _ _ _ _ _ _ hrne]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul (rg.radN xc 0)⁻¹, norm_smul (-((rg.radN xc 0)⁻¹ * (e 1 : R2) b)),
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hri0, abs_neg, abs_mul, abs_of_pos hri0]
    have hc1 : ‖Layer.perp (pd 0 (pd b (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K)) 0 • e 0 +
        pd 1 (pd b (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K)) 0 • e 1 +
        (rg.radN xc 0 * (g 0 * Real.cos ϑ * ((l : ℝ) • (N • Layer.gradV X 0)) b / ‖(l : ℝ) •
          (N • Layer.gradV X 0)‖ ^ 2)) •
          ((l : ℝ) • (N • Layer.gradV X 0)))‖ ≤ 2 * B := by
      refine (Layer.norm_perp_le_abs_add_abs _).trans ?_
      obtain ⟨e0, e1⟩ :=
        lemma42ringv_node_size_aux_comp (pd 0 (pd b (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K)) 0)
        (pd 1 (pd b (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K)) 0)
        (rg.radN xc 0 * (g 0 * Real.cos ϑ * ((l : ℝ) • (N • Layer.gradV X 0)) b / ‖(l : ℝ) •
          (N • Layer.gradV X 0)‖ ^ 2))
        ((l : ℝ) • (N • Layer.gradV X 0))
      rw [e0, e1]
      have h0 := hcomp 0 b
      have h1 := hcomp 1 b
      linarith only [h0, h1]
    have hc2 : (rg.radN xc 0)⁻¹ * |(e 1 : R2) b| * ‖vKRing rg xc N (Layer.phiL l X) ϑ g K 0‖ ≤
        2 * rg.r₀⁻¹ * 1 * (2 * rg.r₀⁻¹ * (2 * Wb)) :=
      mul_le_mul (mul_le_mul hrinv (lemma42ringv_node_size_aux_delta b)
        (abs_nonneg _) (by positivity)) hv0'
        (norm_nonneg _) (by positivity)
    calc (rg.radN xc 0)⁻¹ * ‖Layer.perp (pd 0
        (pd b (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K)) 0 • e 0 +
            pd 1 (pd b (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K)) 0 • e 1 +
            (rg.radN xc 0 * (g 0 * Real.cos ϑ * ((l : ℝ) • (N • Layer.gradV X 0)) b / ‖(l : ℝ) •
              (N • Layer.gradV X 0)‖ ^ 2)) •
              ((l : ℝ) • (N • Layer.gradV X 0)))‖ +
          (rg.radN xc 0)⁻¹ * |(e 1 : R2) b| * ‖vKRing rg xc N (Layer.phiL l X) ϑ g K 0‖
        ≤ 2 * rg.r₀⁻¹ * (2 * B) + 2 * rg.r₀⁻¹ * 1 * (2 * rg.r₀⁻¹ * (2 * Wb)) :=
          add_le_add (mul_le_mul hrinv hc1 (norm_nonneg _) (by positivity)) hc2
      _ = _ := by ring
  have hmain : ‖fderiv ℝ (vKRing rg xc N (Layer.phiL l X) ϑ g K) 0 -
      g 0 • (Real.cos ϑ • Layer.shearCLM (N • Layer.gradV X 0))‖ ≤
      2 * (2 * rg.r₀⁻¹ * (2 * B) + 2 * rg.r₀⁻¹ * (2 * rg.r₀⁻¹ * (2 * Wb))) := by
    refine (Layer.opNorm_le_norm_apply_e_add _).trans ?_
    have h0 := hcol 0
    have h1 := hcol 1
    linarith only [h0, h1]
  have hPe : (γ + CX) ^ (ea + 1) ≤ (γ + CX) ^ (ea + 2) := pow_le_pow_right₀ hP1 (by omega)
  have hWb' : Wb ≤ 4 * imax * Ca * (γ + CX) ^ (ea + 2) * G0 / (N * l) := by
    rw [hWb]; gcongr
  constructor
  · refine hmain.trans ?_
    have hsum : (lam + hessSize X + rg.r₀⁻¹) / (N * l) = (lam + hessSize X) / (N * l) +
        rg.r₀⁻¹ / (N * l) :=
      add_div _ _ _
    rw [hsum, hB]
    have :
        2 *
        (2 * rg.r₀⁻¹ *
          (2 * (8 * imax * Ca * (γ + CX) ^ (ea + 2) * G0 * ((lam + hessSize X) / (N * l)))) +
        2 * rg.r₀⁻¹ * (2 * rg.r₀⁻¹ * (2 * (4 * imax * Ca * (γ + CX) ^ (ea + 2) * G0 / (N * l))))) =
        64 * rg.r₀⁻¹ * imax * Ca * (γ + CX) ^ (ea + 2) * G0 *
          ((lam + hessSize X) / (N * l) + rg.r₀⁻¹ / (N * l)) := by
      ring
    rw [← this]
    gcongr
  · refine hv0'.trans ?_
    calc 2 * rg.r₀⁻¹ * (2 * Wb) ≤
          2 * rg.r₀⁻¹ * (2 * (4 * imax * Ca * (γ + CX) ^ (ea + 2) * G0 / (N * l))) := by gcongr
      _ = 16 * rg.r₀⁻¹ * imax * Ca * (γ + CX) ^ (ea + 2) * G0 / (N * l) := by ring
      _ = 16 * (rg.r₀⁻¹ * imax * Ca * (γ + CX) ^ (ea + 2) * G0 / (N * l)) := by ring
      _ ≤ 64 * (rg.r₀⁻¹ * imax * Ca * (γ + CX) ^ (ea + 2) * G0 / (N * l)) := by
          have hX : 0 ≤ rg.r₀⁻¹ * imax * Ca * (γ + CX) ^ (ea + 2) * G0 / (N * l) := by positivity
          linarith only [hX]
      _ = 64 * rg.r₀⁻¹ * imax * Ca * (γ + CX) ^ (ea + 2) * G0 / (N * l) := by ring

/-- Induction for `lemma42ringv_node_flat`: when the envelope is flat to high order at the node, the
derivatives at 0 of the amplitude terms `a_k` are at most
`C (γ + CX) ^ e |g 0| / (N l)² (N l) ^ -k`. -/
theorem aRing_deriv_zero_le_of_flat (rg : RingGeom) (m : ℕ) : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ),
      ContDiff ℝ ∞ g → tsupport g ⊆ Metric.ball (0 : R2) ℓ' →
      (∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ m → iteratedPartialDeriv w g 0 = 0) →
      ∀ w : List (Fin 2), w.length + 2 * k ≤ m →
        |iteratedPartialDeriv w (fun x ↦ (aRing rg xc N (Layer.phiL l X) g k x).re) 0| ≤
            C * (γ + CX) ^ e * (|g 0| / (N * l) ^ 2 * (1 / (N * l)) ^ k) ∧
        |iteratedPartialDeriv w (fun x ↦ (aRing rg xc N (Layer.phiL l X) g k x).im) 0| ≤
            C * (γ + CX) ^ e * (|g 0| / (N * l) ^ 2 * (1 / (N * l)) ^ k)
  | 0 => by
      obtain ⟨Qt, hQt0, et, hset⟩ := exists_smooth_inv_gradSq_ring rg m
      obtain ⟨R, hR1, hRw⟩ := exists_radN_inv_bounds rg m
      refine ⟨2 ^ m * 2 ^ m * R * Qt, by positivity, et,
        fun xc hxc X M γ CX ℓ' h N hN l hl g hgs _ hflat w hw ↦ ?_⟩
      obtain ⟨qt, hqts, hqtV, hqtB⟩ := hset X M γ CX ℓ' h
      have hℓ := h.ℓ'_pos
      have hℓR : ℓ' ≤ rg.R₀ / 2 := h.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      obtain ⟨hrads, hradb, ri, _, _, _⟩ := hRw xc hxc ℓ' hℓ hℓR
      have hγ := h.one_le_γ
      have hCX := h.CX_pos
      have hN0 : 0 < N := by linarith
      have hNne : N ≠ 0 := hN0.ne'
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
      have hl0 : 0 < (l : ℝ) := by linarith
      have hlne : (l : ℝ) ≠ 0 := hl0.ne'
      have hR0 : 0 ≤ R := by linarith
      obtain ⟨hXs, -⟩ := abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' h
      have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
      set V : Set R2 := Metric.ball (0 : R2) (3 / 2 * ℓ')
      have hVS : V ⊆ Metric.ball (0 : R2) (2 * ℓ') := Metric.ball_subset_ball (by linarith)
      have h0V : (0 : R2) ∈ V := Metric.mem_ball_self (by positivity)
      have h0S : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') := hVS h0V
      have hpos := one_ninth_le_gradSq_ring rg X M γ CX ℓ' h
      have hgsφ := Layer.gradSq_phiL hXd l
      have hu0V : ∀ z ∈ V, (aRing rg xc N (Layer.phiL l X) g 0 z).re =
          (1 / (N * l) ^ 2) * (qt z * (rg.radN xc z * g z)) := by
        intro z hz
        have hne : Layer.gradSq X z ≠ 0 := by have := hpos z (hVS hz); linarith
        change (((rg.radN xc z * g z : ℝ) : ℂ) /
            ((N ^ 2 * Layer.gradSq (Layer.phiL l X) z : ℝ) : ℂ)).re = _
        rw [← Complex.ofReal_div, Complex.ofReal_re, hgsφ, hqtV z hz]
        field_simp
      have hv0 : (fun x ↦ (aRing rg xc N (Layer.phiL l X) g 0 x).im) = fun _ ↦ (0 : ℝ) := by
        funext z
        change (((rg.radN xc z * g z : ℝ) : ℂ) /
            ((N ^ 2 * Layer.gradSq (Layer.phiL l X) z : ℝ) : ℂ)).im = 0
        rw [← Complex.ofReal_div, Complex.ofReal_im]
      have hgb : ∀ v : List (Fin 2), v.length ≤ m → ∀ z ∈ ({0} : Set R2),
          |iteratedPartialDeriv v g z| ≤ |g 0| * (1 : ℝ) ^ v.length := by
        intro v hv z hz
        rw [Set.mem_singleton_iff.mp hz, one_pow, mul_one]
        rcases v with _ | ⟨i, v'⟩
        · exact le_rfl
        · rw [hflat (i :: v') (by simp) hv, abs_zero]; exact abs_nonneg _
      have hrg := Layer.abs_iteratedPartialDeriv_mul_le_pow ({0} : Set R2) m (rg.radN xc) g R |g 0|
          1 hrads hgs hR0
        (abs_nonneg _) le_rfl (fun v hv z hz ↦
          hradb v hv z (by rw [Set.mem_singleton_iff.mp hz]; exact h0S)) hgb
      have hprod := Layer.abs_iteratedPartialDeriv_mul_le_pow ({0} : Set R2) m qt
          (fun z ↦ rg.radN xc z * g z)
        (Qt * (γ + CX) ^ et) (2 ^ m * R * |g 0|) 1 hqts (hrads.mul hgs)
        (by positivity) (by positivity) le_rfl
        (fun v hv z hz ↦ hqtB v hv z (by rw [Set.mem_singleton_iff.mp hz]; exact h0V)) hrg
      have hRHS : 0 ≤ 2 ^ m * 2 ^ m * R * Qt * (γ + CX) ^ et *
          (|g 0| / (N * l) ^ 2 * (1 / (N * l)) ^ 0) := by positivity
      constructor
      · rw [Layer.iteratedPartialDeriv_congr_of_eqOn (f := fun x ↦
            (aRing rg xc N (Layer.phiL l X) g 0 x).re)
          (g := fun z ↦ (1 / (N * l) ^ 2) * (qt z * (rg.radN xc z * g z)))
            Metric.isOpen_ball hu0V w 0 h0V,
          Analysis.iterPartial_const_mul]
        change |(1 / (N * l) ^ 2) * iteratedPartialDeriv w (fun z ↦
            qt z * (rg.radN xc z * g z)) 0| ≤ _
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N * l) ^ 2)]
        have := hprod w (by omega) 0 (Set.mem_singleton _)
        rw [one_pow, mul_one] at this
        calc 1 / (N * l) ^ 2 * |iteratedPartialDeriv w (fun z ↦ qt z * (rg.radN xc z * g z)) 0|
            ≤ 1 / (N * l) ^ 2 * (2 ^ m * (Qt * (γ + CX) ^ et) * (2 ^ m * R * |g 0|)) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 2 ^ m * 2 ^ m * R * Qt * (γ + CX) ^ et *
              (|g 0| / (N * l) ^ 2 * (1 / (N * l)) ^ 0) := by
              ring
      · rw [hv0, Analysis.iterPartial_zero, abs_zero]; exact hRHS
  | k + 1 => by
      obtain ⟨Qt, hQt0, et, hset⟩ := exists_smooth_inv_gradSq_ring rg m
      obtain ⟨R, hR1, hRw⟩ := exists_radN_inv_bounds rg m
      obtain ⟨C, hC0, e, hC⟩ := aRing_deriv_zero_le_of_flat rg m k
      refine ⟨32 * 2 ^ m * 4 ^ m * R * C * Qt, by positivity, e + et + 1,
        fun xc hxc X M γ CX ℓ' h N hN l hl g hgs hgsupp hflat w hw ↦ ?_⟩
      obtain ⟨qt, hqts, hqtV, hqtB⟩ := hset X M γ CX ℓ' h
      have hℓ := h.ℓ'_pos
      have hℓR : ℓ' ≤ rg.R₀ / 2 := h.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      obtain ⟨_, hradb, ri, hris, hriS, hrib⟩ := hRw xc hxc ℓ' hℓ hℓR
      have hγ := h.one_le_γ
      have hCX := h.CX_pos
      have hN0 : 0 < N := by linarith
      have hNne : N ≠ 0 := hN0.ne'
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
      have hl0 : 0 < (l : ℝ) := by linarith
      have hlne : (l : ℝ) ≠ 0 := hl0.ne'
      have hNl1 : (1 : ℝ) ≤ N * l := by nlinarith
      obtain ⟨hXs, hXb⟩ := abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' h
      have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
      set S : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
      set V : Set R2 := Metric.ball (0 : R2) (3 / 2 * ℓ')
      have hVS : V ⊆ S := Metric.ball_subset_ball (by linarith)
      have h0V : (0 : R2) ∈ V := Metric.mem_ball_self (by positivity)
      have h0S : (0 : R2) ∈ S := hVS h0V
      have hZS : ∀ z ∈ ({0} : Set R2), z ∈ S := fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz]; exact h0S
      have hZV : ∀ z ∈ ({0} : Set R2), z ∈ V := fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz]; exact h0V
      have hpos := one_ninth_le_gradSq_ring rg X M γ CX ℓ' h
      set φl := Layer.phiL l X
      have hφs : ContDiff ℝ (⊤ : ℕ∞) φl := contDiff_const.mul hXs
      obtain ⟨huks, hvks, -, -⟩ :=
        contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hgs hgsupp k
      set uk : R2 → ℝ := fun x ↦ (aRing rg xc N φl g k x).re
      set vk : R2 → ℝ := fun x ↦ (aRing rg xc N φl g k x).im
      have hak : ContDiff ℝ ∞ (aRing rg xc N φl g k) := by
        have h' : ContDiff ℝ ∞ (fun x ↦ ((uk x : ℝ) : ℂ) + ((vk x : ℝ) : ℂ) * Complex.I) :=
          (Complex.ofRealCLM.contDiff.comp huks).add
            ((Complex.ofRealCLM.contDiff.comp hvks).mul contDiff_const)
        have : aRing rg xc N φl g k = fun x ↦ ((uk x : ℝ) : ℂ) + ((vk x : ℝ) : ℂ) * Complex.I :=
          funext fun x ↦ (Complex.re_add_im _).symm
        rw [this]; exact h'
      set IHC : ℝ := C * (γ + CX) ^ e * (|g 0| / (N * l) ^ 2 * (1 / (N * l)) ^ k) with hIHC
      have hIHC0 : 0 ≤ IHC := by positivity
      have IH := hC xc hxc X M γ CX ℓ' h N hN l hl g hgs hgsupp hflat
      have hub : ∀ v : List (Fin 2), v.length ≤ w.length + 2 → ∀ z ∈ ({0} : Set R2),
          |iteratedPartialDeriv v uk z| ≤ IHC * (1 : ℝ) ^ v.length := fun v hv z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz, one_pow, mul_one]; exact (IH v (by omega)).1
      have hvb : ∀ v : List (Fin 2), v.length ≤ w.length + 2 → ∀ z ∈ ({0} : Set R2),
          |iteratedPartialDeriv v vk z| ≤ IHC * (1 : ℝ) ^ v.length := fun v hv z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz, one_pow, mul_one]; exact (IH v (by omega)).2
      set B : ℝ := 2 * (γ + CX) with hB
      have hB1 : 1 ≤ B := by linarith
      have hφ0s : ContDiff ℝ (⊤ : ℕ∞) (pd 0 φl) := contDiff_top_iteratedPartialDeriv hφs [0]
      have hφ1s : ContDiff ℝ (⊤ : ℕ∞) (pd 1 φl) := contDiff_top_iteratedPartialDeriv hφs [1]
      have hlapf : ∀ {f : R2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) (Layer.lap f) := by
        intro f hf
        have : Layer.lap f = fun z ↦
            iteratedPartialDeriv [0, 0] f z + iteratedPartialDeriv [1, 1] f z :=
          funext fun _ ↦ rfl
        rw [this]; exact (contDiff_top_iteratedPartialDeriv hf _).add
            (contDiff_top_iteratedPartialDeriv hf _)
      have hLs : ContDiff ℝ (⊤ : ℕ∞) (Layer.lap φl) := hlapf hφs
      obtain ⟨hφib, hLb⟩ := Layer.phiL_pd_lap_iterPartial_le (S := S) (B := B) l hXs fun u hu z hz ↦
        (hXb u hu z hz).trans (by linarith)
      set RT : R2 → ℝ := fun z ↦
          (Layer.lap uk z + (-2) * N * (pd 0 φl z * pd 0 vk z + pd 1 φl z * pd 1 vk z)
          + (-1) * N * (vk z * Layer.lap φl z)) + ri z * ((-1) * pd 1 uk z +
            1 * N * (pd 1 φl z * vk z)) with hRT
      set IT : R2 → ℝ := fun z ↦
          (Layer.lap vk z + 2 * N * (pd 0 φl z * pd 0 uk z + pd 1 φl z * pd 1 uk z)
          + 1 * N * (uk z * Layer.lap φl z)) + ri z * ((-1) * pd 1 vk z +
            (-1) * N * (pd 1 φl z * uk z)) with hIT
      have hRTeq : ∀ z ∈ S, (TLop rg xc N φl (aRing rg xc N φl g k) z).re = RT z := fun z hz ↦ by
        rw [(TLop_re_im rg xc N φl hak z).1,
            (Layer.parT_re_im N φl hak z).1,
          ← hriS z hz]
        simp only [hRT]
        ring
      have hITeq : ∀ z ∈ S, (TLop rg xc N φl (aRing rg xc N φl g k) z).im = IT z := fun z hz ↦ by
        rw [(TLop_re_im rg xc N φl hak z).2,
            (Layer.parT_re_im N φl hak z).2,
          ← hriS z hz]
        simp only [hIT]
        ring
      have hRTs : ContDiff ℝ (⊤ : ℕ∞) RT := by
        rw [hRT]
        exact (((hlapf huks).add (contDiff_const.mul
            ((hφ0s.mul (contDiff_top_iteratedPartialDeriv hvks [0])).add
          (hφ1s.mul (contDiff_top_iteratedPartialDeriv hvks [1]))))).add (contDiff_const.mul
            (hvks.mul hLs))).add
          (hris.mul ((contDiff_const.mul (contDiff_top_iteratedPartialDeriv huks [1])).add
            (contDiff_const.mul (hφ1s.mul hvks))))
      have hITs : ContDiff ℝ (⊤ : ℕ∞) IT := by
        rw [hIT]
        exact (((hlapf hvks).add (contDiff_const.mul
            ((hφ0s.mul (contDiff_top_iteratedPartialDeriv huks [0])).add
          (hφ1s.mul (contDiff_top_iteratedPartialDeriv huks [1]))))).add (contDiff_const.mul
            (huks.mul hLs))).add
          (hris.mul ((contDiff_const.mul (contDiff_top_iteratedPartialDeriv hvks [1])).add
            (contDiff_const.mul (hφ1s.mul huks))))
      set ART : ℝ := IHC * (N * l) * 1 * (16 * 4 ^ w.length * R * B) with hART
      have hART0 : 0 ≤ ART := by positivity
      have hribw : ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ ({0} : Set R2),
          |iteratedPartialDeriv v ri z| ≤ R := fun v hv z hz ↦ hrib v (by omega) z (hZS z hz)
      have hRTb := abs_iteratedPartialDeriv_TLop_expr_le ({0} : Set R2) w.length N l 1 IHC B R (-2)
          (-1) (-1) 1 uk vk
        (pd 0 φl) (pd 1 φl) (Layer.lap φl) ri huks hvks hφ0s hφ1s hLs hris hN hl1 le_rfl
          hNl1 hIHC0 hB1 hR1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hub (fun v hv z hz ↦
          hvb v (by omega) z hz)
        (fun v _ z hz ↦ hφib 0 v z (hZS z hz)) (fun v _ z hz ↦ hφib 1 v z (hZS z hz))
        (fun v _ z hz ↦ hLb v z (hZS z hz)) hribw
      have hITb := abs_iteratedPartialDeriv_TLop_expr_le ({0} : Set R2) w.length N l 1 IHC B R 2 1
          (-1) (-1) vk uk
        (pd 0 φl) (pd 1 φl) (Layer.lap φl) ri hvks huks hφ0s hφ1s hLs hris hN hl1 le_rfl
          hNl1 hIHC0 hB1 hR1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hvb (fun v hv z hz ↦
          hub v (by omega) z hz)
        (fun v _ z hz ↦ hφib 0 v z (hZS z hz)) (fun v _ z hz ↦ hφib 1 v z (hZS z hz))
        (fun v _ z hz ↦ hLb v z (hZS z hz)) hribw
      have hgsφ : ∀ z, Layer.gradSq φl z = (l : ℝ) ^ 2 * Layer.gradSq X z := Layer.gradSq_phiL hXd l
      have hreV : ∀ z ∈ V, (aRing rg xc N φl g (k + 1) z).re =
          (1 / (N * l) ^ 2) * (qt z * RT z) := by
        intro z hz
        have hne : Layer.gradSq X z ≠ 0 := by have := hpos z (hVS hz); linarith
        change (TLop rg xc N φl (aRing rg xc N φl g k) z /
            ((N ^ 2 * Layer.gradSq φl z : ℝ) : ℂ)).re = _
        rw [Complex.div_ofReal_re, hRTeq z (hVS hz), hgsφ, hqtV z hz]
        field_simp
      have himV : ∀ z ∈ V, (aRing rg xc N φl g (k + 1) z).im =
          (1 / (N * l) ^ 2) * (qt z * IT z) := by
        intro z hz
        have hne : Layer.gradSq X z ≠ 0 := by have := hpos z (hVS hz); linarith
        change (TLop rg xc N φl (aRing rg xc N φl g k) z /
            ((N ^ 2 * Layer.gradSq φl z : ℝ) : ℂ)).im = _
        rw [Complex.div_ofReal_im, hITeq z (hVS hz), hgsφ, hqtV z hz]
        field_simp
      have hqtB' : ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ ({0} : Set R2),
          |iteratedPartialDeriv v qt z| ≤ Qt * (γ + CX) ^ et :=
            fun v hv z hz ↦ hqtB v (by omega) z (hZV z hz)
      have hpR := Layer.abs_iteratedPartialDeriv_mul_le_pow ({0} : Set R2) w.length qt RT
          (Qt * (γ + CX) ^ et)
          ART 1 hqts hRTs
        (by positivity) hART0 le_rfl hqtB' hRTb
      have hpI := Layer.abs_iteratedPartialDeriv_mul_le_pow ({0} : Set R2) w.length qt IT
          (Qt * (γ + CX) ^ et)
          ART 1 hqts hITs
        (by positivity) hART0 le_rfl hqtB' hITb
      have hfin : 1 / (N * l) ^ 2 *
          (2 ^ w.length * (Qt * (γ + CX) ^ et) * ART * (1 : ℝ) ^ w.length) ≤
          32 * 2 ^ m * 4 ^ m * R * C * Qt * (γ + CX) ^ (e + et + 1) *
            (|g 0| / (N * l) ^ 2 * (1 / (N * l)) ^ (k + 1)) := by
        have h2w : (2 : ℝ) ^ w.length ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        have h4w : (4 : ℝ) ^ w.length ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        have heq : 1 / (N * l) ^ 2 * (2 ^ m * (Qt * (γ + CX) ^ et) *
            (IHC * (N * l) * 1 * (16 * 4 ^ m * R * B)) * (1 : ℝ) ^ w.length) =
            32 * 2 ^ m * 4 ^ m * R * C * Qt * (γ + CX) ^ (e + et + 1) *
              (|g 0| / (N * l) ^ 2 * (1 / (N * l)) ^ (k + 1)) := by
          rw [hIHC, hB, pow_succ (1 / (N * l)) k, one_pow]
          set rk : ℝ := (1 / (N * l)) ^ k
          field_simp
          ring
        rw [← heq]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hART]
        have : 0 ≤ Qt * (γ + CX) ^ et := by positivity
        have : 0 ≤ IHC * (N * l) * 1 := by positivity
        gcongr
      constructor
      · rw [Layer.iteratedPartialDeriv_congr_of_eqOn (f := fun x ↦
            (aRing rg xc N φl g (k + 1) x).re)
          (g := fun z ↦ (1 / (N * l) ^ 2) * (qt z * RT z)) Metric.isOpen_ball hreV w 0 h0V,
          Analysis.iterPartial_const_mul]
        change |(1 / (N * l) ^ 2) * iteratedPartialDeriv w (fun z ↦ qt z * RT z) 0| ≤ _
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N * l) ^ 2)]
        exact (mul_le_mul_of_nonneg_left
            (hpR w le_rfl 0 (Set.mem_singleton _)) (by positivity)).trans hfin
      · rw [Layer.iteratedPartialDeriv_congr_of_eqOn (f := fun x ↦
            (aRing rg xc N φl g (k + 1) x).im)
          (g := fun z ↦ (1 / (N * l) ^ 2) * (qt z * IT z)) Metric.isOpen_ball himV w 0 h0V,
          Analysis.iterPartial_const_mul]
        change |(1 / (N * l) ^ 2) * iteratedPartialDeriv w (fun z ↦ qt z * IT z) 0| ≤ _
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N * l) ^ 2)]
        exact (mul_le_mul_of_nonneg_left
            (hpI w le_rfl 0 (Set.mem_singleton _)) (by positivity)).trans hfin

/-- For an envelope whose derivatives of orders 1 to `2 K + 2` vanish at the node, the explicit
packet velocity at the node with `ϑ = 0` is at most `C (γ + CX) ^ e G0 (1/r₀ + |Hess X|) / (N l)²`,
one order better than in general. -/
private theorem lemma42ringv_node_flat : ∀ (rg : RingGeom) (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHypRing rg g ℓ' G0 lam (N * l) imax →
      ∀ (K : ℕ), 1 ≤ K → 2 * K + 2 ≤ imax →
        (∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ 2 * K + 2 → iteratedPartialDeriv w g 0 = 0) →
        ‖vKRing rg xc N (Layer.phiL l X) 0 g K 0‖ ≤
          C * (γ + CX) ^ e' * G0 / (N * l) ^ 2 * (rg.r₀⁻¹ + hessSize X) := by
  intro rg imax
  have hind : ∀ m k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ, _ := fun m ↦ aRing_deriv_zero_le_of_flat rg m
  choose Cf hCf0 ef hCf using hind
  set Cs : ℝ := ∑ m ∈ Finset.range (imax + 1), ∑ k ∈ Finset.range (imax + 1), Cf m k
  set es : ℕ := ∑ m ∈ Finset.range (imax + 1), ∑ k ∈ Finset.range (imax + 1), ef m k
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun k _ ↦ hCf0 m k
  refine ⟨16 * ((imax : ℝ) + 1) * Cs, by positivity, es + 1,
    fun xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE K hK1 hK hflat ↦ ?_⟩
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hb1 : 1 ≤ γ + CX := by linarith
  have hN0 : 0 < N := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : 0 < (l : ℝ) := by linarith
  have hNl : 0 < N * l := by positivity
  have hNl1 : (1 : ℝ) ≤ N * l := by nlinarith
  have hq1 : 1 / (N * l) ≤ 1 := (div_le_one hNl).mpr hNl1
  have hq0 : 0 ≤ 1 / (N * l) := by positivity
  have hG0 := hE.G0_nonneg
  have hg := hE.smooth
  have hsupp := hE.supp
  have hKi : K ≤ imax := by omega
  have hKr : (K : ℝ) + 1 ≤ (imax : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hKi
  have hg0 : |g 0| ≤ G0 := by
    have := Analysis.abs_iterPartial_le_of_cnorm_le (by positivity : (0 : ℝ) ≤ G0 * lam ^ 0)
        (hE.bound 0 (Nat.zero_le _))
      [] le_rfl 0
    rw [pow_zero, mul_one] at this
    exact this
  set U : ℝ := Cs * (γ + CX) ^ es * (G0 / (N * l) ^ 2) with hU
  have hU0 : 0 ≤ U := by positivity
  have hone : ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ 1 →
      |iteratedPartialDeriv w (fun x ↦ (aRing rg xc N (Layer.phiL l X) g k x).re) 0| ≤
          U * (1 / (N * l)) ^ k ∧
      |iteratedPartialDeriv w (fun x ↦ (aRing rg xc N (Layer.phiL l X) g k x).im) 0| ≤
          U * (1 / (N * l)) ^ k := by
    intro k hk w hw
    have hb := hCf (2 * K + 2) k xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp hflat w (by omega)
    have hkm : k ∈ Finset.range (imax + 1) := Finset.mem_range.mpr (by omega)
    have hmm : 2 * K + 2 ∈ Finset.range (imax + 1) := Finset.mem_range.mpr (by omega)
    have hle : Cf (2 * K + 2) k * (γ + CX) ^ ef (2 * K + 2) k *
        (|g 0| / (N * l) ^ 2 * (1 / (N * l)) ^ k) ≤
        U * (1 / (N * l)) ^ k := by
      have h1 : Cf (2 * K + 2) k ≤ Cs :=
        (Finset.single_le_sum (f := fun k ↦ Cf (2 * K + 2) k) (fun k _ ↦ hCf0 _ k) hkm).trans
          (Finset.single_le_sum (f := fun m ↦ ∑ k ∈ Finset.range (imax + 1), Cf m k)
            (fun m _ ↦ Finset.sum_nonneg fun k _ ↦ hCf0 m k) hmm)
      have h2' : ef (2 * K + 2) k ≤ es :=
        (Finset.single_le_sum (f := fun k ↦ ef (2 * K + 2) k) (fun k _ ↦ Nat.zero_le _) hkm).trans
          (Finset.single_le_sum (f := fun m ↦ ∑ k ∈ Finset.range (imax + 1), ef m k)
            (fun m _ ↦ Nat.zero_le _) hmm)
      have h2 : (γ + CX) ^ ef (2 * K + 2) k ≤ (γ + CX) ^ es := pow_le_pow_right₀ hb1 h2'
      have h3 : |g 0| / (N * l) ^ 2 ≤ G0 / (N * l) ^ 2 :=
        div_le_div_of_nonneg_right hg0 (by positivity)
      rw [hU]
      have h4 : Cf (2 * K + 2) k * (γ + CX) ^ ef (2 * K + 2) k * (|g 0| / (N * l) ^ 2) ≤
          Cs * (γ + CX) ^ es * (G0 / (N * l) ^ 2) :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) hCs0) h3 (by positivity) (by positivity)
      calc Cf (2 * K + 2) k * (γ + CX) ^ ef (2 * K + 2) k * (|g 0| / (N * l) ^
          2 * (1 / (N * l)) ^ k)
          = Cf (2 * K + 2) k * (γ + CX) ^ ef (2 * K + 2) k * (|g 0| / (N * l) ^ 2) *
            (1 / (N * l)) ^ k := by ring
        _ ≤ Cs * (γ + CX) ^ es * (G0 / (N * l) ^ 2) * (1 / (N * l)) ^ k :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
    exact ⟨hb.1.trans hle, hb.2.trans hle⟩
  have hAs : ∀ k, ContDiff ℝ ∞ (aRing rg xc N (Layer.phiL l X) g k) := by
    intro k
    obtain ⟨hre, him, -, -⟩ :=
      contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp k
    exact Layer.contDiff_of_re_im hre him
  have hAd : ∀ k, Differentiable ℝ (aRing rg xc N (Layer.phiL l X) g k) :=
    fun k ↦ (hAs k).differentiable (by simp)
  have hre1 : ∀ k ≤ K, ∀ b : Fin 2,
      |(Layer.pdC b (aRing rg xc N (Layer.phiL l X) g k) 0).re| ≤ U := by
    intro k hk b
    rw [(Layer.re_im_pdC_eq_pd (hAd k) b 0).1]
    have := (hone k hk [b] (by simp)).1
    exact this.trans (mul_le_of_le_one_right hU0 (pow_le_one₀ hq0 hq1))
  have him0 : ∀ k ≤ K, |(aRing rg xc N (Layer.phiL l X) g k 0).im| ≤ U * (1 / (N * l)) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      have : (aRing rg xc N (Layer.phiL l X) g 0 0).im = 0 := by
        change (((rg.radN xc 0 * g 0 : ℝ) : ℂ) /
            ((N ^ 2 * Layer.gradSq (Layer.phiL l X) 0 : ℝ) : ℂ)).im = 0
        rw [← Complex.ofReal_div, Complex.ofReal_im]
      rw [this, abs_zero]; positivity
    · have := (hone k hk [] (by simp)).2
      refine this.trans (mul_le_mul_of_nonneg_left ?_ hU0)
      calc (1 / (N * l)) ^ k ≤ (1 / (N * l)) ^ 1 := pow_le_pow_of_le_one hq0 hq1 hpos
        _ = 1 / (N * l) := pow_one _
  have hmemK : ∀ k ∈ Finset.range (K + 1), k ≤ K :=
    fun k hk ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hA0 : ARing rg xc N (Layer.phiL l X) g K 0 = ∑ k ∈ Finset.range (K + 1),
      aRing rg xc N (Layer.phiL l X) g k 0 := rfl
  have hD1 : ∀ b, Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0 =
      ∑ k ∈ Finset.range (K + 1), Layer.pdC b (aRing rg xc N (Layer.phiL l X) g k) 0 := by
    intro b
    have := Layer.pdC_finset_sum (s := Finset.range (K + 1))
      (f := fun k ↦ aRing rg xc N (Layer.phiL l X) g k) (fun k _ ↦ hAd k) b
    exact congrFun this 0
  have hReD : ∀ b, |(Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0).re| ≤
      ((K : ℝ) + 1) * U := by
    intro b
    rw [hD1 b, Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range (K + 1), |(Layer.pdC b (aRing rg xc N (Layer.phiL l X) g k) 0).re|
        ≤ ∑ _ ∈ Finset.range (K + 1), U := Finset.sum_le_sum fun k hk ↦ hre1 k (hmemK k hk) b
      _ = _ := by simp
  have hImA : |(ARing rg xc N (Layer.phiL l X) g K 0).im| ≤
      ((K : ℝ) + 1) * (U * (1 / (N * l))) := by
    rw [hA0, Complex.im_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range (K + 1), |(aRing rg xc N (Layer.phiL l X) g k 0).im|
        ≤ ∑ k ∈ Finset.range (K + 1), U * (1 / (N * l)) := Finset.sum_le_sum fun k hk ↦
          him0 k (hmemK k hk)
      _ = _ := by simp
  have hgradnorm : ‖Layer.gradV X 0‖ = gradSize X 0 := by
    unfold gradSize; rw [Layer.fderiv_eq_innerSL_gradV, innerSL_apply_norm]
  have hηn : ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ≤ N * l * γ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0,
        abs_of_pos hN0, hgradnorm]
    calc (l : ℝ) * (N * gradSize X 0) = N * l * gradSize X 0 := by ring
      _ ≤ N * l * γ := mul_le_mul_of_nonneg_left h.hx.grad_upper hNl.le
  have hηa : ∀ a : Fin 2, |((l : ℝ) • (N • Layer.gradV X 0)) a| ≤ N * l * γ := fun a ↦
    (abs_apply_le_norm _ a).trans hηn
  have hcomp : ∀ b : Fin 2,
      |(Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) *
          (Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0 +
            Complex.I * ARing rg xc N (Layer.phiL l X) g K 0 *
              ((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ) : ℂ))).re| ≤
        4 * ((K : ℝ) + 1) * U * γ := by
    intro b
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.add_re]
    have h2 :
        (Complex.I * ARing rg xc N (Layer.phiL l X) g K 0 *
          ((((l : ℝ) • (N • Layer.gradV X 0)) b : ℝ) : ℂ)).re =
        -((ARing rg xc N (Layer.phiL l X) g K 0).im * ((l : ℝ) • (N • Layer.gradV X 0)) b) := by
          norm_num
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul]
    have t1 := hReD b
    have t2 : |(ARing rg xc N (Layer.phiL l X) g K 0).im| * |((l : ℝ) • (N • Layer.gradV X 0)) b| ≤
        ((K : ℝ) + 1) * (U * (1 / (N * l))) * (N * l * γ) :=
          mul_le_mul hImA (hηa b) (abs_nonneg _) (by positivity)
    have t3 : ((K : ℝ) + 1) * (U * (1 / (N * l))) * (N * l * γ) = ((K : ℝ) + 1) * U * γ := by
      field_simp
    have t4 : ((K : ℝ) + 1) * U ≤ ((K : ℝ) + 1) * U * γ := le_mul_of_one_le_right (by positivity) hγ
    have t5 : 0 ≤ ((K : ℝ) + 1) * U * γ := by positivity
    linarith
  have hrc : rg.r₀ / 2 ≤ rg.radN xc 0 := by
    have h1 : rg.radN xc 0 = rg.r₀ + xc 1 := by
      simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, add_zero]
    have h2 : |xc 1| ≤ ‖xc‖ := abs_apply_le_norm xc 1
    have h3 : ‖xc‖ ≤ rg.R₀ / 2 := hxc
    have h4 := rg.R₀_le
    have h5 := rg.r₀_pos
    rw [h1]; linarith [neg_abs_le (xc 1)]
  have hr0 := rg.r₀_pos
  have hrc0 : 0 < rg.radN xc 0 := by linarith
  have hrcinv : (rg.radN xc 0)⁻¹ ≤ 2 * rg.r₀⁻¹ := by
    rw [show 2 * rg.r₀⁻¹ = (rg.r₀ / 2)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) hrc
  have he0 : ∀ x y : ℝ, (x • (e 0 : R2) + y • (e 1 : R2)) 0 = x := fun x y ↦ by simp [e]
  have he1 : ∀ x y : ℝ, (x • (e 0 : R2) + y • (e 1 : R2)) 1 = y := fun x y ↦ by simp [e]
  rw [vK_ring_apply_zero rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K 0, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrc0)]
  refine (mul_le_mul_of_nonneg_left (Layer.norm_perp_le_abs_add_abs _)
      (inv_pos.mpr hrc0).le).trans ?_
  rw [he0, he1]
  have c0 := hcomp 0
  have c1 := hcomp 1
  have hhess : 0 ≤ hessSize X := by unfold hessSize; positivity
  have hγle : γ ≤ γ + CX := by linarith
  calc (rg.radN xc 0)⁻¹ * (|(Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) *
          (Layer.pdC 0 (ARing rg xc N (Layer.phiL l X) g K) 0 +
            Complex.I * ARing rg xc N (Layer.phiL l X) g K 0 *
              ((((l : ℝ) • (N • Layer.gradV X 0)) 0 : ℝ) : ℂ))).re| +
        |(Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) *
          (Layer.pdC 1 (ARing rg xc N (Layer.phiL l X) g K) 0 +
            Complex.I * ARing rg xc N (Layer.phiL l X) g K 0 *
              ((((l : ℝ) • (N • Layer.gradV X 0)) 1 : ℝ) : ℂ))).re|)
      ≤ (rg.radN xc 0)⁻¹ * (4 * ((K : ℝ) + 1) * U * γ + 4 * ((K : ℝ) + 1) * U * γ) := by gcongr
    _ = (rg.radN xc 0)⁻¹ * (8 * ((K : ℝ) + 1) * U * γ) := by ring
    _ ≤ (2 * rg.r₀⁻¹) * (8 * ((imax : ℝ) + 1) * U * (γ + CX)) := by gcongr
    _ = 16 * ((imax : ℝ) + 1) * Cs * (γ + CX) ^ (es + 1) * G0 / (N * l) ^ 2 * rg.r₀⁻¹ := by ring
    _ ≤ 16 * ((imax : ℝ) + 1) * Cs * (γ + CX) ^ (es + 1) * G0 / (N * l) ^ 2 *
        (rg.r₀⁻¹ + hessSize X) := by
        gcongr; linarith

/-- Offsets within `R₀` of an admissible node are at positive distance from the axis, and the node
lies in the half-plane `r > 0`. -/
theorem radN_pos_mem_halfPlane (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc) :
    (∀ y ∈ Metric.ball (0 : R2) rg.R₀, 0 < rg.radN xc y) ∧ xc ∈ Ring3D.halfPlane rg.r₀ := by
  have hR := rg.R₀_pos
  have hRr := rg.R₀_le
  have h2 : |xc 1| ≤ ‖xc‖ := by
    have := PiLp.norm_apply_le xc 1; rwa [Real.norm_eq_abs] at this
  have h3 : ‖xc‖ ≤ rg.R₀ / 2 := hxc
  have hxc1 := abs_le.mp (h2.trans h3)
  refine ⟨radN_pos_of_mem_ball rg xc hxc, ?_⟩
  change -rg.r₀ < xc 1
  linarith

/-- The recentred velocity law of the packet and the explicit velocity `vKRing` are both
differentiable at the node. -/
theorem differentiableAt_KN_vK_ring (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts rg.r₀ Kop)
    (xc : R2) (hxc : rg.NodeOK xc) (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseRegimeRing rg X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (ϑ : ℝ) :
    DifferentiableAt ℝ (KN Kop xc (Layer.packet N l X ϑ g)) 0 ∧
      DifferentiableAt ℝ (vKRing rg xc N (Layer.phiL l X) ϑ g K) 0 := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hR := rg.R₀_pos
  have hℓ := h.ℓ'_pos
  have hℓR : ℓ' ≤ rg.R₀ / 2 := h.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hpos, hxcH⟩ := radN_pos_mem_halfPlane rg xc hxc
  have hXs : ContDiff ℝ ∞ X := contDiff_of_phaseHypRing X M γ CX ℓ' h.hx
  constructor
  · set f' : R2 → ℝ := fun y ↦ Layer.packet N l X ϑ g (y - xc) with hf'
    have hpk := (Layer.contDiff_packet hXs hg hsupp N l ϑ).1
    have hf's : ContDiff ℝ ∞ f' := hpk.comp (contDiff_id.sub contDiff_const)
    have hsup : Function.support f' ⊆ Metric.closedBall (0 : R2) rg.R₀ := by
      intro y hy
      have hgy : g (y - xc) ≠ 0 := by
        intro h0; apply hy; simp [hf', Layer.packet, h0]
      have hyb : y - xc ∈ Metric.ball (0 : R2) ℓ' :=
        hsupp (subset_tsupport _ (Function.mem_support.2 hgy))
      have h1 : ‖y - xc‖ < ℓ' := by simpa using hyb
      have h2 : ‖xc‖ ≤ rg.R₀ / 2 := hxc
      have h3 : ‖y‖ ≤ ‖y - xc‖ + ‖xc‖ := by
        have := norm_add_le (y - xc) xc; rwa [sub_add_cancel] at this
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    have hts : tsupport f' ⊆ Metric.closedBall (0 : R2) rg.R₀ :=
      closure_minimal hsup Metric.isClosed_closedBall
    have hcs : HasCompactSupport f' :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) rg.R₀) (isClosed_tsupport _) hts
    have hadm : Ring3D.AdmSrc rg.r₀ f' :=
      Ring3D.admSrc_of_supportedIn (by linarith [rg.R₀_le, rg.r₀_pos]) f' ⟨hf's, hcs, hts⟩
    have hKs := hK.smooth f' hadm
    have hopen : IsOpen (Ring3D.halfPlane rg.r₀) :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
    have hKat : DifferentiableAt ℝ (Kop f') (xc + 0) := by
      rw [add_zero]
      exact (hKs.contDiffAt (hopen.mem_nhds hxcH)).differentiableAt (by simp)
    have htr : DifferentiableAt ℝ (fun x : R2 ↦ xc + x) 0 :=
      (differentiableAt_const _).add differentiableAt_id
    change DifferentiableAt ℝ (fun x ↦ Kop f' (xc + x)) 0
    exact hKat.comp 0 htr
  · have hA := fun k ↦ contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp k
    have hAKre : ContDiff ℝ ∞ (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).re) := by
      have : (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).re) =
          fun x ↦ ∑ k ∈ Finset.range (K + 1), (aRing rg xc N (Layer.phiL l X) g k x).re := by
        funext x; unfold ARing; exact Complex.re_sum _ _
      rw [this]; exact ContDiff.sum fun k _ ↦ (hA k).1
    have hAKim : ContDiff ℝ ∞ (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).im) := by
      have : (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).im) =
          fun x ↦ ∑ k ∈ Finset.range (K + 1), (aRing rg xc N (Layer.phiL l X) g k x).im := by
        funext x; unfold ARing; exact Complex.im_sum _ _
      rw [this]; exact ContDiff.sum fun k _ ↦ (hA k).2.1
    have hΦs : ContDiff ℝ ∞ (fun x ↦ Layer.phaseΦ N l X ϑ x) := by
      unfold Layer.phaseΦ Layer.phiL;
          exact (contDiff_const.mul (contDiff_const.mul hXs)).add contDiff_const
    have hpdΨ : ∀ i : Fin 2, Differentiable ℝ
        (pd i (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K)) := by
      intro i
      have hfun : pd i (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K) = fun x ↦
          pd i (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) x *
            Real.cos (Layer.phaseΦ N l X ϑ x)
            - pd i (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) x *
              Real.sin (Layer.phaseΦ N l X ϑ x)
            - N * l * ((ARing rg xc N (Layer.phiL l X) g K x).re * Real.sin (Layer.phaseΦ N l X ϑ x)
                + (ARing rg xc N (Layer.phiL l X) g K x).im *
                  Real.cos (Layer.phaseΦ N l X ϑ x)) * pd i X x :=
        funext fun x ↦ pd_PsiK_ring rg xc hxc X M γ CX ℓ' h N hN l hl g
          hg hsupp K ϑ i x
      rw [hfun]
      have d1 := (contDiff_top_partialDeriv (i := i) hAKre).differentiable (by simp)
      have d2 := (contDiff_top_partialDeriv (i := i) hAKim).differentiable (by simp)
      have d3 := (contDiff_top_partialDeriv (i := i) hXs).differentiable (by simp)
      have dre := hAKre.differentiable hinf
      have dim := hAKim.differentiable hinf
      have dcos := (hΦs.differentiable hinf).cos
      have dsin := (hΦs.differentiable hinf).sin
      exact ((d1.mul dcos).sub (d2.mul dsin)).sub
        ((((dre.mul dsin).add (dim.mul dcos)).const_mul (N * l)).mul d3)
    have hperp : Differentiable ℝ (perpGrad (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K)) := by
      unfold perpGrad
      exact ((hpdΨ 1).neg.smul_const _).add ((hpdΨ 0).smul_const _)
    have hrad_eq : (fun y ↦ rg.radN xc y) = fun y ↦ (rg.r₀ + xc 1) + y 1 := by cas
    have hradd : DifferentiableAt ℝ (fun y ↦ rg.radN xc y) 0 := by
      rw [hrad_eq]
      exact ((differentiableAt_const _).add
          (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).differentiableAt)
    have h0 : rg.radN xc 0 ≠ 0 := (hpos 0 (Metric.mem_ball_self hR)).ne'
    unfold vKRing
    exact ((hradd.inv h0).smul (hperp 0)).neg

/-- The gradient at the node of the velocity law applied to the packet is the shear
`g(0) cos ϑ shear(N ∇X(0))` up to
`C (γ + CX) ^ e G0 ((λ + |Hess X| + 1/r₀) / (N l) + 2 N l (λ / (N l)) ^ (K + 1))`. -/
theorem fderiv_KN_packet_approx :
    ∀ (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2), Ring3D.KaxiFacts rg.r₀ Kop →
    ∀ (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHypRing rg g ℓ' G0 lam (N * l) imax →
      ∀ (K : ℕ), 2 * K + 3 ≤ imax → ∀ (ϑ : ℝ),
        ‖fderiv ℝ (KN Kop xc (Layer.packet N l X ϑ g)) 0 -
          g 0 • (Real.cos ϑ • Layer.shearCLM (N • Layer.gradV X 0))‖ ≤
          C * (γ + CX) ^ e' * G0 *
            ((lam + hessSize X + rg.r₀⁻¹) / (N * l) + (2 * N * l) * (lam / (N * l)) ^ (K + 1)) := by
  intro rg Kop hK imax
  obtain ⟨Cz, hCz, ez, hz⟩ := exists_cnormVOn_KN_packet_sub_vK_ring_le rg Kop hK imax
  obtain ⟨Cn, hCn, en, hn⟩ := lemma42ringv_node_size rg imax
  refine ⟨4 * Cz + Cn, by positivity, ez + en, ?_⟩
  intro xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE K hKi ϑ
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hℓ := h.ℓ'_pos
  have hℓ1 : ℓ' ≤ 1 := h.ℓ'_le.trans (min_le_left _ _)
  have hP1 : 1 ≤ γ + CX := by linarith
  have hG0 := hE.G0_nonneg
  have hlam1 : 1 ≤ lam := by
    have hlampos : 0 < lam := lt_of_lt_of_le (inv_pos.2 rg.r₀_pos) hE.r0inv_le_lam
    nlinarith only [hE.lam_ell, hℓ1, hlampos, hℓ]
  have hQ0 : 0 ≤ hessSize X := by unfold hessSize; positivity
  have hr0 : 0 ≤ rg.r₀⁻¹ := inv_nonneg.2 rg.r₀_pos.le
  have hsize := hz xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE 1 K ϑ (by omega)
  have hnode := (hn xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE K (by omega) ϑ).1
  set bz : ℝ := Cz * (γ + CX) ^ ez * (G0 * (2 * N * l) ^ 1 * (lam / (N * l)) ^ (K + 1)) with hbz
  have hbz0 : 0 ≤ bz := by positivity
  have h0H : (0 : R2) ∈ halfPlaneN rg xc :=
    (radN_pos_mem_halfPlane rg xc hxc).1 0 (Metric.mem_ball_self rg.R₀_pos)
  obtain ⟨hKNd, hVd⟩ := differentiableAt_KN_vK_ring rg Kop hK xc hxc X M γ CX ℓ' h N hN l hl g
      hE.smooth hE.supp K ϑ
  set Df : R2 → R2 := fun x ↦
      KN Kop xc (Layer.packet N l X ϑ g) x - vKRing rg xc N (Layer.phiL l X) ϑ g K x with hDf
  have hDd0 : DifferentiableAt ℝ Df 0 := hKNd.sub hVd
  have hpt : ∀ i k : Fin 2, |pd k (fun y ↦ Df y i) 0| ≤ bz := by
    intro i k
    have hci : Analysis.cnormOn (halfPlaneN rg xc) 1 (fun x ↦ Df x i) ≤ ENNReal.ofReal bz := by
      have := hsize; unfold cnormVOn at this
      fin_cases i
      · exact (le_max_left _ _).trans this
      · exact (le_max_right _ _).trans this
    exact Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hbz0 hci [k] (by simp) 0 h0H
  have hD : ‖fderiv ℝ Df 0‖ ≤ 4 * bz := BoussinesqBlowup.norm_fderiv_le_four_mul hDd0 hbz0 hpt
  have hsplit : fderiv ℝ (KN Kop xc (Layer.packet N l X ϑ g)) 0 -
      g 0 • (Real.cos ϑ • Layer.shearCLM (N • Layer.gradV X 0)) =
      fderiv ℝ Df 0 + (fderiv ℝ (vKRing rg xc N (Layer.phiL l X) ϑ g K) 0 -
        g 0 • (Real.cos ϑ • Layer.shearCLM (N • Layer.gradV X 0))) := by
    have : fderiv ℝ Df 0 = fderiv ℝ (KN Kop xc (Layer.packet N l X ϑ g)) 0 -
        fderiv ℝ (vKRing rg xc N (Layer.phiL l X) ϑ g K) 0 := by
      rw [hDf]; exact fderiv_sub hKNd hVd
    rw [this]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hPz : (γ + CX) ^ ez ≤ (γ + CX) ^ (ez + en) := pow_le_pow_right₀ hP1 (by omega)
  have hPn : (γ + CX) ^ en ≤ (γ + CX) ^ (ez + en) := pow_le_pow_right₀ hP1 (by omega)
  have h1 : 4 * bz ≤ 4 * Cz * (γ + CX) ^ (ez + en) * G0 *
      (2 * N * l * (lam / (N * l)) ^ (K + 1)) := by
    rw [hbz, pow_one]
    have :=
      mul_le_mul_of_nonneg_left hPz
          (by positivity : 0 ≤ 4 * Cz * G0 * (2 * N * l * (lam / (N * l)) ^ (K + 1)))
    calc 4 * (Cz * (γ + CX) ^ ez * (G0 * (2 * N * ↑l) * (lam / (N * ↑l)) ^ (K + 1)))
        = 4 * Cz * G0 * (2 * N * l * (lam / (N * l)) ^ (K + 1)) * (γ + CX) ^ ez := by ring
      _ ≤ 4 * Cz * G0 * (2 * N * l * (lam / (N * l)) ^ (K + 1)) * (γ + CX) ^ (ez + en) := this
      _ = _ := by ring
  have h2 : Cn * (γ + CX) ^ en * G0 * ((lam + hessSize X + rg.r₀⁻¹) / (N * l)) ≤
      Cn * (γ + CX) ^ (ez + en) * G0 * ((lam + hessSize X + rg.r₀⁻¹) / (N * l)) := by
    gcongr
  have f1 : 0 ≤ 4 * Cz * (γ + CX) ^ (ez + en) * G0 * ((lam + hessSize X + rg.r₀⁻¹) / (N * l)) := by
    positivity
  have f2 : 0 ≤ Cn * (γ + CX) ^ (ez + en) * G0 * (2 * N * l * (lam / (N * l)) ^ (K + 1)) := by
    positivity
  calc ‖fderiv ℝ Df 0‖ + _ ≤
        4 * bz + Cn * (γ + CX) ^ en * G0 * ((lam + hessSize X + rg.r₀⁻¹) / (N * l)) :=
        add_le_add hD hnode
    _ ≤ 4 * Cz * (γ + CX) ^ (ez + en) * G0 * (2 * N * l * (lam / (N * l)) ^ (K + 1)) +
        Cn * (γ + CX) ^ (ez + en) * G0 * ((lam + hessSize X + rg.r₀⁻¹) / (N * l)) :=
          add_le_add h1 h2
    _ ≤ (4 * Cz + Cn) * (γ + CX) ^ (ez + en) * G0 *
        ((lam + hessSize X + rg.r₀⁻¹) / (N * l) + 2 * N * l * (lam / (N * l)) ^ (K + 1)) := by
        linarith

/-- A vector field with `C^0` norm at most `b` on the half-plane `r > 0` about the node is at most
`2 b` at the node. -/
theorem norm_apply_zero_le_of_cnormVOn (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc) {v : R2 → R2}
    {b : ℝ} (hb : 0 ≤ b)
    (h : cnormVOn (halfPlaneN rg xc) 0 v ≤ ENNReal.ofReal b) : ‖v 0‖ ≤ 2 * b := by
  have h0H : (0 : R2) ∈ halfPlaneN rg xc :=
    radN_pos_of_mem_ball rg xc hxc 0 (Metric.mem_ball_self rg.R₀_pos)
  have hpt : ∀ i : Fin 2, |v 0 i| ≤ b := by
    intro i
    have hci : Analysis.cnormOn (halfPlaneN rg xc) 0 (fun x ↦ v x i) ≤ ENNReal.ofReal b := by
      unfold cnormVOn at h
      fin_cases i
      · exact (le_max_left _ _).trans h
      · exact (le_max_right _ _).trans h
    exact Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hb hci [] (by simp) 0 h0H
  have := BoussinesqBlowup.norm_le_abs_add_abs (v 0)
  linarith [hpt 0, hpt 1]

/-- The velocity of the packet at the node is at most
`C (γ + CX) ^ e G0 (1 / (N l) + (λ / (N l)) ^ (K + 1))`. -/
theorem norm_KN_packet_zero_le :
    ∀ (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2), Ring3D.KaxiFacts rg.r₀ Kop →
    ∀ (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHypRing rg g ℓ' G0 lam (N * l) imax →
      ∀ (K : ℕ), 2 * K + 2 ≤ imax → ∀ (ϑ : ℝ),
        ‖KN Kop xc (Layer.packet N l X ϑ g) 0‖ ≤
          C * (γ + CX) ^ e' * G0 * (1 / (N * l) + (lam / (N * l)) ^ (K + 1)) := by
  intro rg Kop hK imax
  obtain ⟨Cz, hCz, ez, hz⟩ := exists_cnormVOn_KN_packet_sub_vK_ring_le rg Kop hK imax
  obtain ⟨Cn, hCn, en, hn⟩ := lemma42ringv_node_size rg imax
  refine ⟨2 * Cz + Cn, by positivity, ez + en, ?_⟩
  intro xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE K hKi ϑ
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hℓ := h.ℓ'_pos
  have hℓ1 : ℓ' ≤ 1 := h.ℓ'_le.trans (min_le_left _ _)
  have hP1 : 1 ≤ γ + CX := by linarith
  have hG0 := hE.G0_nonneg
  have hlam1 : 1 ≤ lam := by
    have hlampos : 0 < lam := lt_of_lt_of_le (inv_pos.2 rg.r₀_pos) hE.r0inv_le_lam
    nlinarith only [hE.lam_ell, hℓ1, hlampos, hℓ]
  have hsize := hz xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE 0 K ϑ (by omega)
  have hnode := (hn xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE K hKi ϑ).2
  set bz : ℝ := Cz * (γ + CX) ^ ez * (G0 * (2 * N * l) ^ 0 * (lam / (N * l)) ^ (K + 1)) with hbz
  have hbz0 : 0 ≤ bz := by positivity
  have hD : ‖KN Kop xc (Layer.packet N l X ϑ g) 0 - vKRing rg xc N (Layer.phiL l X) ϑ g K 0‖ ≤
      2 * bz := by
    have := norm_apply_zero_le_of_cnormVOn rg xc hxc hbz0 hsize
    exact this
  have hsplit : KN Kop xc (Layer.packet N l X ϑ g) 0 =
      (KN Kop xc (Layer.packet N l X ϑ g) 0 - vKRing rg xc N (Layer.phiL l X) ϑ g K 0) +
        vKRing rg xc N (Layer.phiL l X) ϑ g K 0 := by abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hPz : (γ + CX) ^ ez ≤ (γ + CX) ^ (ez + en) := pow_le_pow_right₀ hP1 (by omega)
  have hPn : (γ + CX) ^ en ≤ (γ + CX) ^ (ez + en) := pow_le_pow_right₀ hP1 (by omega)
  have h1 : 2 * bz ≤ 2 * Cz * (γ + CX) ^ (ez + en) * G0 * (lam / (N * l)) ^ (K + 1) := by
    rw [hbz, pow_zero, mul_one]
    have :=
      mul_le_mul_of_nonneg_left hPz (by positivity : 0 ≤ 2 * Cz * G0 * (lam / (N * l)) ^ (K + 1))
    calc 2 * (Cz * (γ + CX) ^ ez * (G0 * (lam / (N * ↑l)) ^ (K + 1)))
        = 2 * Cz * G0 * (lam / (N * l)) ^ (K + 1) * (γ + CX) ^ ez := by ring
      _ ≤ 2 * Cz * G0 * (lam / (N * l)) ^ (K + 1) * (γ + CX) ^ (ez + en) := this
      _ = _ := by ring
  have h2 : Cn * (γ + CX) ^ en * G0 / (N * l) ≤ Cn * (γ + CX) ^ (ez + en) * G0 / (N * l) := by
    gcongr
  have f1 : 0 ≤ 2 * Cz * (γ + CX) ^ (ez + en) * G0 * (1 / (N * l)) := by positivity
  have f2 : 0 ≤ Cn * (γ + CX) ^ (ez + en) * G0 * (lam / (N * l)) ^ (K + 1) := by positivity
  calc ‖KN Kop xc (Layer.packet N l X ϑ g) 0 - vKRing rg xc N (Layer.phiL l X) ϑ g K 0‖ +
        ‖vKRing rg xc N (Layer.phiL l X) ϑ g K 0‖
      ≤ 2 * bz + Cn * (γ + CX) ^ en * G0 / (N * l) := add_le_add hD hnode
    _ ≤ 2 * Cz * (γ + CX) ^ (ez + en) * G0 * (lam / (N * l)) ^ (K + 1) +
        Cn * (γ + CX) ^ (ez + en) * G0 / (N * l) := add_le_add h1 h2
    _ = 2 * Cz * (γ + CX) ^ (ez + en) * G0 * (lam / (N * l)) ^ (K + 1) +
        Cn * (γ + CX) ^ (ez + en) * G0 * (1 / (N * l)) := by ring
    _ ≤ (2 * Cz + Cn) * (γ + CX) ^ (ez + en) * G0 * (1 / (N * l) + (lam / (N * l)) ^ (K + 1)) := by
        linarith

/-- For an envelope flat to order `2 K + 2` at the node and `ϑ = 0`, the velocity of the packet at
the node is at most `C (γ + CX) ^ e G0 ((1/r₀ + |Hess X|) / (N l)² + (λ / (N l)) ^ (K + 1))`. -/
private theorem lemma42ringv_site_flat :
    ∀ (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2), Ring3D.KaxiFacts rg.r₀ Kop →
    ∀ (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHypRing rg g ℓ' G0 lam (N * l) imax →
      ∀ (K : ℕ), 1 ≤ K → 2 * K + 2 ≤ imax →
        (∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ 2 * K + 2 → iteratedPartialDeriv w g 0 = 0) →
        ‖KN Kop xc (Layer.packet N l X 0 g) 0‖ ≤
          C * (γ + CX) ^ e' * G0 * ((rg.r₀⁻¹ + hessSize X) / (N * l) ^ 2 +
            (lam / (N * l)) ^ (K + 1)) := by
  intro rg Kop hK imax
  obtain ⟨Cz, hCz, ez, hz⟩ := exists_cnormVOn_KN_packet_sub_vK_ring_le rg Kop hK imax
  obtain ⟨Cn, hCn, en, hn⟩ := lemma42ringv_node_flat rg imax
  refine ⟨2 * Cz + Cn, by positivity, ez + en, ?_⟩
  intro xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE K hK1 hKi hflat
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hℓ := h.ℓ'_pos
  have hℓ1 : ℓ' ≤ 1 := h.ℓ'_le.trans (min_le_left _ _)
  have hP1 : 1 ≤ γ + CX := by linarith
  have hG0 := hE.G0_nonneg
  have hlam1 : 1 ≤ lam := by
    have hlampos : 0 < lam := lt_of_lt_of_le (inv_pos.2 rg.r₀_pos) hE.r0inv_le_lam
    nlinarith only [hE.lam_ell, hℓ1, hlampos, hℓ]
  have hQ0 : 0 ≤ hessSize X := by unfold hessSize; positivity
  have hr0 : 0 ≤ rg.r₀⁻¹ := inv_nonneg.2 rg.r₀_pos.le
  have hsize := hz xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE 0 K 0 (by omega)
  have hnode := hn xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE K hK1 hKi hflat
  set bz : ℝ := Cz * (γ + CX) ^ ez * (G0 * (2 * N * l) ^ 0 * (lam / (N * l)) ^ (K + 1)) with hbz
  have hbz0 : 0 ≤ bz := by positivity
  have hD : ‖KN Kop xc (Layer.packet N l X 0 g) 0 - vKRing rg xc N (Layer.phiL l X) 0 g K 0‖ ≤
      2 * bz := by
    have := norm_apply_zero_le_of_cnormVOn rg xc hxc hbz0 hsize
    exact this
  have hsplit : KN Kop xc (Layer.packet N l X 0 g) 0 =
      (KN Kop xc (Layer.packet N l X 0 g) 0 - vKRing rg xc N (Layer.phiL l X) 0 g K 0) +
        vKRing rg xc N (Layer.phiL l X) 0 g K 0 := by abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hPz : (γ + CX) ^ ez ≤ (γ + CX) ^ (ez + en) := pow_le_pow_right₀ hP1 (by omega)
  have hPn : (γ + CX) ^ en ≤ (γ + CX) ^ (ez + en) := pow_le_pow_right₀ hP1 (by omega)
  have h1 : 2 * bz ≤ 2 * Cz * (γ + CX) ^ (ez + en) * G0 * (lam / (N * l)) ^ (K + 1) := by
    rw [hbz, pow_zero, mul_one]
    have :=
      mul_le_mul_of_nonneg_left hPz (by positivity : 0 ≤ 2 * Cz * G0 * (lam / (N * l)) ^ (K + 1))
    calc 2 * (Cz * (γ + CX) ^ ez * (G0 * (lam / (N * ↑l)) ^ (K + 1)))
        = 2 * Cz * G0 * (lam / (N * l)) ^ (K + 1) * (γ + CX) ^ ez := by ring
      _ ≤ 2 * Cz * G0 * (lam / (N * l)) ^ (K + 1) * (γ + CX) ^ (ez + en) := this
      _ = _ := by ring
  have h2 : Cn * (γ + CX) ^ en * G0 / (N * l) ^ 2 * (rg.r₀⁻¹ + hessSize X) ≤
      Cn * (γ + CX) ^ (ez + en) * G0 / (N * l) ^ 2 * (rg.r₀⁻¹ + hessSize X) := by
    gcongr
  have f1 : 0 ≤ 2 * Cz * (γ + CX) ^ (ez + en) * G0 * ((rg.r₀⁻¹ + hessSize X) / (N * l) ^ 2) := by
    positivity
  have f2 : 0 ≤ Cn * (γ + CX) ^ (ez + en) * G0 * (lam / (N * l)) ^ (K + 1) := by positivity
  calc ‖KN Kop xc (Layer.packet N l X 0 g) 0 - vKRing rg xc N (Layer.phiL l X) 0 g K 0‖ +
        ‖vKRing rg xc N (Layer.phiL l X) 0 g K 0‖
      ≤ 2 * bz + Cn * (γ + CX) ^ en * G0 / (N * l) ^ 2 * (rg.r₀⁻¹ + hessSize X) :=
        add_le_add hD hnode
    _ ≤ 2 * Cz * (γ + CX) ^ (ez + en) * G0 * (lam / (N * l)) ^ (K + 1) +
        Cn * (γ + CX) ^ (ez + en) * G0 / (N * l) ^ 2 * (rg.r₀⁻¹ + hessSize X) := add_le_add h1 h2
    _ = 2 * Cz * (γ + CX) ^ (ez + en) * G0 * (lam / (N * l)) ^ (K + 1) +
        Cn * (γ + CX) ^ (ez + en) * G0 * ((rg.r₀⁻¹ + hessSize X) / (N * l) ^ 2) := by ring
    _ ≤ (2 * Cz + Cn) * (γ + CX) ^ (ez + en) * G0 *
        ((rg.r₀⁻¹ + hessSize X) / (N * l) ^ 2 + (lam / (N * l)) ^ (K + 1)) := by linarith

/-- If moreover `λ ^ (K + 1) ≤ (N l) ^ (K - 1) (1/r₀ + |Hess X|)`, the tail is absorbed and the
velocity at the node is at most `C (γ + CX) ^ e G0 (1/r₀ + |Hess X|) / (N l)²`. -/
theorem norm_KN_packet_zero_le_of_flat :
    ∀ (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2), Ring3D.KaxiFacts rg.r₀ Kop →
    ∀ (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHypRing rg g ℓ' G0 lam (N * l) imax →
      ∀ (K : ℕ), 1 ≤ K → 2 * K + 2 ≤ imax →
        (∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ 2 * K + 2 → iteratedPartialDeriv w g 0 = 0) →
        lam ^ (K + 1) ≤ (N * l) ^ (K - 1) * (rg.r₀⁻¹ + hessSize X) →
        ‖KN Kop xc (Layer.packet N l X 0 g) 0‖ ≤
          C * (γ + CX) ^ e' * G0 * ((rg.r₀⁻¹ + hessSize X) / (N * l) ^ 2) := by
  intro rg Kop hK imax
  obtain ⟨C, hC, e, hc⟩ := lemma42ringv_site_flat rg Kop hK imax
  refine ⟨2 * C, by positivity, e, ?_⟩
  intro xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE K hK1 hKi hflat habs
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hG0 := hE.G0_nonneg
  have hmain := hc xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE K hK1 hKi hflat
  have hq : (lam / (N * l)) ^ (K + 1) ≤ (rg.r₀⁻¹ + hessSize X) / (N * l) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hK2 : K + 1 = (K - 1) + 2 := by omega
    calc lam ^ (K + 1) * (N * l) ^ 2 ≤ (N * l) ^ (K - 1) * (rg.r₀⁻¹ + hessSize X) * (N * l) ^ 2 :=
          mul_le_mul_of_nonneg_right habs (by positivity)
      _ = (rg.r₀⁻¹ + hessSize X) * (N * l) ^ (K + 1) := by rw [hK2, pow_add]; ring
  have hF : 0 ≤ C * (γ + CX) ^ e * G0 := by positivity
  calc ‖KN Kop xc (Layer.packet N l X 0 g) 0‖
      ≤ C * (γ + CX) ^ e * G0 * ((rg.r₀⁻¹ + hessSize X) / (N * l) ^ 2 +
        (lam / (N * l)) ^ (K + 1)) := hmain
    _ ≤ C * (γ + CX) ^ e * G0 * ((rg.r₀⁻¹ + hessSize X) / (N * l) ^ 2 +
        (rg.r₀⁻¹ + hessSize X) / (N * l) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hq) hF
    _ = 2 * C * (γ + CX) ^ e * G0 * ((rg.r₀⁻¹ + hessSize X) / (N * l) ^ 2) := by ring

end Layer
end Ring
end EulerBlowup
