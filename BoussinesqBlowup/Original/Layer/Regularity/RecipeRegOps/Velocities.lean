/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import PDE.FDeriv.PartialDeriv.Regularity

public import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegOps.Velocities.ModelSize

/-!
# Lipschitz bound of the model velocity

The terms `parA`, the partial sums `parAK`, the envelope `uMenvC` and the slot sums of `uMpacket`
are additive in their sources and Lipschitz in the phase (`reg_uMpres_lip_aux_parAK_X`,
`reg_uMpres_lip_aux_uMenvC_X`). Together they give `reg_uMpres_lip`: for `δ`-close data and
presentations that differ by `βd`, the model velocities `uMpres` differ by a multiple of `βd` and
`δ` in `C^n`. The background scalars and the frozen wave velocity are in
`BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave`, and the package and size of
`uMpres` are in `BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.ModelSize`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Evolution
open Layer

/-- Each term `parA` for the phase `l X` is additive in the source `g` on the ball. -/
private theorem reg_uMpres_lip_aux_parA_lin {Mdeg : ℕ} {N c r₀ : ℝ} {l : ℕ}
    {Xt : Analysis.Poly Mdeg}
    {g₁ g₂ : R2 → ℝ}
    (hnd : ∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt) x) (hN : N ≠ 0)
    (hl : l ≠ 0) (hc : 0 < c)
    (hg₁ : ContDiffOn ℝ ∞ g₁ (ball (0 : R2) r₀)) (hg₂ : ContDiffOn ℝ ∞ g₂ (ball (0 : R2) r₀)) :
    ∀ k : ℕ, EqOn (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) (fun y ↦ g₁ y - g₂ y) k)
      (fun x ↦ parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g₁ k x
        - parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g₂ k x) (ball (0 : R2) r₀) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  obtain ⟨h1, -⟩ := reg_uMpres_size_aux_parA_smooth hnd hN hl hc hg₁
  obtain ⟨h2, -⟩ := reg_uMpres_size_aux_parA_smooth hnd hN hl hc hg₂
  intro k
  induction k with
  | zero => intro x _; simp only [parA]; push_cast; ring
  | succ k ih =>
    intro x hx
    change parT N _ (parA N _ (fun y ↦ g₁ y - g₂ y) k) x / _ = parT N _ (parA N _ g₁ k) x / _ -
        parT N _ (parA N _ g₂ k) x / _
    rw [reg_uMpres_lip_aux_parT_congr hS N _ ih hx,
      reg_uMpres_lip_aux_parT_sub hS N _ (h1 k).1 (h1 k).2 (h2 k).1 (h2 k).2 hx, sub_div]

/-- The partial sums `parAK` for the phase `l X` are additive in the source `g` on the ball. -/
private theorem reg_uMpres_lip_aux_parAK_lin {Mdeg : ℕ} {N c r₀ : ℝ} {l : ℕ}
    {Xt : Analysis.Poly Mdeg}
    {g₁ g₂ : R2 → ℝ}
    (hnd : ∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt) x) (hN : N ≠ 0)
    (hl : l ≠ 0) (hc : 0 < c)
    (hg₁ : ContDiffOn ℝ ∞ g₁ (ball (0 : R2) r₀))
    (hg₂ : ContDiffOn ℝ ∞ g₂ (ball (0 : R2) r₀)) (K : ℕ) :
    EqOn (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) (fun y ↦ g₁ y - g₂ y) K)
      (fun x ↦ parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g₁ K x
        - parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g₂ K x) (ball (0 : R2)
          r₀) := fun x hx ↦ by
  simp only [parAK, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ reg_uMpres_lip_aux_parA_lin hnd hN hl hc hg₁ hg₂ k hx

/-- The complex velocity envelope `uMenvC` for the phase `l X` is additive in the source `g` on the
ball. -/
private theorem reg_uMpres_lip_aux_uMenvC_lin {Mdeg : ℕ} {N c r₀ : ℝ} {l : ℕ}
    {Xt : Analysis.Poly Mdeg}
    {g₁ g₂ : R2 → ℝ}
    (hnd : ∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt) x) (hN : N ≠ 0)
    (hl : l ≠ 0) (hc : 0 < c)
    (hg₁ : ContDiffOn ℝ ∞ g₁ (ball (0 : R2) r₀)) (hg₂ : ContDiffOn ℝ ∞ g₂ (ball (0 : R2) r₀))
    (M : ℕ) (i : Fin 2) :
    EqOn (uMenvC M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) (fun y ↦ g₁ y - g₂ y) i)
      (fun x ↦ uMenvC M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g₁ i x
        - uMenvC M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) g₂ i x) (ball (0 : R2)
          r₀) := fun x hx ↦ by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  obtain ⟨-, h1⟩ := reg_uMpres_size_aux_parA_smooth hnd hN hl hc hg₁
  obtain ⟨-, h2⟩ := reg_uMpres_size_aux_parA_smooth hnd hN hl hc hg₂
  have hK := reg_uMpres_lip_aux_parAK_lin hnd hN hl hc hg₁ hg₂ M
  unfold uMenvC
  rw [reg_uMpres_lip_aux_pdC_congr hS hK i hx,
    reg_uMpres_lip_aux_pdC_sub hS (h1 M).1 (h1 M).2 (h2 M).1 (h2 M).2 i hx, hK hx]
  ring

/-- `requad q` is additive in its two inputs. -/
theorem reg_uMpres_lip_aux_requad_sub (q s : Fin 2) (a b a' b' : ℝ) :
    requad q (a - a') (b - b') s = requad q a b s - requad q a' b' s := by
  unfold requad
  split_ifs <;> ring

/-- The slot sums of `uMpacket` for the phase `l X` are additive in the sources `G_q` on the ball.
-/
private theorem reg_uMpres_lip_aux_out_lin {Mdeg : ℕ} {N c r₀ : ℝ} {l : ℕ} (M : ℕ)
    {Xt : Analysis.Poly Mdeg}
    (hnd : ∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt) x) (hN : N ≠ 0)
    (hl : l ≠ 0) (hc : 0 < c)
    {G₁ G₂ : Fin 2 → R2 → ℝ} (hG₁ : ∀ q, ContDiffOn ℝ ∞ (G₁ q) (ball (0 : R2) r₀))
    (hG₂ : ∀ q, ContDiffOn ℝ ∞ (G₂ q) (ball (0 : R2) r₀)) (m s : Fin 2) :
    EqOn (fun x ↦ ∑ q : Fin 2,
        requad q (uMpacket M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y)
          (fun y ↦ G₁ q y - G₂ q y) m x).1
          (uMpacket M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y)
            (fun y ↦ G₁ q y - G₂ q y) m x).2 s)
      (fun x ↦ (∑ q : Fin 2,
        requad q (uMpacket M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) (G₁ q) m x).1
          (uMpacket M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) (G₁ q) m x).2 s)
        - ∑ q : Fin 2,
        requad q (uMpacket M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) (G₂ q) m x).1
          (uMpacket M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) (G₂ q) m x).2 s) (ball
            (0 : R2) r₀) := by
  intro x hx
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hW := fun i ↦ reg_uMpres_lip_aux_uMenvC_lin hnd hN hl hc (hG₁ q) (hG₂ q) M i hx
  rw [← reg_uMpres_lip_aux_requad_sub]
  by_cases hm : m = 0
  · subst hm; simp only [uMpacket, ite_true, hW 1, Complex.sub_re,
        Complex.sub_im, neg_sub_neg]; ring_nf
  · simp only [uMpacket, ite_eq_right hm, hW 0, Complex.sub_re, Complex.sub_im]; ring_nf

/-- Each term `parA N (l X) g k` is Lipschitz in the phase: for phases within `δ` and `g` bounded by
`β` in `C^{m + 2k}`, the terms differ by at most `Lk β δ` in `C^m` on the ball. -/
private theorem reg_uMpres_lip_aux_parA_X (Mdeg : ℕ) (N R c r₀ : ℝ) (l : ℕ) :
    ∀ k m : ℕ, ∃ Lk : ℝ, 0 ≤ Lk ∧
    ∀ (Xt₁ Xt₂ : Analysis.Poly Mdeg) (g : R2 → ℝ) (β δ : ℝ), 0 ≤ β → 0 ≤ δ → ‖Xt₁‖ ≤ R → ‖Xt₂‖ ≤ R →
      ‖Xt₁ - Xt₂‖ ≤ δ → (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt₁) x) →
      (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt₂) x) → N ≠ 0 → l ≠ 0 → 0 < c →
      ContDiffOn ℝ ∞ g (ball (0 : R2) r₀) → Analysis.cnormOn (ball (0 : R2) r₀) (m + 2 * k) g ≤
        ENNReal.ofReal β →
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
          (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g k x).re
            - (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g k x).re) ≤
              ENNReal.ofReal (Lk * β * δ) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
          (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g k x).im
            - (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g k x).im) ≤
              ENNReal.ofReal (Lk * β * δ) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  intro k
  induction k with
  | zero =>
    intro m
    obtain ⟨Li, hLi0, hLi⟩ := reg_uMpres_lip_aux_inv_sub Mdeg N R c r₀ l m
    obtain ⟨Bi, _, hBi⟩ := reg_uMpres_size_aux_inv Mdeg N R c r₀ l m
    refine ⟨2 ^ m * Li, by positivity,
        fun Xt₁ Xt₂ g β δ hβ hδ h1 h2 h12 hnd1 hnd2 hN hl hc hg hgb ↦ ?_⟩
    simp only [Nat.mul_zero, Nat.add_zero] at hgb
    have hid := hLi Xt₁ Xt₂ δ hδ h1 h2 h12 hnd1 hnd2 hN hl hc
    obtain ⟨hi1s, -⟩ := hBi Xt₁ h1 hnd1 hN hl hc
    obtain ⟨hi2s, -⟩ := hBi Xt₂ h2 hnd2 hN hl hc
    have hre : EqOn (fun x ↦ (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g 0 x).re
          - (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g 0 x).re)
        (fun x ↦ (-1) * (g x * ((N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x)⁻¹
          - (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x)⁻¹))) (ball (0 : R2)
            r₀) := fun x _ ↦ by
      change (-((g x : ℂ) /
          ((N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x : ℝ) : ℂ))).re
        - (-((g x : ℂ) /
          ((N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x : ℝ) : ℂ))).re = _
      rw [Complex.neg_re, Complex.div_ofReal_re, Complex.ofReal_re, Complex.neg_re,
          Complex.div_ofReal_re,
        Complex.ofReal_re, div_eq_mul_inv, div_eq_mul_inv]; ring
    have him : EqOn (fun x ↦ (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g 0 x).im
          - (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g 0 x).im) (fun _ ↦
            (0 : ℝ)) (ball (0 : R2) r₀) :=
      fun x _ ↦ by
        change (-((g x : ℂ) /
            ((N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x : ℝ) : ℂ))).im
          - (-((g x : ℂ) /
            ((N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x : ℝ) : ℂ))).im = _
        rw [Complex.neg_im, Complex.div_ofReal_im, Complex.ofReal_im, Complex.neg_im,
            Complex.div_ofReal_im,
          Complex.ofReal_im]; ring
    constructor
    · rw [cnormOn_congr hS hre m]
      have h1 := cnormOn_mul_le hS hg (hi1s.sub hi2s) hβ (by positivity) hgb hid
      refine (cnormOn_const_mul_le (-1 : ℝ) h1).trans
          (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      simp; ring
    · rw [cnormOn_congr hS him m]
      refine (cnormOn_const_le _ m 0).trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [abs_zero]; positivity
  | succ k ih =>
    intro m
    obtain ⟨Lk', hLk'0, hLk'⟩ := ih (m + 2)
    obtain ⟨A', hA'0, hA'⟩ := reg_uMpres_size_aux_parA_bound Mdeg N R c r₀ l k (m + 2)
    obtain ⟨Φb, hΦ0, hΦ⟩ := reg_uMpres_size_aux_phi Mdeg R r₀ l (m + 2)
    obtain ⟨Cφ, hCφ0, hCφ⟩ := reg_uMpres_lip_aux_phi_sub Mdeg r₀ l (m + 2)
    obtain ⟨Bi, hBi0, hBi⟩ := reg_uMpres_size_aux_inv Mdeg N R c r₀ l m
    obtain ⟨Li, hLi0, hLi⟩ := reg_uMpres_lip_aux_inv_sub Mdeg N R c r₀ l m
    set Cpt : ℝ := 2 + 6 * 2 ^ m * |N| * Φb
    refine ⟨2 ^ m * ((Cpt * Lk' + 6 * 2 ^ m * |N| * Cφ * A') * Bi + Cpt * A' * Li), by positivity,
      fun Xt₁ Xt₂ g β δ hβ hδ h1 h2 h12 hnd1 hnd2 hN hl hc hg hgb ↦ ?_⟩
    have hgb' : Analysis.cnormOn (ball (0 : R2) r₀) (m + 2 + 2 * k) g ≤ ENNReal.ofReal β := by
      have : m + 2 * (k + 1) = m + 2 + 2 * k := by ring
      rw [this] at hgb; exact hgb
    obtain ⟨dre, dim⟩ := hLk' Xt₁ Xt₂ g β δ hβ hδ h1 h2 h12 hnd1 hnd2 hN hl hc hg hgb'
    obtain ⟨a2re, a2im⟩ := hA' Xt₂ g β hβ h2 hnd2 hN hl hc hg hgb'
    obtain ⟨hφ1s, hφ1b⟩ := hΦ Xt₁ h1
    obtain ⟨hφ2s, hφ2b⟩ := hΦ Xt₂ h2
    obtain ⟨-, hψb⟩ := hCφ Xt₁ Xt₂ δ h12
    obtain ⟨hi1s, hi1b⟩ := hBi Xt₁ h1 hnd1 hN hl hc
    obtain ⟨hi2s, -⟩ := hBi Xt₂ h2 hnd2 hN hl hc
    have hid := hLi Xt₁ Xt₂ δ hδ h1 h2 h12 hnd1 hnd2 hN hl hc
    obtain ⟨hk1, -⟩ := reg_uMpres_size_aux_parA_smooth hnd1 hN hl hc hg
    obtain ⟨hk2, -⟩ := reg_uMpres_size_aux_parA_smooth hnd2 hN hl hc hg
    obtain ⟨a1rs, a1is⟩ := hk1 k
    obtain ⟨a2rs, a2is⟩ := hk2 k
    have hdrs : ContDiffOn ℝ ∞ (fun y ↦
        ((fun x ↦ parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g k x
        - parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g k x) y).re) (ball (0 : R2) r₀) := by
      simpa only [Complex.sub_re] using a1rs.sub a2rs
    have hdis : ContDiffOn ℝ ∞ (fun y ↦
        ((fun x ↦ parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g k x
        - parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g k x) y).im) (ball (0 : R2) r₀) := by
      simpa only [Complex.sub_im] using a1is.sub a2is
    have dre' : Analysis.cnormOn (ball (0 : R2) r₀) (m + 2) (fun y ↦ ((fun x ↦
        parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g k x
          - parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g k x) y).re) ≤
            ENNReal.ofReal (Lk' * β * δ) := by
      omega
    have dim' : Analysis.cnormOn (ball (0 : R2) r₀) (m + 2) (fun y ↦ ((fun x ↦
        parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g k x
          - parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g k x) y).im) ≤
            ENNReal.ofReal (Lk' * β * δ) := by
      omega
    obtain ⟨i_re, i_im⟩ := reg_uMpres_size_aux_parT_bound hS hdrs hdis N hφ1s.contDiffOn m
        (by positivity) hΦ0
      dre' dim' hφ1b
    obtain ⟨ii_re, ii_im⟩ := reg_uMpres_lip_aux_parT_phase hS a2rs a2is N hφ1s.contDiffOn
        hφ2s.contDiffOn m
      (by positivity) (by positivity) a2re a2im hψb
    obtain ⟨iii_re, iii_im⟩ :=
      reg_uMpres_size_aux_parT_bound hS a2rs a2is N hφ2s.contDiffOn m (by positivity) hΦ0
      a2re a2im hφ2b
    have famT :=
      fun (φ : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (b : R2 → ℂ) (hbr : ContDiffOn ℝ ∞
          (fun y ↦ (b y).re) (ball (0 : R2) r₀))
      (hbi : ContDiffOn ℝ ∞ (fun y ↦ (b y).im) (ball (0 : R2) r₀)) ↦
      reg_uMpres_pkg_aux_parT hS ⟨reg_uMpres_size_aux_fam hS hbr, reg_uMpres_size_aux_fam hS hbi⟩
        (reg_uMpres_size_aux_fam hS (hφ.contDiffOn : ContDiffOn ℝ ∞ φ (ball (0 : R2) r₀))) N
    have T1d := famT _ hφ1s _ hdrs hdis
    have T1a2 := famT _ hφ1s _ a2rs a2is
    have T2a2 := famT _ hφ2s _ a2rs a2is
    have sT1d_re := T1d.1.smooth () (mem_univ _); have sT1d_im := T1d.2.smooth () (mem_univ _)
    have sT1a2_re := T1a2.1.smooth () (mem_univ _); have sT1a2_im := T1a2.2.smooth () (mem_univ _)
    have sT2a2_re := T2a2.1.smooth () (mem_univ _); have sT2a2_im := T2a2.2.smooth () (mem_univ _)
    have hsplit : ∀ (pr : ℂ → ℝ), (∀ z w : ℂ, pr (z - w) = pr z - pr w) →
        (∀ (z : ℂ) (r : ℝ), pr (z / (r : ℂ)) = pr z / r) →
        EqOn (fun x ↦ pr (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g (k + 1) x)
            - pr (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g (k + 1) x))
          (fun x ↦ (pr (parT N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) (fun y ↦
                parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g k y
                  - parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g k y) x)
              + (pr (parT N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y)
                (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g k) x)
                - pr (parT N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y)
                  (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g k) x)))
              * (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x)⁻¹
            + pr (parT N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y)
              (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g k) x)
              * ((N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x)⁻¹
                - (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x)⁻¹)) (ball (0 :
                  R2) r₀) := by
      intro pr hsub hdiv x hx
      have hT := reg_uMpres_lip_aux_parT_sub hS N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) a1rs
          a1is a2rs a2is hx
      change pr (parT N _ (parA N _ g k) x / ((N ^ 2 * gradSq _ x : ℝ) : ℂ))
        - pr (parT N _ (parA N _ g k) x / ((N ^ 2 * gradSq _ x : ℝ) : ℂ)) = _
      beta_reduce
      rw [hdiv, hdiv, hT, hsub, div_eq_mul_inv, div_eq_mul_inv]
      ring
    have hfin : 2 ^ m * ((Cpt * (Lk' * β * δ) + 6 * 2 ^ m * |N| * (Cφ * δ) * (A' * β))) * Bi
        + 2 ^ m * (Cpt * (A' * β)) * (Li * δ)
        = 2 ^ m * ((Cpt * Lk' + 6 * 2 ^ m * |N| * Cφ * A') * Bi + Cpt * A' * Li) * β * δ := by ring
    constructor
    · rw [cnormOn_congr hS (hsplit Complex.re Complex.sub_re Complex.div_ofReal_re) m]
      have s12 := cnormOn_add_le hS sT1d_re (sT1a2_re.sub sT2a2_re) (by positivity)
          (by positivity) i_re ii_re
      have p1 := cnormOn_mul_le hS (sT1d_re.add (sT1a2_re.sub sT2a2_re)) hi1s
          (by positivity) hBi0 s12 hi1b
      have p2 := cnormOn_mul_le hS sT2a2_re (hi1s.sub hi2s) (by positivity)
          (by positivity) iii_re hid
      exact (cnormOn_add_le hS ((sT1d_re.add (sT1a2_re.sub sT2a2_re)).mul hi1s)
          (sT2a2_re.mul (hi1s.sub hi2s))
        (by positivity) (by positivity) p1 p2).trans (ENNReal.ofReal_le_ofReal hfin.le)
    · rw [cnormOn_congr hS (hsplit Complex.im Complex.sub_im Complex.div_ofReal_im) m]
      have s12 := cnormOn_add_le hS sT1d_im (sT1a2_im.sub sT2a2_im) (by positivity)
          (by positivity) i_im ii_im
      have p1 := cnormOn_mul_le hS (sT1d_im.add (sT1a2_im.sub sT2a2_im)) hi1s
          (by positivity) hBi0 s12 hi1b
      have p2 := cnormOn_mul_le hS sT2a2_im (hi1s.sub hi2s) (by positivity)
          (by positivity) iii_im hid
      exact (cnormOn_add_le hS ((sT1d_im.add (sT1a2_im.sub sT2a2_im)).mul hi1s)
          (sT2a2_im.mul (hi1s.sub hi2s))
        (by positivity) (by positivity) p1 p2).trans (ENNReal.ofReal_le_ofReal hfin.le)

/-- The partial sum `parAK N (l X) g K` is Lipschitz in the phase, with bound `LK β δ` in `C^m` on
the ball. -/
private theorem reg_uMpres_lip_aux_parAK_X (Mdeg : ℕ) (N R c r₀ : ℝ) (l Kdeg m : ℕ) :
    ∃ LK : ℝ, 0 ≤ LK ∧
    ∀ (Xt₁ Xt₂ : Analysis.Poly Mdeg) (g : R2 → ℝ) (β δ : ℝ), 0 ≤ β → 0 ≤ δ → ‖Xt₁‖ ≤ R → ‖Xt₂‖ ≤ R →
      ‖Xt₁ - Xt₂‖ ≤ δ → (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt₁) x) →
      (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt₂) x) → N ≠ 0 → l ≠ 0 → 0 < c →
      ContDiffOn ℝ ∞ g (ball (0 : R2) r₀) → Analysis.cnormOn (ball (0 : R2) r₀) (m + 2 * Kdeg) g ≤
        ENNReal.ofReal β →
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
          (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g Kdeg x).re
            - (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g Kdeg x).re) ≤
              ENNReal.ofReal (LK * β * δ) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
          (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g Kdeg x).im
            - (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g Kdeg x).im) ≤
              ENNReal.ofReal (LK * β * δ) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  choose Lk hLk0 hLk using reg_uMpres_lip_aux_parA_X Mdeg N R c r₀ l
  refine ⟨∑ k ∈ Finset.range (Kdeg + 1), Lk k m, Finset.sum_nonneg (fun k _ ↦ hLk0 k m),
    fun Xt₁ Xt₂ g β δ hβ hδ h1 h2 h12 hnd1 hnd2 hN hl hc hg hgb ↦ ?_⟩
  obtain ⟨hk1, -⟩ := reg_uMpres_size_aux_parA_smooth hnd1 hN hl hc hg
  obtain ⟨hk2, -⟩ := reg_uMpres_size_aux_parA_smooth hnd2 hN hl hc hg
  have hk : ∀ k ∈ Finset.range (Kdeg + 1),
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g k x).re
          - (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g k x).re) ≤
            ENNReal.ofReal (Lk k m * β * δ) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
          (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g k x).im
          - (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g k x).im) ≤
            ENNReal.ofReal (Lk k m * β * δ) :=
    fun k hk ↦ by
      have hkle : k ≤ Kdeg := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      exact hLk k m Xt₁ Xt₂ g β δ hβ hδ h1 h2 h12 hnd1 hnd2 hN hl hc hg
          ((cnormOn_mono_order (by omega) g).trans hgb)
  have hre : EqOn (fun x ↦ (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g Kdeg x).re
        - (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g Kdeg x).re)
      (fun x ↦ ∑ k ∈ Finset.range (Kdeg + 1),
        ((parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g k x).re
        - (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g k x).re)) (ball (0 :
          R2) r₀) := fun x _ ↦ by
    simp only [parAK, Complex.re_sum, Finset.sum_sub_distrib]
  have him : EqOn (fun x ↦ (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g Kdeg x).im
        - (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g Kdeg x).im)
      (fun x ↦ ∑ k ∈ Finset.range (Kdeg + 1),
        ((parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g k x).im
        - (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g k x).im)) (ball (0 :
          R2) r₀) := fun x _ ↦ by
    simp only [parAK, Complex.im_sum, Finset.sum_sub_distrib]
  have hmul : (∑ k ∈ Finset.range (Kdeg + 1), Lk k m) * β * δ = ∑ k ∈ Finset.range (Kdeg + 1),
      Lk k m * β * δ := by
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [cnormOn_congr hS hre m, cnormOn_congr hS him m, hmul]
  exact ⟨cnormOn_sum_le hS _ (fun k x ↦
      (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g k x).re
        - (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g k x).re)
      (fun k _ ↦ (hk1 k).1.sub (hk2 k).1) (fun k ↦ Lk k m * β * δ) (fun k _ ↦ by
        have := hLk0 k m; positivity)
      (fun k hk' ↦ (hk k hk').1),
    cnormOn_sum_le hS _ (fun k x ↦ (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g k x).im
        - (parA N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g k x).im)
      (fun k _ ↦ (hk1 k).2.sub (hk2 k).2) (fun k ↦ Lk k m * β * δ) (fun k _ ↦ by
        have := hLk0 k m; positivity)
      (fun k hk' ↦ (hk k hk').2)⟩

/-- The real and imaginary parts of `uMenvC` written with real partial derivatives of `parAK`:
`∂ᵢ Re A - N ∂ᵢφ Im A` and `∂ᵢ Im A + N ∂ᵢφ Re A`. -/
private theorem reg_uMpres_lip_aux_uMenvC_eq {S : Set R2} (hS : IsOpen S) (M : ℕ) (N : ℝ)
    (φ : R2 → ℝ) (g : R2 → ℝ)
    (hKre : ContDiffOn ℝ ∞ (fun x ↦ (parAK N φ g M x).re) S)
    (hKim : ContDiffOn ℝ ∞ (fun x ↦ (parAK N φ g M x).im) S)
    (i : Fin 2) :
    EqOn (fun x ↦ (uMenvC M N φ g i x).re)
      (fun x ↦ pd i (fun y ↦ (parAK N φ g M y).re) x + (-N) * (pd i φ x * (parAK N φ g M x).im)) S ∧
    EqOn (fun x ↦ (uMenvC M N φ g i x).im)
      (fun x ↦ pd i (fun y ↦ (parAK N φ g M y).im) x +
        N * (pd i φ x * (parAK N φ g M x).re)) S := by
  have hpd := reg_uMpres_size_aux_pdC_re hS hKre hKim i
  constructor
  · intro x hx
    have e1 : (pdC i (parAK N φ g M) x).re = _ := hpd.1 hx
    simp only [uMenvC, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, e1]
    ring
  · intro x hx
    have e2 : (pdC i (parAK N φ g M) x).im = _ := hpd.2 hx
    simp only [uMenvC, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, e2]
    ring

/-- The complex velocity envelope `uMenvC` is Lipschitz in the phase, with bound `EX β δ` in `C^m`
on the ball when `g` is bounded by `β` in `C^{m + 1 + 2K}`. -/
private theorem reg_uMpres_lip_aux_uMenvC_X (Mdeg : ℕ) (N R c r₀ : ℝ) (l Kdeg m : ℕ) :
    ∃ EX : ℝ, 0 ≤ EX ∧
    ∀ (Xt₁ Xt₂ : Analysis.Poly Mdeg) (g : R2 → ℝ) (β δ : ℝ), 0 ≤ β → 0 ≤ δ → ‖Xt₁‖ ≤ R → ‖Xt₂‖ ≤ R →
      ‖Xt₁ - Xt₂‖ ≤ δ → (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt₁) x) →
      (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt₂) x) → N ≠ 0 → l ≠ 0 → 0 < c →
      ContDiffOn ℝ ∞ g (ball (0 : R2) r₀) →
      Analysis.cnormOn (ball (0 : R2) r₀) (m + 1 + 2 * Kdeg) g ≤
        ENNReal.ofReal β →
      ∀ i : Fin 2,
        Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
          (uMenvC Kdeg N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g i x).re
            - (uMenvC Kdeg N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g i x).re) ≤
              ENNReal.ofReal (EX * β * δ) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
          (uMenvC Kdeg N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g i x).im
            - (uMenvC Kdeg N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g i x).im) ≤
              ENNReal.ofReal (EX * β * δ) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  obtain ⟨L1, hL10, hL1⟩ := reg_uMpres_lip_aux_parAK_X Mdeg N R c r₀ l Kdeg (m + 1)
  obtain ⟨L0, hL00, hL0⟩ := reg_uMpres_lip_aux_parAK_X Mdeg N R c r₀ l Kdeg m
  obtain ⟨A0, hA00, hA0⟩ := reg_uMpres_size_aux_parAK_bound Mdeg N R c r₀ l Kdeg m
  obtain ⟨Φb, hΦ0, hΦ⟩ := reg_uMpres_size_aux_phi Mdeg R r₀ l (m + 1)
  obtain ⟨Cφ, hCφ0, hCφ⟩ := reg_uMpres_lip_aux_phi_sub Mdeg r₀ l (m + 1)
  refine ⟨L1 + |N| * (2 ^ m * Cφ * A0 + 2 ^ m * Φb * L0), by positivity,
    fun Xt₁ Xt₂ g β δ hβ hδ h1 h2 h12 hnd1 hnd2 hN hl hc hg hgb i ↦ ?_⟩
  have hgb0 : Analysis.cnormOn (ball (0 : R2) r₀) (m + 2 * Kdeg) g ≤ ENNReal.ofReal β :=
    (cnormOn_mono_order (by omega) g).trans hgb
  obtain ⟨d1re, d1im⟩ := hL1 Xt₁ Xt₂ g β δ hβ hδ h1 h2 h12 hnd1 hnd2 hN hl hc hg hgb
  obtain ⟨d0re, d0im⟩ := hL0 Xt₁ Xt₂ g β δ hβ hδ h1 h2 h12 hnd1 hnd2 hN hl hc hg hgb0
  obtain ⟨a0re, a0im⟩ := hA0 Xt₁ g β hβ h1 hnd1 hN hl hc hg hgb0
  obtain ⟨hφ1s, _⟩ := hΦ Xt₁ h1
  obtain ⟨hφ2s, hφ2b⟩ := hΦ Xt₂ h2
  obtain ⟨_, hψb⟩ := hCφ Xt₁ Xt₂ δ h12
  obtain ⟨-, hK1⟩ := reg_uMpres_size_aux_parA_smooth hnd1 hN hl hc hg
  obtain ⟨-, hK2⟩ := reg_uMpres_size_aux_parA_smooth hnd2 hN hl hc hg
  obtain ⟨K1re, K1im⟩ := hK1 Kdeg
  obtain ⟨K2re, K2im⟩ := hK2 Kdeg
  obtain ⟨e1re, e1im⟩ := reg_uMpres_lip_aux_uMenvC_eq hS Kdeg N (fun y ↦
      (l : ℝ) * Analysis.Poly.eval Xt₁ y) g K1re K1im i
  obtain ⟨e2re, e2im⟩ := reg_uMpres_lip_aux_uMenvC_eq hS Kdeg N (fun y ↦
      (l : ℝ) * Analysis.Poly.eval Xt₂ y) g K2re K2im i
  have hφ1S : ContDiffOn ℝ ∞ _ (ball (0 : R2) r₀) := hφ1s.contDiffOn
  have hφ2S : ContDiffOn ℝ ∞ _ (ball (0 : R2) r₀) := hφ2s.contDiffOn
  have p1s := ContDiffOn.partialDeriv (k := ∞) hφ1S i hS le_rfl
  have p2s := ContDiffOn.partialDeriv (k := ∞) hφ2S i hS le_rfl
  have pψ := reg_bgScalars_lip_aux_pd_sub hS hφ1S hφ2S i
  have bpψ : Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
      pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x
      - pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x) ≤ ENNReal.ofReal (Cφ * δ) := by
    rw [← cnormOn_congr hS pψ m]
    exact reg_bgScalars_size_aux_pd_le m _ i hψb
  have bp2 : Analysis.cnormOn (ball (0 : R2) r₀) m
      (pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y)) ≤
      ENNReal.ofReal Φb :=
    reg_bgScalars_size_aux_pd_le m _ i hφ2b
  have key : ∀ (u₁ u₂ v₁ v₂ : R2 → ℝ) (σ : ℝ), |σ| = 1 →
      ContDiffOn ℝ ∞ u₁ (ball (0 : R2) r₀) → ContDiffOn ℝ ∞ u₂ (ball (0 : R2) r₀) →
      ContDiffOn ℝ ∞ v₁ (ball (0 : R2) r₀) → ContDiffOn ℝ ∞ v₂ (ball (0 : R2) r₀) →
      Analysis.cnormOn (ball (0 : R2) r₀) (m + 1) (fun x ↦ u₁ x - u₂ x) ≤
        ENNReal.ofReal (L1 * β * δ) →
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦ v₁ x - v₂ x) ≤ ENNReal.ofReal (L0 * β * δ) →
      Analysis.cnormOn (ball (0 : R2) r₀) m v₁ ≤ ENNReal.ofReal (A0 * β) →
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        (pd i u₁ x + σ * N * (pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x * v₁ x))
          - (pd i u₂ x + σ * N * (pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x * v₂ x)))
        ≤ ENNReal.ofReal ((L1 + |N| * (2 ^ m * Cφ * A0 + 2 ^ m * Φb * L0)) * β * δ) := by
    intro u₁ u₂ v₁ v₂ σ hσ hu₁ hu₂ hv₁ hv₂ hud hvd hv1b
    have heq :
        EqOn (fun x ↦
          (pd i u₁ x + σ * N * (pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x * v₁ x))
          - (pd i u₂ x + σ * N * (pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x * v₂ x)))
        (fun x ↦ pd i (fun y ↦ u₁ y - u₂ y) x + σ * N *
          ((pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x -
            pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x) * v₁ x
            + pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x * (v₁ x - v₂ x))) (ball (0 :
              R2) r₀) := fun x hx ↦ by
      have := reg_bgScalars_lip_aux_pd_sub hS hu₁ hu₂ i hx
      simp only [] at this ⊢
      rw [this]; ring
    rw [cnormOn_congr hS heq m]
    have t1 : Analysis.cnormOn (ball (0 : R2) r₀) m (pd i (fun y ↦ u₁ y - u₂ y)) ≤
        ENNReal.ofReal (L1 * β * δ) :=
      reg_bgScalars_size_aux_pd_le m _ i hud
    have t2a := cnormOn_mul_le hS (p1s.sub p2s) hv₁ (by positivity) (by positivity) bpψ hv1b
    have t2b := cnormOn_mul_le hS p2s (hv₁.sub hv₂) hΦ0 (by positivity) bp2 hvd
    have t2 := cnormOn_const_mul_le (σ * N)
      (cnormOn_add_le hS ((p1s.sub p2s).mul hv₁) (p2s.mul (hv₁.sub hv₂)) (by positivity)
        (by positivity) t2a t2b)
    refine (cnormOn_add_le hS (ContDiffOn.partialDeriv (k := ∞) (hu₁.sub hu₂) i hS le_rfl)
      (contDiffOn_const.mul (((p1s.sub p2s).mul hv₁).add (p2s.mul (hv₁.sub hv₂)))) (by positivity)
        (by positivity)
      t1 t2).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [abs_mul, hσ, one_mul]; ring
  constructor
  · have heq : EqOn (fun x ↦ (uMenvC Kdeg N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g i x).re
          - (uMenvC Kdeg N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g i x).re)
        (fun x ↦
          (pd i (fun y ↦ (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g Kdeg y).re) x
            + (-1) * N * (pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x
              * (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g Kdeg x).im))
          - (pd i (fun y ↦ (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g Kdeg y).re) x
            + (-1) * N * (pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x
              * (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g Kdeg x).im))) (ball (0 : R2)
                r₀) := fun x hx ↦ by
      have E1 : (uMenvC Kdeg N _ g i x).re = _ := e1re hx
      have E2 : (uMenvC Kdeg N _ g i x).re = _ := e2re hx
      simp only [E1, E2]; ring
    rw [cnormOn_congr hS heq m]
    exact key _ _ _ _ (-1) (by norm_num) K1re K2re K1im K2im d1re d0im a0im
  · have heq : EqOn (fun x ↦ (uMenvC Kdeg N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g i x).im
          - (uMenvC Kdeg N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g i x).im)
        (fun x ↦
          (pd i (fun y ↦ (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g Kdeg y).im) x
            + 1 * N * (pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x
              * (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) g Kdeg x).re))
          - (pd i (fun y ↦ (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g Kdeg y).im) x
            + 1 * N * (pd i (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x
              * (parAK N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) g Kdeg x).re))) (ball (0 : R2)
                r₀) := fun x hx ↦ by
      have E1 : (uMenvC Kdeg N _ g i x).im = _ := e1im hx
      have E2 : (uMenvC Kdeg N _ g i x).im = _ := e2im hx
      simp only [E1, E2]; ring
    rw [cnormOn_congr hS heq m]
    exact key _ _ _ _ 1 (by norm_num) K1im K2im K1re K2re d1im d0re a0re

/-- The slot sum `∑_q requad q (pk1 q) (pk2 q) s` of smooth functions bounded by `E` is smooth and
bounded by `2E`. -/
theorem reg_uMpres_lip_aux_out_pair {S : Set R2} (hS : IsOpen S) {n : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (pk1 pk2 : Fin 2 → R2 → ℝ)
    (h : ∀ q : Fin 2, (ContDiffOn ℝ ∞ (pk1 q) S ∧ Analysis.cnormOn S n (pk1 q) ≤ ENNReal.ofReal E) ∧
      (ContDiffOn ℝ ∞ (pk2 q) S ∧ Analysis.cnormOn S n (pk2 q) ≤ ENNReal.ofReal E)) (s : Fin 2) :
    ContDiffOn ℝ ∞ (fun x ↦ ∑ q : Fin 2, requad q (pk1 q x) (pk2 q x) s) S ∧
      Analysis.cnormOn S n (fun x ↦ ∑ q : Fin 2, requad q (pk1 q x) (pk2 q x) s) ≤
        ENNReal.ofReal (E + E) := by
  have hterm := fun q ↦ reg_uFrPres_size_aux_requad (h q).1 (h q).2 q s
  refine ⟨ContDiffOn.sum fun q _ ↦ (hterm q).1, ?_⟩
  have := cnormOn_sum_le hS Finset.univ (fun q x ↦ requad q (pk1 q x) (pk2 q x) s)
      (fun q _ ↦ (hterm q).1)
    (fun _ ↦ E) (fun _ _ ↦ hE) (fun q _ ↦ (hterm q).2)
  have h2 : (∑ _q : Fin 2, E) = E + E := by rw [Fin.sum_univ_two]
  rw [h2] at this
  exact this

/-- Bounds on the envelope `uMenvC` give the same bounds on both coefficients of `uMpacket`. -/
private theorem reg_uMpres_lip_aux_packet_pair {S : Set R2} {n : ℕ} {b : ℝ} (M : ℕ)
    (N : ℝ) (φ : R2 → ℝ)
    (g : R2 → ℝ) (m : Fin 2)
    (h : ∀ i : Fin 2, (ContDiffOn ℝ ∞ (fun x ↦ (uMenvC M N φ g i x).re) S ∧
        Analysis.cnormOn S n (fun x ↦ (uMenvC M N φ g i x).re) ≤ ENNReal.ofReal b) ∧
      (ContDiffOn ℝ ∞ (fun x ↦ (uMenvC M N φ g i x).im) S ∧
        Analysis.cnormOn S n (fun x ↦ (uMenvC M N φ g i x).im) ≤ ENNReal.ofReal b)) :
    (ContDiffOn ℝ ∞ (fun x ↦ (uMpacket M N φ g m x).1) S ∧
        Analysis.cnormOn S n (fun x ↦ (uMpacket M N φ g m x).1) ≤ ENNReal.ofReal b) ∧
      (ContDiffOn ℝ ∞ (fun x ↦ (uMpacket M N φ g m x).2) S ∧
        Analysis.cnormOn S n (fun x ↦ (uMpacket M N φ g m x).2) ≤ ENNReal.ofReal b) := by
  obtain ⟨⟨h0rs, h0rb⟩, ⟨h0is, h0ib⟩⟩ := h 0
  obtain ⟨⟨h1rs, h1rb⟩, ⟨h1is, h1ib⟩⟩ := h 1
  by_cases hm : m = 0
  · subst hm
    constructor
    · simpa only [uMpacket, ite_true] using (⟨h1is, h1ib⟩ : _ ∧ _)
    · simpa only [uMpacket, ite_true] using reg_uFrPres_size_aux_neg ⟨h1rs, h1rb⟩
  · constructor
    · simpa only [uMpacket, ite_eq_right hm] using reg_uFrPres_size_aux_neg ⟨h0is, h0ib⟩
    · simpa only [uMpacket, ite_eq_right hm] using (⟨h0rs, h0rb⟩ : _ ∧ _)

/-- Bounds on the difference of two envelopes `uMenvC` give the same bounds on the differences of
the coefficients of `uMpacket`. -/
private theorem reg_uMpres_lip_aux_packet_pair_X {S : Set R2} {n : ℕ} {b : ℝ}
    (M : ℕ) (N : ℝ)
    (φ₁ φ₂ : R2 → ℝ) (g : R2 → ℝ) (m : Fin 2)
    (hs₁ : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ (uMenvC M N φ₁ g i x).re) S ∧
      ContDiffOn ℝ ∞ (fun x ↦ (uMenvC M N φ₁ g i x).im) S)
    (hs₂ : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ (uMenvC M N φ₂ g i x).re) S ∧
      ContDiffOn ℝ ∞ (fun x ↦ (uMenvC M N φ₂ g i x).im) S)
    (hd : ∀ i : Fin 2, Analysis.cnormOn S n (fun x ↦
      (uMenvC M N φ₁ g i x).re - (uMenvC M N φ₂ g i x).re) ≤ ENNReal.ofReal b ∧
      Analysis.cnormOn S n (fun x ↦ (uMenvC M N φ₁ g i x).im - (uMenvC M N φ₂ g i x).im) ≤
        ENNReal.ofReal b) :
    (ContDiffOn ℝ ∞ (fun x ↦ (uMpacket M N φ₁ g m x).1 - (uMpacket M N φ₂ g m x).1) S ∧
        Analysis.cnormOn S n (fun x ↦ (uMpacket M N φ₁ g m x).1 - (uMpacket M N φ₂ g m x).1) ≤
          ENNReal.ofReal b) ∧
      (ContDiffOn ℝ ∞ (fun x ↦ (uMpacket M N φ₁ g m x).2 - (uMpacket M N φ₂ g m x).2) S ∧
        Analysis.cnormOn S n (fun x ↦ (uMpacket M N φ₁ g m x).2 - (uMpacket M N φ₂ g m x).2) ≤
          ENNReal.ofReal b) := by
  have hr : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ (uMenvC M N φ₁ g i x).re - (uMenvC M N φ₂ g i x).re) S ∧
      Analysis.cnormOn S n (fun x ↦ (uMenvC M N φ₁ g i x).re - (uMenvC M N φ₂ g i x).re) ≤
        ENNReal.ofReal b :=
    fun i ↦ ⟨(hs₁ i).1.sub (hs₂ i).1, (hd i).1⟩
  have hi : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ (uMenvC M N φ₁ g i x).im - (uMenvC M N φ₂ g i x).im) S ∧
      Analysis.cnormOn S n (fun x ↦ (uMenvC M N φ₁ g i x).im - (uMenvC M N φ₂ g i x).im) ≤
        ENNReal.ofReal b :=
    fun i ↦ ⟨(hs₁ i).2.sub (hs₂ i).2, (hd i).2⟩
  have hneg : ∀ {f₁ f₂ : R2 → ℝ}, ContDiffOn ℝ ∞ (fun x ↦ f₁ x - f₂ x) S ∧
      Analysis.cnormOn S n (fun x ↦ f₁ x - f₂ x) ≤ ENNReal.ofReal b →
      ContDiffOn ℝ ∞ (fun x ↦ -f₁ x - -f₂ x) S ∧ Analysis.cnormOn S n (fun x ↦ -f₁ x - -f₂ x) ≤
        ENNReal.ofReal b := by
    intro f₁ f₂ hf
    have h1 := reg_uFrPres_size_aux_neg hf
    have heq : (fun x ↦ -(f₁ x - f₂ x)) = fun x ↦ -f₁ x - -f₂ x := by funext x; ring
    rw [heq] at h1; exact h1
  by_cases hm : m = 0
  · subst hm
    constructor
    · simpa only [uMpacket, ite_true] using hi 1
    · simpa only [uMpacket, ite_true] using hneg (hr 1)
  · constructor
    · simpa only [uMpacket, ite_eq_right hm] using hneg (hi 0)
    · simpa only [uMpacket, ite_eq_right hm] using hr 0

/-- The approximate velocity presentation is Lipschitz: for `δ`-close data and presentations of size
`β'` in `C^{n + 2M + 1}` that differ by `βd` there, the outputs differ by at most `L (βd + β' δ)` in
`C^n`. -/
theorem reg_uMpres_lip (Pr : Profiles) (p : LayerParams) (κ N T R γ c r₀ : ℝ) (l n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (B₁ B₂ : Background) (D₁ D₂ : KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegData Pr p κ B₁ D₁ τ R γ c r₀ → RegData Pr p κ B₂ D₂ τ R γ c r₀ →
      ∀ (δ : ℝ), 0 ≤ δ → DataClose B₁ B₂ D₁ D₂ τ δ →
      ∀ (P₁ P₂ : Analysis.Pres) (β' βd : ℝ), 0 ≤ β' → 0 ≤ βd →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₁ D₁) P₁ →
      PresPkg (Icc B₁.tIn τ) (Raw.seedSupp Pr p B₂ D₂) P₂ →
      PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) β' P₁ →
      PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) β' P₂ →
      PresDiff (Icc B₁.tIn τ) (n + 2 * p.M + 1) βd P₁ P₂ →
      ∀ (m s : Fin 2), ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n (fun x ↦ (uMpres p.M D₁.X N P₁ m).g l s t x -
          (uMpres p.M D₂.X N P₂ m).g l s t x) ≤
          ENNReal.ofReal (L * (βd + β' * δ)) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  obtain ⟨E, hE0, hE⟩ := reg_uMpres_size_aux_uMenvC_bound p.M N R c r₀ l p.M n
  obtain ⟨EX, hEX0, hEX⟩ := reg_uMpres_lip_aux_uMenvC_X p.M N R c r₀ l p.M n
  refine ⟨(E + E) + (EX + EX), by positivity,
      fun B₁ B₂ D₁ D₂ τ _ htIn _ h₁ h₂ δ hδ hclose P₁ P₂ β' βd hβ' hβd
    hP₁ hP₂ _ hs₂ hd m s t ht ↦ ?_⟩
  have ht2 : t ∈ Icc B₂.tIn τ := by rw [← htIn]; exact ht
  have hρr : γ * p.ell < r₀ := h₁.radii
  have hsub1 : Raw.seedSupp Pr p B₁ D₁ t ⊆ closedBall (0 : R2) (γ * p.ell) :=
    seedSupp_subset h₁ t ht
  have hsub2 : Raw.seedSupp Pr p B₂ D₂ t ⊆ closedBall (0 : R2) (γ * p.ell) :=
    seedSupp_subset h₂ t ht2
  have hvan : ∀ (D : KinData p.M) (P : Analysis.Pres),
      (∀ q, tsupport (P.g l q t) ⊆ closedBall (0 : R2) (γ * p.ell)) →
      ∀ x : R2, γ * p.ell < ‖x‖ → (uMpres p.M D.X N P m).g l s t x = 0 := by
    intro D P hsupp x hx
    have hUo : IsOpen (closedBall (0 : R2) (γ * p.ell))ᶜ := isClosed_closedBall.isOpen_compl
    refine reg_uMpres_pkg_aux_out_zero p.M D.X N P m l s t hUo (fun q y hy ↦ ?_) x ?_
    · exact reg_uMpres_pkg_aux_parAK_zero N _ _ hUo
        (fun z hz ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hsupp q h')) p.M y hy
    · rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; exact hx
  have hvan1 := hvan D₁ P₁ (fun q ↦ (hP₁.supp l q t ht).trans hsub1)
  have hvan2 := hvan D₂ P₂ (fun q ↦ (hP₂.supp l q t ht).trans hsub2)
  have hvan12 : ∀ x : R2, γ * p.ell < ‖x‖ →
      (uMpres p.M D₁.X N P₁ m).g l s t x - (uMpres p.M D₂.X N P₂ m).g l s t x = 0 := fun x hx ↦ by
    grind
  rw [cnorm_eq_cnormOn_ball_of_vanish hρr hvan12 n]
  by_cases hNl : N = 0 ∨ l = 0
  · have hzero : ∀ (D : KinData p.M) (P : Analysis.Pres) (x : R2),
        (uMpres p.M D.X N P m).g l s t x = 0 := by
      intro D P x
      refine reg_uMpres_pkg_aux_out_zero p.M D.X N P m l s t isOpen_univ (fun q ↦ ?_) x (mem_univ x)
      refine reg_uMpres_pkg_aux_parAK_deg N _ _ (fun y ↦ ?_) p.M
      rcases hNl with hN | hl
      · simp [hN]
      · subst hl
        have : (fun y : R2 ↦ ((0 : ℕ) : ℝ) * D.X t y) = fun _ ↦ 0 := by funext y; simp
        rw [this]
        simp [gradSq, pd]
    have heq : (fun x ↦ (uMpres p.M D₁.X N P₁ m).g l s t x - (uMpres p.M D₂.X N P₂ m).g l s t x) =
        fun _ ↦ 0 := by
      grind
    rw [heq]
    refine (cnormOn_const_le _ n 0).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [abs_zero]; positivity
  · obtain ⟨hN, hl⟩ := not_or.1 hNl
    have hXt1 : ‖D₁.Xt t‖ ≤ R := h₁.Xt_bd t ht
    have hXt2 : ‖D₂.Xt t‖ ≤ R := h₂.Xt_bd t ht2
    have hnd1 : ∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval (D₁.Xt t)) x :=
      fun x hx ↦ h₁.nondeg t ht x hx
    have hnd2 : ∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval (D₂.Xt t)) x :=
      fun x hx ↦ h₂.nondeg t ht2 x hx
    have hc : 0 < c := h₁.c_pos
    have h12 : ‖D₁.Xt t - D₂.Xt t‖ ≤ δ := hclose.Xt t ht
    have hg1 : ∀ q, ContDiffOn ℝ ∞ (P₁.g l q t) (ball (0 : R2) r₀) := fun q ↦
      ((hP₁.fam l q).smooth t ht).mono (subset_univ _)
    have hg2 : ∀ q, ContDiffOn ℝ ∞ (P₂.g l q t) (ball (0 : R2) r₀) := fun q ↦
      ((hP₂.fam l q).smooth t ht).mono (subset_univ _)
    have hg12 : ∀ q, ContDiffOn ℝ ∞ (fun y ↦ P₁.g l q t y - P₂.g l q t y)
        (ball (0 : R2) r₀) := fun q ↦
      (hg1 q).sub (hg2 q)
    have hb2 : ∀ q, Analysis.cnormOn (ball (0 : R2) r₀) (n + 1 + 2 * p.M) (P₂.g l q t) ≤
        ENNReal.ofReal β' := fun q ↦
      reg_presGrad_size_aux_le_of_cnorm _ (by omega) _ (hs₂ l q t ht)
    have hbd : ∀ q, Analysis.cnormOn (ball (0 : R2) r₀) (n + 1 + 2 * p.M) (fun y ↦
        P₁.g l q t y - P₂.g l q t y) ≤
        ENNReal.ofReal βd := fun q ↦
          reg_presGrad_size_aux_le_of_cnorm _ (by omega) _ (hd.2 l q t ht)
    have hA : ∀ q, _ := fun q ↦
        reg_uMpres_lip_aux_packet_pair (S := ball (0 : R2) r₀) p.M N
      (fun y ↦ (l : ℝ) * Analysis.Poly.eval (D₁.Xt t) y) (fun y ↦ P₁.g l q t y - P₂.g l q t y) m
      (hE (D₁.Xt t) _ βd hβd hXt1 hnd1 hN hl hc (hg12 q) (hbd q))
    obtain ⟨-, bA⟩ := reg_uMpres_lip_aux_out_pair hS (by positivity)
      (fun q x ↦ (uMpacket p.M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval (D₁.Xt t) y) (fun y ↦
        P₁.g l q t y - P₂.g l q t y) m x).1)
      (fun q x ↦ (uMpacket p.M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval (D₁.Xt t) y) (fun y ↦
        P₁.g l q t y - P₂.g l q t y) m x).2)
      hA s
    have hW1 := fun q ↦ hE (D₁.Xt t) (P₂.g l q t) β' hβ' hXt1 hnd1 hN hl hc (hg2 q) (hb2 q)
    have hW2 := fun q ↦ hE (D₂.Xt t) (P₂.g l q t) β' hβ' hXt2 hnd2 hN hl hc (hg2 q) (hb2 q)
    have hWd := fun q ↦ hEX (D₁.Xt t) (D₂.Xt t) (P₂.g l q t) β' δ hβ' hδ hXt1 hXt2 h12 hnd1 hnd2 hN
        hl hc (hg2 q) (hb2 q)
    have hB : ∀ q, _ := fun q ↦
        reg_uMpres_lip_aux_packet_pair_X (S := ball (0 : R2) r₀) p.M N
      (fun y ↦ (l : ℝ) * Analysis.Poly.eval (D₁.Xt t) y) (fun y ↦
        (l : ℝ) * Analysis.Poly.eval (D₂.Xt t) y) (P₂.g l q t) m
      (fun i ↦ ⟨((hW1 q) i).1.1, ((hW1 q) i).2.1⟩) (fun i ↦
        ⟨((hW2 q) i).1.1, ((hW2 q) i).2.1⟩) (hWd q)
    obtain ⟨-, bB⟩ := reg_uMpres_lip_aux_out_pair hS (by positivity)
      (fun q x ↦
        (uMpacket p.M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval (D₁.Xt t) y) (P₂.g l q t) m x).1
        - (uMpacket p.M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval (D₂.Xt t) y) (P₂.g l q t) m x).1)
      (fun q x ↦
        (uMpacket p.M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval (D₁.Xt t) y) (P₂.g l q t) m x).2
        - (uMpacket p.M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval (D₂.Xt t) y) (P₂.g l q t) m x).2)
      hB s
    have hsplit : EqOn (fun x ↦
        (uMpres p.M D₁.X N P₁ m).g l s t x - (uMpres p.M D₂.X N P₂ m).g l s t x)
        (fun x ↦ (∑ q : Fin 2, requad q
            (uMpacket p.M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval (D₁.Xt t) y) (fun y ↦
              P₁.g l q t y - P₂.g l q t y) m x).1
            (uMpacket p.M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval (D₁.Xt t) y) (fun y ↦
              P₁.g l q t y - P₂.g l q t y) m x).2 s)
          + ∑ q : Fin 2, requad q
            ((uMpacket p.M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval (D₁.Xt t) y) (P₂.g l q t) m x).1
              - (uMpacket p.M N (fun y ↦
                (l : ℝ) * Analysis.Poly.eval (D₂.Xt t) y) (P₂.g l q t) m x).1)
            ((uMpacket p.M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval (D₁.Xt t) y) (P₂.g l q t) m x).2
              - (uMpacket p.M N (fun y ↦
                (l : ℝ) * Analysis.Poly.eval (D₂.Xt t) y) (P₂.g l q t) m x).2) s)
        (ball (0 : R2) r₀) := fun x hx ↦ by
      have OL : (∑ q : Fin 2, requad q
            (uMpacket p.M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval (D₁.Xt t) y) (fun y ↦
              P₁.g l q t y - P₂.g l q t y) m x).1
            (uMpacket p.M N (fun y ↦ (l : ℝ) * Analysis.Poly.eval (D₁.Xt t) y) (fun y ↦
              P₁.g l q t y - P₂.g l q t y) m x).2 s) = _ :=
        reg_uMpres_lip_aux_out_lin p.M hnd1 hN hl hc (G₁ := fun q ↦ P₁.g l q t)
          (G₂ := fun q ↦ P₂.g l q t) hg1 hg2 m s hx
      change (∑ q : Fin 2, requad q (uMpacket p.M N (fun y ↦ (l : ℝ) * D₁.X t y) (P₁.g l q t) m x).1
          (uMpacket p.M N (fun y ↦ (l : ℝ) * D₁.X t y) (P₁.g l q t) m x).2 s)
        - (∑ q : Fin 2, requad q (uMpacket p.M N (fun y ↦ (l : ℝ) * D₂.X t y) (P₂.g l q t) m x).1
          (uMpacket p.M N (fun y ↦ (l : ℝ) * D₂.X t y) (P₂.g l q t) m x).2 s) = _
      simp only [KinData.X] at OL ⊢
      rw [OL]
      simp only [reg_uMpres_lip_aux_requad_sub, Finset.sum_sub_distrib]
      ring
    rw [cnormOn_congr hS hsplit n]
    have hsmA := (reg_uMpres_lip_aux_out_pair hS (by positivity) _ _ hA s).1
    have hsmB := (reg_uMpres_lip_aux_out_pair hS (by positivity) _ _ hB s).1
    refine (cnormOn_add_le hS hsmA hsmB (by positivity) (by positivity) bA bB).trans
        (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_nonneg hE0 hβd, mul_nonneg hEX0 (mul_nonneg hβ' hδ),
        mul_nonneg hE0 (mul_nonneg hβ' hδ),
      mul_nonneg hEX0 hβd]

end Evolution
end BoussinesqBlowup
