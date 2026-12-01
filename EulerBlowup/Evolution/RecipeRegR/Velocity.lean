/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities

public import EulerBlowup.Evolution.RecipeRegR.Velocity.SizeBounds

/-!
# Regularity of the piece velocity

The ring velocity `vMpres` of a piece is Lipschitz under `δ`-close data and presentations
(`reg_vMpres_lip`), and so is `wMpres`, the approximate velocity minus its frozen part
(`reg_wMpres_lip`). The same size and Lipschitz bounds hold for the quadratic term of the vorticity
force (`reg_FtO_quad_size`, `reg_FtO_quad_lip`). The regularity package and the size bounds of
`vMpres` are in `EulerBlowup.Evolution.RecipeRegR.Velocity.SizeBounds`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution
open BoussinesqBlowup.Layer BoussinesqBlowup.Evolution

/-- `aRing` changes in `C^m` by a multiple of `δ` when the node and the phase jet move by `δ`. -/
private theorem reg_vMpres_lip_s_pot_4_aux_aRing_X (g : RingGeom) (r₀ : ℝ)
    (hr₀ : r₀ ≤ g.R₀) (Mdeg : ℕ)
    (N R c : ℝ) (l : ℕ) :
    ∀ k m : ℕ, ∃ Lk : ℝ, 0 ≤ Lk ∧
    ∀ (xc₁ xc₂ : R2) (Xt₁ Xt₂ : Analysis.Poly Mdeg) (f : R2 → ℝ) (β δ : ℝ), g.NodeOK xc₁ →
    g.NodeOK xc₂ → 0 ≤ β → 0 ≤ δ →
      ‖Xt₁‖ ≤ R → ‖Xt₂‖ ≤ R → ‖Xt₁ - Xt₂‖ ≤ δ → ‖xc₁ - xc₂‖ ≤ δ →
      (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt₁) x) →
      (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt₂) x) → N ≠ 0 → l ≠ 0 → 0 < c →
      ContDiffOn ℝ ∞ f (ball (0 : R2) r₀) → Analysis.cnormOn (ball (0 : R2) r₀) (m + 2 * k) f ≤
        ENNReal.ofReal β →
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
          (Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f k x).re -
            (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k x).re) ≤
          ENNReal.ofReal (Lk * β * δ) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
          (Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f k x).im -
            (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k x).im) ≤
          ENNReal.ofReal (Lk * β * δ) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  intro k
  induction k with
  | zero =>
    intro m
    obtain ⟨Li, hLi0, hLi⟩ := Evolution.reg_uMpres_lip_aux_inv_sub Mdeg N R c r₀ l m
    obtain ⟨Bi, hBi0, hBi⟩ := Evolution.reg_uMpres_size_aux_inv Mdeg N R c r₀ l m
    obtain ⟨Wb, Bw, hWb0, hBw0, hW⟩ := reg_vMpres_size_s_unq_3_aux_W g r₀ hr₀ m
    obtain ⟨Lw, hLw0, hLw⟩ := reg_vMpres_lip_s_pot_4_aux_W_sub g r₀ hr₀ m
    refine ⟨2 ^ m * (2 ^ m * Bi + 2 ^ m * Wb * Li), by positivity,
      fun xc₁ xc₂ Xt₁ Xt₂ f β δ hx1 hx2 hβ hδ h1 h2 h12 hx12 hnd1 hnd2 hN hl hc hf hfb ↦ ?_⟩
    simp only [Nat.mul_zero, Nat.add_zero] at hfb
    have hid := hLi Xt₁ Xt₂ δ hδ h1 h2 h12 hnd1 hnd2 hN hl hc
    obtain ⟨hi1s, hi1b⟩ := hBi Xt₁ h1 hnd1 hN hl hc
    obtain ⟨hi2s, -⟩ := hBi Xt₂ h2 hnd2 hN hl hc
    obtain ⟨hr1s, -, -, -, -⟩ := hW xc₁ hx1
    obtain ⟨hr2s, hr2b, -, -, -⟩ := hW xc₂ hx2
    obtain ⟨hrd, -⟩ := hLw xc₁ xc₂ δ hx1 hx2 hδ hx12
    have hre :
        EqOn (fun x ↦ (Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f 0 x).re -
        (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f 0 x).re)
        (fun x ↦ ((g.radN xc₁ x - g.radN xc₂ x) * f x) *
          (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x)⁻¹
          + (g.radN xc₂ x * f x) *
            ((N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x)⁻¹ -
            (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x)⁻¹))
        (ball (0 : R2) r₀) := fun x _ ↦ by
      change (((g.radN xc₁ x * f x : ℝ) : ℂ) /
          ((N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x : ℝ) : ℂ)).re
        - (((g.radN xc₂ x * f x : ℝ) : ℂ) /
          ((N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x : ℝ) : ℂ)).re = _
      rw [Complex.div_ofReal_re, Complex.ofReal_re, Complex.div_ofReal_re, Complex.ofReal_re,
          div_eq_mul_inv,
        div_eq_mul_inv]; ring
    have him :
        EqOn (fun x ↦ (Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f 0 x).im -
        (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f 0 x).im)
        (fun _ ↦ (0 : ℝ)) (ball (0 : R2) r₀) := fun x _ ↦ by
      change (((g.radN xc₁ x * f x : ℝ) : ℂ) /
          ((N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x : ℝ) : ℂ)).im
        - (((g.radN xc₂ x * f x : ℝ) : ℂ) /
          ((N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x : ℝ) : ℂ)).im = _
      rw [Complex.div_ofReal_im, Complex.ofReal_im, Complex.div_ofReal_im, Complex.ofReal_im,
          zero_div, zero_div, sub_zero]
    constructor
    · rw [cnormOn_congr hS hre m]
      have hds : ContDiffOn ℝ ∞ (fun x ↦ g.radN xc₁ x - g.radN xc₂ x) (ball (0 : R2) r₀) :=
        hr1s.contDiffOn.sub hr2s.contDiffOn
      have b1 : Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
          (g.radN xc₁ x - g.radN xc₂ x) * f x) ≤
          ENNReal.ofReal (2 ^ m * δ * β) :=
        cnormOn_mul_le hS hds hf hδ hβ hrd hfb
      have b2 := cnormOn_mul_le hS (hds.mul hf) hi1s (by positivity) hBi0 b1 hi1b
      have b3 : Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦ g.radN xc₂ x * f x) ≤
          ENNReal.ofReal (2 ^ m * Wb * β) :=
        cnormOn_mul_le hS hr2s.contDiffOn hf hWb0 hβ hr2b hfb
      have b4 := cnormOn_mul_le hS (hr2s.contDiffOn.mul hf) (hi1s.sub hi2s) (by positivity)
          (by positivity) b3 hid
      refine (cnormOn_add_le hS ((hds.mul hf).mul hi1s)
          ((hr2s.contDiffOn.mul hf).mul (hi1s.sub hi2s)) (by positivity)
        (by positivity) b2 b4).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      ring
    · rw [cnormOn_congr hS him m]
      refine (cnormOn_const_le _ m 0).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [abs_zero]; positivity
  | succ k ih =>
    intro m
    obtain ⟨Lk', hLk'0, hLk'⟩ := ih (m + 2)
    obtain ⟨A', hA'0, hA'⟩ := reg_vMpres_size_s_unq_3_aux_aRing g r₀ hr₀ Mdeg N R c l k (m + 2)
    obtain ⟨Φb, hΦ0, hΦ⟩ := Evolution.reg_uMpres_size_aux_phi Mdeg R r₀ l (m + 2)
    obtain ⟨Cφ, hCφ0, hCφ⟩ := Evolution.reg_uMpres_lip_aux_phi_sub Mdeg r₀ l (m + 2)
    obtain ⟨Bi, hBi0, hBi⟩ := Evolution.reg_uMpres_size_aux_inv Mdeg N R c r₀ l m
    obtain ⟨Li, hLi0, hLi⟩ := Evolution.reg_uMpres_lip_aux_inv_sub Mdeg N R c r₀ l m
    obtain ⟨Wb, Bw, hWb0, hBw0, hW⟩ := reg_vMpres_size_s_unq_3_aux_W g r₀ hr₀ m
    obtain ⟨Lw, hLw0, hLw⟩ := reg_vMpres_lip_s_pot_4_aux_W_sub g r₀ hr₀ m
    set CT : ℝ := (2 + 6 * 2 ^ m * |N| * Φb) + 2 ^ m * Bw * (1 + |N| * (2 ^ m * Φb)) with hCT_def
    set Cph : ℝ := 6 * 2 ^ m * |N| * Cφ + 2 ^ m * Lw * (1 + |N| * (2 ^ m * Φb)) +
        2 ^ m * Bw * (|N| * (2 ^ m * Cφ))
      with hCph_def
    have hCT0 : 0 ≤ CT := by positivity
    have hCph0 : 0 ≤ Cph := by positivity
    refine ⟨2 ^ m * ((CT * Lk' + Cph * A') * Bi + CT * A' * Li), by positivity,
      fun xc₁ xc₂ Xt₁ Xt₂ f β δ hx1 hx2 hβ hδ h1 h2 h12 hx12 hnd1 hnd2 hN hl hc hf hfb ↦ ?_⟩
    have hfb' : Analysis.cnormOn (ball (0 : R2) r₀) (m + 2 + 2 * k) f ≤ ENNReal.ofReal β := by
      have : m + 2 * (k + 1) = m + 2 + 2 * k := by ring
      rw [this] at hfb; exact hfb
    obtain ⟨dre, dim⟩ := hLk' xc₁ xc₂ Xt₁ Xt₂ f β δ hx1 hx2 hβ hδ h1 h2 h12 hx12 hnd1 hnd2
        hN hl hc hf hfb'
    obtain ⟨⟨a2rs, a2re⟩, ⟨a2is, a2im⟩⟩ := hA' xc₂ Xt₂ f β hx2 hβ h2 hnd2 hN hl hc hf hfb'
    obtain ⟨hφ1s, hφ1b⟩ := hΦ Xt₁ h1
    obtain ⟨hφ2s, hφ2b⟩ := hΦ Xt₂ h2
    obtain ⟨-, hψb⟩ := hCφ Xt₁ Xt₂ δ h12
    obtain ⟨hi1s, hi1b⟩ := hBi Xt₁ h1 hnd1 hN hl hc
    obtain ⟨hi2s, -⟩ := hBi Xt₂ h2 hnd2 hN hl hc
    have hid := hLi Xt₁ Xt₂ δ hδ h1 h2 h12 hnd1 hnd2 hN hl hc
    obtain ⟨-, -, -, hw1s, hw1b⟩ := hW xc₁ hx1
    obtain ⟨-, -, -, hw2s, hw2b⟩ := hW xc₂ hx2
    obtain ⟨-, hwd⟩ := hLw xc₁ xc₂ δ hx1 hx2 hδ hx12
    obtain ⟨hk1, -⟩ := reg_vMpres_lip_s_pot_4_aux_aRing_smooth g hx1 hr₀ hnd1 hN hl hc hf
    obtain ⟨a1rs, a1is⟩ := hk1 k
    have hdrs : ContDiffOn ℝ ∞ (fun y ↦
        ((fun x ↦ Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f k x
        - Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k x) y).re) (ball
          (0 : R2) r₀) := by
      simpa only [Complex.sub_re] using a1rs.sub a2rs
    have hdis : ContDiffOn ℝ ∞ (fun y ↦
        ((fun x ↦ Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f k x
        - Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k x) y).im) (ball
          (0 : R2) r₀) := by
      simpa only [Complex.sub_im] using a1is.sub a2is
    have dre' : Analysis.cnormOn (ball (0 : R2) r₀) (m + 2) (fun y ↦
        ((fun x ↦ Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f k x
        - Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k x) y).re) ≤
          ENNReal.ofReal (Lk' * β * δ) := by
      omega
    have dim' : Analysis.cnormOn (ball (0 : R2) r₀) (m + 2) (fun y ↦
        ((fun x ↦ Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f k x
        - Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k x) y).im) ≤
          ENNReal.ofReal (Lk' * β * δ) := by
      omega
    obtain ⟨⟨sT1d_re, i_re⟩, ⟨sT1d_im, i_im⟩⟩ :=
      reg_vMpres_size_s_unq_3_aux_TLop_bound hS g xc₁ hdrs hdis N
      hφ1s.contDiffOn hw1s m (by positivity) hΦ0 hBw0 dre' dim' hφ1b hw1b
    obtain ⟨ii_re, ii_im⟩ := reg_vMpres_lip_s_pot_4_aux_TLop_phase hS g xc₁ xc₂ a2rs a2is N
        hφ1s.contDiffOn
      hφ2s.contDiffOn hw1s hw2s m (by positivity) hΦ0 (by positivity) hBw0 (by positivity) a2re a2im
        hφ1b hψb hw2b hwd
    obtain ⟨⟨sT2a2_re, iii_re⟩, ⟨sT2a2_im, iii_im⟩⟩ :=
      reg_vMpres_size_s_unq_3_aux_TLop_bound hS g xc₂ a2rs a2is N
      hφ2s.contDiffOn hw2s m (by positivity) hΦ0 hBw0 a2re a2im hφ2b hw2b
    obtain ⟨⟨sT1a2_re, -⟩, ⟨sT1a2_im, -⟩⟩ :=
      reg_vMpres_size_s_unq_3_aux_TLop_bound hS g xc₁ a2rs a2is N
      hφ1s.contDiffOn hw1s m (by positivity) hΦ0 hBw0 a2re a2im hφ1b hw1b
    have hsplit : ∀ (pr : ℂ → ℝ), (∀ z w : ℂ, pr (z - w) = pr z - pr w) →
        (∀ (z : ℂ) (r : ℝ), pr (z / (r : ℂ)) = pr z / r) →
        EqOn (fun x ↦
          pr (Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f (k + 1) x) -
          pr (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f (k + 1) x))
          (fun x ↦ (pr (Layer.TLop g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) (fun y ↦
                Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f k y -
                  Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k y) x)
              + (pr (Layer.TLop g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y)
                (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k) x)
                - pr (Layer.TLop g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y)
                  (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k) x)))
              * (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x)⁻¹
            + pr (Layer.TLop g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y)
              (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k) x)
              * ((N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) x)⁻¹ -
                (N ^ 2 * gradSq (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) x)⁻¹)) (ball
                (0 : R2) r₀) := by
      intro pr hsub hdiv x hx
      have hT := reg_vMpres_lip_s_pot_4_aux_TLop_sub hS g xc₁ N (fun y ↦
          (l : ℝ) * Analysis.Poly.eval Xt₁ y) a1rs a1is a2rs a2is hx
      change pr (Layer.TLop g xc₁ N _ (Layer.aRing g xc₁ N _ f k) x /
          ((N ^ 2 * gradSq _ x : ℝ) : ℂ))
        - pr (Layer.TLop g xc₂ N _ (Layer.aRing g xc₂ N _ f k) x /
          ((N ^ 2 * gradSq _ x : ℝ) : ℂ)) = _
      beta_reduce
      rw [hdiv, hdiv, hT, hsub, div_eq_mul_inv, div_eq_mul_inv]
      ring
    have hfin : 2 ^ m * ((CT * (Lk' * β * δ) + Cph * (A' * β) * δ)) * Bi +
        2 ^ m * (CT * (A' * β)) * (Li * δ)
        = 2 ^ m * ((CT * Lk' + Cph * A') * Bi + CT * A' * Li) * β * δ := by ring
    have ii_re' : Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        (Layer.TLop g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y)
          (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k) x).re
          - (Layer.TLop g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y)
            (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k) x).re) ≤
            ENNReal.ofReal (Cph * (A' * β) * δ) :=
      ii_re.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by rw [hCph_def]; ring)))
    have ii_im' : Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        (Layer.TLop g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y)
          (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k) x).im
          - (Layer.TLop g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y)
            (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k) x).im) ≤
            ENNReal.ofReal (Cph * (A' * β) * δ) :=
      ii_im.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by rw [hCph_def]; ring)))
    have i_re' : Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        (Layer.TLop g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) (fun y ↦
        Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f k y -
          Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k y) x).re) ≤
          ENNReal.ofReal (CT * (Lk' * β * δ)) := by
      omega
    have i_im' : Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        (Layer.TLop g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) (fun y ↦
        Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f k y -
          Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k y) x).im) ≤
          ENNReal.ofReal (CT * (Lk' * β * δ)) := by
      omega
    have iii_re' : Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        (Layer.TLop g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y)
          (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k) x).re) ≤
          ENNReal.ofReal (CT * (A' * β)) := by
      omega
    have iii_im' : Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        (Layer.TLop g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y)
          (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k) x).im) ≤
          ENNReal.ofReal (CT * (A' * β)) := by
      omega
    constructor
    · rw [cnormOn_congr hS (hsplit Complex.re Complex.sub_re Complex.div_ofReal_re) m]
      have s12 := cnormOn_add_le hS sT1d_re (sT1a2_re.sub sT2a2_re) (by positivity)
          (by positivity) i_re' ii_re'
      have p1 := cnormOn_mul_le hS (sT1d_re.add (sT1a2_re.sub sT2a2_re)) hi1s
          (by positivity) hBi0 s12 hi1b
      have p2 := cnormOn_mul_le hS sT2a2_re (hi1s.sub hi2s) (by positivity)
          (by positivity) iii_re' hid
      exact (cnormOn_add_le hS ((sT1d_re.add (sT1a2_re.sub sT2a2_re)).mul hi1s)
          (sT2a2_re.mul (hi1s.sub hi2s))
        (by positivity) (by positivity) p1 p2).trans (ENNReal.ofReal_le_ofReal hfin.le)
    · rw [cnormOn_congr hS (hsplit Complex.im Complex.sub_im Complex.div_ofReal_im) m]
      have s12 := cnormOn_add_le hS sT1d_im (sT1a2_im.sub sT2a2_im) (by positivity)
          (by positivity) i_im' ii_im'
      have p1 := cnormOn_mul_le hS (sT1d_im.add (sT1a2_im.sub sT2a2_im)) hi1s
          (by positivity) hBi0 s12 hi1b
      have p2 := cnormOn_mul_le hS sT2a2_im (hi1s.sub hi2s) (by positivity)
          (by positivity) iii_im' hid
      exact (cnormOn_add_le hS ((sT1d_im.add (sT1a2_im.sub sT2a2_im)).mul hi1s)
          (sT2a2_im.mul (hi1s.sub hi2s))
        (by positivity) (by positivity) p1 p2).trans (ENNReal.ofReal_le_ofReal hfin.le)

/-- `ARing` changes in `C^m` by a multiple of `δ` when the node and the phase jet move by `δ`. -/
private theorem reg_vMpres_lip_s_pot_4_aux_ARing_X (g : RingGeom) (r₀ : ℝ)
    (hr₀ : r₀ ≤ g.R₀) (Mdeg : ℕ)
    (N R c : ℝ) (l Kdeg m : ℕ) :
    ∃ LK : ℝ, 0 ≤ LK ∧
    ∀ (xc₁ xc₂ : R2) (Xt₁ Xt₂ : Analysis.Poly Mdeg) (f : R2 → ℝ) (β δ : ℝ), g.NodeOK xc₁ →
    g.NodeOK xc₂ → 0 ≤ β → 0 ≤ δ →
      ‖Xt₁‖ ≤ R → ‖Xt₂‖ ≤ R → ‖Xt₁ - Xt₂‖ ≤ δ → ‖xc₁ - xc₂‖ ≤ δ →
      (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt₁) x) →
      (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt₂) x) → N ≠ 0 → l ≠ 0 → 0 < c →
      ContDiffOn ℝ ∞ f (ball (0 : R2) r₀) → Analysis.cnormOn (ball (0 : R2) r₀) (m + 2 * Kdeg) f ≤
        ENNReal.ofReal β →
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
          (Layer.ARing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f Kdeg x).re -
            (Layer.ARing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f Kdeg x).re) ≤
          ENNReal.ofReal (LK * β * δ) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
          (Layer.ARing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f Kdeg x).im -
            (Layer.ARing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f Kdeg x).im) ≤
          ENNReal.ofReal (LK * β * δ) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  choose Lk hLk0 hLk using reg_vMpres_lip_s_pot_4_aux_aRing_X g r₀ hr₀ Mdeg N R c l
  refine ⟨∑ k ∈ Finset.range (Kdeg + 1), Lk k m, Finset.sum_nonneg (fun k _ ↦ hLk0 k m),
    fun xc₁ xc₂ Xt₁ Xt₂ f β δ hx1 hx2 hβ hδ h1 h2 h12 hx12 hnd1 hnd2 hN hl hc hf hfb ↦ ?_⟩
  obtain ⟨hk1, -⟩ := reg_vMpres_lip_s_pot_4_aux_aRing_smooth g hx1 hr₀ hnd1 hN hl hc hf
  obtain ⟨hk2, -⟩ := reg_vMpres_lip_s_pot_4_aux_aRing_smooth g hx2 hr₀ hnd2 hN hl hc hf
  have hk : ∀ k ∈ Finset.range (Kdeg + 1),
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        (Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f k x).re
          - (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k x).re) ≤
            ENNReal.ofReal (Lk k m * β * δ) ∧
        Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
          (Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f k x).im
          - (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k x).im) ≤
            ENNReal.ofReal (Lk k m * β * δ) :=
    fun k hk ↦ by
      have hkle : k ≤ Kdeg := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      exact hLk k m xc₁ xc₂ Xt₁ Xt₂ f β δ hx1 hx2 hβ hδ h1 h2 h12 hx12 hnd1 hnd2 hN hl hc hf
        ((cnormOn_mono_order (by omega) f).trans hfb)
  have hre :
      EqOn (fun x ↦ (Layer.ARing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f Kdeg x).re
      - (Layer.ARing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f Kdeg x).re)
      (fun x ↦ ∑ k ∈ Finset.range (Kdeg + 1),
        ((Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f k x).re
        - (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k x).re)) (ball (0 :
          R2) r₀) := fun x _ ↦ by
    simp only [Layer.ARing, Complex.re_sum, Finset.sum_sub_distrib]
  have him :
      EqOn (fun x ↦ (Layer.ARing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f Kdeg x).im
      - (Layer.ARing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f Kdeg x).im)
      (fun x ↦ ∑ k ∈ Finset.range (Kdeg + 1),
        ((Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f k x).im
        - (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k x).im)) (ball (0 :
          R2) r₀) := fun x _ ↦ by
    simp only [Layer.ARing, Complex.im_sum, Finset.sum_sub_distrib]
  have hmul : (∑ k ∈ Finset.range (Kdeg + 1), Lk k m) * β * δ = ∑ k ∈ Finset.range (Kdeg + 1),
      Lk k m * β * δ := by
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [cnormOn_congr hS hre m, cnormOn_congr hS him m, hmul]
  exact ⟨cnormOn_sum_le hS _ (fun k x ↦
      (Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f k x).re -
      (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k x).re)
      (fun k _ ↦ (hk1 k).1.sub (hk2 k).1) (fun k ↦ Lk k m * β * δ) (fun k _ ↦ by
        have := hLk0 k m; positivity)
      (fun k hk' ↦ (hk k hk').1),
    cnormOn_sum_le hS _ (fun k x ↦
      (Layer.aRing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) f k x).im -
      (Layer.aRing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) f k x).im)
      (fun k _ ↦ (hk1 k).2.sub (hk2 k).2) (fun k ↦ Lk k m * β * δ) (fun k _ ↦ by
        have := hLk0 k m; positivity)
      (fun k hk' ↦ (hk k hk').2)⟩

/-- The rotated gradient is additive on smooth functions. -/
private theorem reg_vMpres_lip_s_pot_4_aux_perp_sub {S : Set R2} (hS : IsOpen S) {f₁ f₂ : R2 → ℝ}
    (h₁ : ContDiffOn ℝ ∞ f₁ S) (h₂ : ContDiffOn ℝ ∞ f₂ S) (i : Fin 2) :
    EqOn (fun x ↦ (perpGrad f₁ x) i - (perpGrad f₂ x) i) (fun x ↦
      (perpGrad (fun y ↦ f₁ y - f₂ y) x) i) S := by
  intro x hx
  have h0 : ∀ f : R2 → ℝ, (perpGrad f x) 0 = -(pd 1 f x) := fun f ↦ by simp [perpGrad, e]
  have h1 : ∀ f : R2 → ℝ, (perpGrad f x) 1 = pd 0 f x := fun f ↦ by simp [perpGrad, e]
  have hp : ∀ j, pd j (fun y ↦ f₁ y - f₂ y) x = pd j f₁ x - pd j f₂ x :=
    fun j ↦ reg_bgScalars_lip_aux_pd_sub hS h₁ h₂ j hx
  fin_cases i
  · change (perpGrad f₁ x) 0 - (perpGrad f₂ x) 0 = (perpGrad (fun y ↦ f₁ y - f₂ y) x) 0
    rw [h0, h0, h0, hp 1]; ring
  · change (perpGrad f₁ x) 1 - (perpGrad f₂ x) 1 = (perpGrad (fun y ↦ f₁ y - f₂ y) x) 1
    rw [h1, h1, h1, hp 0]

/-- The ring packet velocities change in `C^m` by at most `EX β δ` when the node and the phase jet
move by `δ`. -/
private theorem reg_vMpres_lip_s_pot_4_aux_env_X (g : RingGeom) (r₀ : ℝ)
    (hr₀ : r₀ ≤ g.R₀) (Mdeg : ℕ)
    (N R c : ℝ) (l Kdeg m : ℕ) :
    ∃ EX : ℝ, 0 ≤ EX ∧
    ∀ (xc₁ xc₂ : R2) (Xt₁ Xt₂ : Analysis.Poly Mdeg) (gf : R2 → ℝ) (β δ : ℝ), g.NodeOK xc₁ →
    g.NodeOK xc₂ → 0 ≤ β → 0 ≤ δ →
      ‖Xt₁‖ ≤ R → ‖Xt₂‖ ≤ R → ‖Xt₁ - Xt₂‖ ≤ δ → ‖xc₁ - xc₂‖ ≤ δ →
      (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt₁) x) →
      (∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt₂) x) → N ≠ 0 → l ≠ 0 → 0 < c →
      ContDiffOn ℝ ∞ gf (ball (0 : R2) r₀) →
      Analysis.cnormOn (ball (0 : R2) r₀) (m + 1 + 2 * Kdeg) gf ≤
        ENNReal.ofReal β →
      ∀ i : Fin 2,
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        (Layer.vSRing g xc₁ N l (Analysis.Poly.eval Xt₁) gf Kdeg x) i
          - (Layer.vSRing g xc₂ N l (Analysis.Poly.eval Xt₂) gf Kdeg x) i) ≤
            ENNReal.ofReal (EX * β * δ) ∧
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        (Layer.vCRing g xc₁ N l (Analysis.Poly.eval Xt₁) gf Kdeg x) i
          - (Layer.vCRing g xc₂ N l (Analysis.Poly.eval Xt₂) gf Kdeg x) i) ≤
            ENNReal.ofReal (EX * β * δ) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  obtain ⟨A0, hA00, hA0⟩ := reg_vMpres_size_s_unq_3_aux_ARing g r₀ hr₀ Mdeg N R c l Kdeg m
  obtain ⟨A1, hA10, hA1⟩ := reg_vMpres_size_s_unq_3_aux_ARing g r₀ hr₀ Mdeg N R c l Kdeg (m + 1)
  obtain ⟨LK0, hLK00, hLK0⟩ := reg_vMpres_lip_s_pot_4_aux_ARing_X g r₀ hr₀ Mdeg N R c l Kdeg m
  obtain ⟨LK1, hLK10, hLK1⟩ := reg_vMpres_lip_s_pot_4_aux_ARing_X g r₀ hr₀ Mdeg N R c l Kdeg (m + 1)
  obtain ⟨Wb, Bw, hWb0, hBw0, hW⟩ := reg_vMpres_size_s_unq_3_aux_W g r₀ hr₀ m
  obtain ⟨Lw, hLw0, hLw⟩ := reg_vMpres_lip_s_pot_4_aux_W_sub g r₀ hr₀ m
  obtain ⟨CX, hCX0, hCX⟩ := Evolution.cnormOn_polyEval_le Mdeg (m + 1) r₀
  refine ⟨2 ^ m * (2 ^ m * Lw * (|N * (l : ℝ)| * A0)) * (CX * |R|) +
      2 ^ m * (2 ^ m * Bw * (|N * (l : ℝ)| * LK0)) * (CX * |R|)
      + 2 ^ m * (2 ^ m * Bw * (|N * (l : ℝ)| * A0)) * CX + 2 ^ m * Lw * A1 +
        2 ^ m * Bw * LK1, by positivity,
    fun xc₁ xc₂ Xt₁ Xt₂ gf β δ hx1 hx2 hβ hδ h1 h2 h12 hx12 hnd1 hnd2 hN hl hc hg hgb i ↦ ?_⟩
  have hR1 : ‖Xt₁‖ ≤ |R| := h1.trans (le_abs_self R)
  have hgb0 : Analysis.cnormOn (ball (0 : R2) r₀) (m + 2 * Kdeg) gf ≤ ENNReal.ofReal β :=
    (cnormOn_mono_order (by omega) gf).trans hgb
  obtain ⟨⟨sR1, bR1⟩, ⟨sI1, bI1⟩⟩ := hA0 xc₁ Xt₁ gf β hx1 hβ h1 hnd1 hN hl hc hg hgb0
  obtain ⟨⟨sR2, bR2⟩, ⟨sI2, bI2⟩⟩ := hA0 xc₂ Xt₂ gf β hx2 hβ h2 hnd2 hN hl hc hg hgb0
  obtain ⟨⟨sR1', bR1'⟩, ⟨sI1', bI1'⟩⟩ := hA1 xc₁ Xt₁ gf β hx1 hβ h1 hnd1 hN hl hc hg hgb
  obtain ⟨⟨sR2', bR2'⟩, ⟨sI2', bI2'⟩⟩ := hA1 xc₂ Xt₂ gf β hx2 hβ h2 hnd2 hN hl hc hg hgb
  obtain ⟨dR0, dI0⟩ := hLK0 xc₁ xc₂ Xt₁ Xt₂ gf β δ hx1 hx2 hβ hδ h1 h2 h12 hx12 hnd1 hnd2
      hN hl hc hg hgb0
  obtain ⟨dR1, dI1⟩ := hLK1 xc₁ xc₂ Xt₁ Xt₂ gf β δ hx1 hx2 hβ hδ h1 h2 h12 hx12 hnd1 hnd2
      hN hl hc hg hgb
  obtain ⟨-, -, -, hw1s, -⟩ := hW xc₁ hx1
  obtain ⟨-, -, -, hw2s, hw2b⟩ := hW xc₂ hx2
  obtain ⟨-, hwd⟩ := hLw xc₁ xc₂ δ hx1 hx2 hδ hx12
  have hwds : ContDiffOn ℝ ∞ (fun x ↦ (g.radN xc₁ x)⁻¹ - (g.radN xc₂ x)⁻¹) (ball (0 : R2) r₀) :=
    hw1s.sub hw2s
  have hX1s : ContDiffOn ℝ ∞ (Analysis.Poly.eval Xt₁) (ball (0 : R2) r₀) :=
    (Analysis.D3_2_equiv_aux2 Xt₁).contDiffOn
  have hX2s : ContDiffOn ℝ ∞ (Analysis.Poly.eval Xt₂) (ball (0 : R2) r₀) :=
    (Analysis.D3_2_equiv_aux2 Xt₂).contDiffOn
  have hX1b : Analysis.cnormOn (ball (0 : R2) r₀) (m + 1) (Analysis.Poly.eval Xt₁) ≤
      ENNReal.ofReal (CX * |R|) :=
    (hCX Xt₁).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hR1 hCX0))
  have hXds : ContDiffOn ℝ ∞ (fun y ↦ Analysis.Poly.eval Xt₁ y - Analysis.Poly.eval Xt₂ y)
      (ball (0 : R2) r₀) := hX1s.sub hX2s
  have hXdb : Analysis.cnormOn (ball (0 : R2) r₀) (m + 1) (fun y ↦
      Analysis.Poly.eval Xt₁ y - Analysis.Poly.eval Xt₂ y) ≤
      ENNReal.ofReal (CX * δ) := by
    have heq : (fun y ↦ Analysis.Poly.eval Xt₁ y - Analysis.Poly.eval Xt₂ y) =
        Analysis.Poly.eval (Xt₁ - Xt₂) := by
      funext y; rw [Evolution.polyEval_sub]
    rw [heq]
    exact (hCX _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h12 hCX0))
  obtain ⟨hq1s, hq1b⟩ := reg_vMpres_size_s_unq_3_aux_perp hS hX1s hX1b i
  obtain ⟨hq2s, -⟩ := reg_vMpres_size_s_unq_3_aux_perp hS hX2s
    ((hCX Xt₂).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (h2.trans (le_abs_self R)) hCX0))) i
  obtain ⟨hqds, hqdb⟩ := reg_vMpres_size_s_unq_3_aux_perp hS hXds hXdb i
  have hqd : EqOn (fun x ↦ (perpGrad (Analysis.Poly.eval Xt₁) x) i -
      (perpGrad (Analysis.Poly.eval Xt₂) x) i)
      (fun x ↦ (perpGrad (fun y ↦ Analysis.Poly.eval Xt₁ y - Analysis.Poly.eval Xt₂ y) x) i)
        (ball (0 : R2) r₀) :=
    reg_vMpres_lip_s_pot_4_aux_perp_sub hS hX1s hX2s i
  obtain ⟨hPI1s, hPI1b⟩ := reg_vMpres_size_s_unq_3_aux_perp hS sI1' bI1' i
  obtain ⟨hPI2s, -⟩ := reg_vMpres_size_s_unq_3_aux_perp hS sI2' bI2' i
  obtain ⟨hPR1s, hPR1b⟩ := reg_vMpres_size_s_unq_3_aux_perp hS sR1' bR1' i
  obtain ⟨hPR2s, -⟩ := reg_vMpres_size_s_unq_3_aux_perp hS sR2' bR2' i
  have dI1' : Analysis.cnormOn (ball (0 : R2) r₀) (m + 1) (fun x ↦
      (Layer.ARing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) gf Kdeg x).im -
      (Layer.ARing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) gf Kdeg x).im) ≤
      ENNReal.ofReal (LK1 * β * δ) := dI1
  have dR1' : Analysis.cnormOn (ball (0 : R2) r₀) (m + 1) (fun x ↦
      (Layer.ARing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) gf Kdeg x).re -
      (Layer.ARing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) gf Kdeg x).re) ≤
      ENNReal.ofReal (LK1 * β * δ) := dR1
  obtain ⟨hPIds, hPIdb⟩ := reg_vMpres_size_s_unq_3_aux_perp hS
      (sI1'.sub sI2') dI1' i
  obtain ⟨hPRds, hPRdb⟩ := reg_vMpres_size_s_unq_3_aux_perp hS
      (sR1'.sub sR2') dR1' i
  have hPId : EqOn (fun x ↦
      (perpGrad (fun y ↦
        (Layer.ARing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) gf Kdeg y).im)
        x) i -
      (perpGrad (fun y ↦
        (Layer.ARing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) gf Kdeg y).im) x) i)
      (fun x ↦
        (perpGrad (fun y ↦
          (Layer.ARing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) gf Kdeg y).im
          - (Layer.ARing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) gf Kdeg y).im) x) i)
        (ball (0 : R2) r₀) :=
    reg_vMpres_lip_s_pot_4_aux_perp_sub hS sI1' sI2' i
  have hPRd : EqOn (fun x ↦
      (perpGrad (fun y ↦
        (Layer.ARing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) gf Kdeg y).re)
        x) i -
      (perpGrad (fun y ↦
        (Layer.ARing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) gf Kdeg y).re) x) i)
      (fun x ↦
        (perpGrad (fun y ↦
          (Layer.ARing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) gf Kdeg y).re
          - (Layer.ARing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) gf Kdeg y).re) x) i)
        (ball (0 : R2) r₀) :=
    reg_vMpres_lip_s_pot_4_aux_perp_sub hS sR1' sR2' i
  have hφ1 : Layer.phiL l (Analysis.Poly.eval Xt₁) =
      (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) := rfl
  have hφ2 : Layer.phiL l (Analysis.Poly.eval Xt₂) =
      (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) := rfl
  have key : ∀ (u₁ u₂ P₁ P₂ Pd : R2 → ℝ),
      ContDiffOn ℝ ∞ u₁ (ball (0 : R2) r₀) → ContDiffOn ℝ ∞ u₂ (ball (0 : R2) r₀) →
      ContDiffOn ℝ ∞ P₁ (ball (0 : R2) r₀) → ContDiffOn ℝ ∞ Pd (ball (0 : R2) r₀) →
      Analysis.cnormOn (ball (0 : R2) r₀) m u₁ ≤ ENNReal.ofReal (A0 * β) →
      Analysis.cnormOn (ball (0 : R2) r₀) m u₂ ≤ ENNReal.ofReal (A0 * β) →
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦ u₁ x - u₂ x) ≤ ENNReal.ofReal (LK0 * β * δ) →
      Analysis.cnormOn (ball (0 : R2) r₀) m P₁ ≤ ENNReal.ofReal (A1 * β) →
      Analysis.cnormOn (ball (0 : R2) r₀) m Pd ≤ ENNReal.ofReal (LK1 * β * δ) →
      EqOn (fun x ↦ P₁ x - P₂ x) Pd (ball (0 : R2) r₀) →
      Analysis.cnormOn (ball (0 : R2) r₀) m (fun x ↦
        ((g.radN xc₁ x)⁻¹ * (N * (l : ℝ) * u₁ x) * (perpGrad (Analysis.Poly.eval Xt₁) x) i +
          (g.radN xc₁ x)⁻¹ * P₁ x)
        - ((g.radN xc₂ x)⁻¹ * (N * (l : ℝ) * u₂ x) * (perpGrad (Analysis.Poly.eval Xt₂) x) i +
          (g.radN xc₂ x)⁻¹ * P₂ x)) ≤
        ENNReal.ofReal ((2 ^ m * (2 ^ m * Lw * (|N * (l : ℝ)| * A0)) * (CX * |R|)
          + 2 ^ m * (2 ^ m * Bw * (|N * (l : ℝ)| * LK0)) * (CX * |R|)
          + 2 ^ m * (2 ^ m * Bw * (|N * (l : ℝ)| * A0)) * CX + 2 ^ m * Lw * A1 +
            2 ^ m * Bw * LK1) * β * δ) := by
    intro u₁ u₂ P₁ P₂ Pd hu1 hu2 hP1 hPd bu1 bu2 bud bP1 bPd hPeq
    have heq : EqOn (fun x ↦
        ((g.radN xc₁ x)⁻¹ * (N * (l : ℝ) * u₁ x) * (perpGrad (Analysis.Poly.eval Xt₁) x) i +
          (g.radN xc₁ x)⁻¹ * P₁ x)
        - ((g.radN xc₂ x)⁻¹ * (N * (l : ℝ) * u₂ x) * (perpGrad (Analysis.Poly.eval Xt₂) x) i +
          (g.radN xc₂ x)⁻¹ * P₂ x))
        (fun x ↦ ((g.radN xc₁ x)⁻¹ - (g.radN xc₂ x)⁻¹) * (N * (l : ℝ) * u₁ x) *
          (perpGrad (Analysis.Poly.eval Xt₁) x) i
          + (g.radN xc₂ x)⁻¹ * (N * (l : ℝ) * (u₁ x - u₂ x)) *
            (perpGrad (Analysis.Poly.eval Xt₁) x) i
          + (g.radN xc₂ x)⁻¹ * (N * (l : ℝ) * u₂ x) *
            (perpGrad (fun y ↦ Analysis.Poly.eval Xt₁ y - Analysis.Poly.eval Xt₂ y) x) i
          + ((g.radN xc₁ x)⁻¹ - (g.radN xc₂ x)⁻¹) * P₁ x +
            (g.radN xc₂ x)⁻¹ * Pd x) (ball (0 : R2) r₀) := by
      intro x hx
      have Q : (perpGrad (fun y ↦ Analysis.Poly.eval Xt₁ y - Analysis.Poly.eval Xt₂ y) x) i =
          _ := (hqd hx).symm
      have P : Pd x = _ := (hPeq hx).symm
      simp only [Q, P]; ring
    rw [cnormOn_congr hS heq m]
    have c1 := cnormOn_const_mul_le (N * (l : ℝ)) bu1
    have c2 := cnormOn_const_mul_le (N * (l : ℝ)) bud
    have c3 := cnormOn_const_mul_le (N * (l : ℝ)) bu2
    have s1 : ContDiffOn ℝ ∞ (fun x ↦ N * (l : ℝ) * u₁ x) (ball (0 : R2) r₀) :=
      contDiffOn_const.mul hu1
    have s2 : ContDiffOn ℝ ∞ (fun x ↦ N * (l : ℝ) * (u₁ x - u₂ x)) (ball (0 : R2) r₀) :=
      contDiffOn_const.mul (hu1.sub hu2)
    have s3 : ContDiffOn ℝ ∞ (fun x ↦ N * (l : ℝ) * u₂ x) (ball (0 : R2) r₀) :=
      contDiffOn_const.mul hu2
    have t1 := cnormOn_mul_le hS (hwds.mul s1) hq1s (by positivity) (by positivity)
      (cnormOn_mul_le hS hwds s1 (by positivity) (by positivity) hwd c1) hq1b
    have t2 := cnormOn_mul_le hS (hw2s.mul s2) hq1s (by positivity) (by positivity)
      (cnormOn_mul_le hS hw2s s2 hBw0 (by positivity) hw2b c2) hq1b
    have t3 := cnormOn_mul_le hS (hw2s.mul s3) hqds (by positivity) (by positivity)
      (cnormOn_mul_le hS hw2s s3 hBw0 (by positivity) hw2b c3) hqdb
    have t4 := cnormOn_mul_le hS hwds hP1 (by positivity) (by positivity) hwd bP1
    have t5 := cnormOn_mul_le hS hw2s hPd hBw0 (by positivity) hw2b bPd
    have s12 := cnormOn_add_le hS ((hwds.mul s1).mul hq1s) ((hw2s.mul s2).mul hq1s) (by positivity)
        (by positivity) t1 t2
    have s123 := cnormOn_add_le hS (((hwds.mul s1).mul hq1s).add ((hw2s.mul s2).mul hq1s))
        ((hw2s.mul s3).mul hqds)
      (by positivity) (by positivity) s12 t3
    have s1234 :=
      cnormOn_add_le hS ((((hwds.mul s1).mul hq1s).add ((hw2s.mul s2).mul hq1s)).add
          ((hw2s.mul s3).mul hqds))
      (hwds.mul hP1) (by positivity) (by positivity) s123 t4
    refine (cnormOn_add_le hS
        (((((hwds.mul s1).mul hq1s).add ((hw2s.mul s2).mul hq1s)).add ((hw2s.mul s3).mul hqds)).add
      (hwds.mul hP1)) (hw2s.mul hPd) (by positivity) (by positivity) s1234 t5).trans
        (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    ring
  constructor
  · have eS : EqOn (fun x ↦ (Layer.vSRing g xc₁ N l (Analysis.Poly.eval Xt₁) gf Kdeg x) i
        - (Layer.vSRing g xc₂ N l (Analysis.Poly.eval Xt₂) gf Kdeg x) i)
        (fun x ↦
          ((g.radN xc₁ x)⁻¹ * (N * (l : ℝ) *
            (Layer.ARing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) gf Kdeg x).re) *
          (perpGrad (Analysis.Poly.eval Xt₁) x) i
            + (g.radN xc₁ x)⁻¹ * (perpGrad (fun y ↦
              (Layer.ARing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) gf Kdeg y).im) x) i)
          - ((g.radN xc₂ x)⁻¹ * (N * (l : ℝ) *
            (Layer.ARing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) gf Kdeg x).re) *
            (perpGrad (Analysis.Poly.eval Xt₂) x) i
            + (g.radN xc₂ x)⁻¹ * (perpGrad (fun y ↦
              (Layer.ARing g xc₂ N (fun y ↦
                (l : ℝ) * Analysis.Poly.eval Xt₂ y) gf Kdeg y).im) x) i))
              (ball (0 : R2) r₀) := fun x _ ↦ by
      rfl
    rw [cnormOn_congr hS eS m]
    exact key _ _ _ _ _ sR1 sR2 hPI1s hPIds bR1 bR2 dR0 hPI1b hPIdb hPId
  · obtain ⟨hnQ1s, hnQ1b⟩ := reg_uFrPres_size_aux_neg ⟨hPR1s, hPR1b⟩
    obtain ⟨hnQds, hnQdb⟩ := reg_uFrPres_size_aux_neg ⟨hPRds, hPRdb⟩
    have hnQeq : EqOn (fun x ↦
        -((perpGrad (fun y ↦
          (Layer.ARing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) gf Kdeg y).re) x) i) -
        -((perpGrad (fun y ↦
          (Layer.ARing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) gf Kdeg y).re) x) i))
        (fun x ↦
          -((perpGrad (fun y ↦
            (Layer.ARing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) gf Kdeg y).re -
            (Layer.ARing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) gf Kdeg y).re) x) i))
          (ball (0 : R2) r₀) := fun x hx ↦ by
      have := hPRd hx
      simp only at this ⊢
      rw [← this]; ring
    have eC : EqOn (fun x ↦ (Layer.vCRing g xc₁ N l (Analysis.Poly.eval Xt₁) gf Kdeg x) i
        - (Layer.vCRing g xc₂ N l (Analysis.Poly.eval Xt₂) gf Kdeg x) i)
        (fun x ↦
          ((g.radN xc₁ x)⁻¹ * (N * (l : ℝ) *
            (Layer.ARing g xc₁ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₁ y) gf Kdeg x).im) *
          (perpGrad (Analysis.Poly.eval Xt₁) x) i
            + (g.radN xc₁ x)⁻¹ *
              (-((perpGrad (fun y ↦
                (Layer.ARing g xc₁ N (fun y ↦
                  (l : ℝ) * Analysis.Poly.eval Xt₁ y) gf Kdeg y).re) x) i)))
          - ((g.radN xc₂ x)⁻¹ * (N * (l : ℝ) *
            (Layer.ARing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) gf Kdeg x).im) *
            (perpGrad (Analysis.Poly.eval Xt₂) x) i
            + (g.radN xc₂ x)⁻¹ *
              (-((perpGrad (fun y ↦
                (Layer.ARing g xc₂ N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt₂ y) gf Kdeg y).re)
                  x) i))))
              (ball (0 : R2) r₀) := fun x _ ↦ by
      simp only [Layer.vCRing, Layer.vParCRing, Layer.vPerpCRing, PiLp.add_apply,
          PiLp.smul_apply,
          PiLp.neg_apply, smul_eq_mul,
        hφ1, hφ2]
      ring
    rw [cnormOn_congr hS eC m]
    exact key _ _ _ _ _ sI1 sI2 hnQ1s hnQds bI1 bI2 dI0 hnQ1b hnQdb hnQeq

/-- Functions that agree on an open set have the same rotated gradient there. -/
private theorem reg_vMpres_lip_s_pot_4_aux_perp_congr {S : Set R2} (hS : IsOpen S) {f₁ f₂ : R2 → ℝ}
    (h : EqOn f₁ f₂ S) (i : Fin 2) :
    EqOn (fun x ↦ (perpGrad f₁ x) i) (fun x ↦ (perpGrad f₂ x) i) S := by
  intro x hx
  have h0 : ∀ f : R2 → ℝ, (perpGrad f x) 0 = -(pd 1 f x) := fun f ↦ by simp [perpGrad, e]
  have h1 : ∀ f : R2 → ℝ, (perpGrad f x) 1 = pd 0 f x := fun f ↦ by simp [perpGrad, e]
  have hp := fun j ↦ Evolution.reg_uMpres_size_aux_pd_congr hS h hx j
  fin_cases i
  · change (perpGrad f₁ x) 0 = (perpGrad f₂ x) 0
    rw [h0, h0, hp 1]
  · change (perpGrad f₁ x) 1 = (perpGrad f₂ x) 1
    rw [h1, h1, hp 0]

/-- The ring packet velocities are linear in the coefficient. -/
private theorem reg_vMpres_lip_s_pot_4_aux_env_lin (g : RingGeom) {Mdeg : ℕ} {N c r₀ : ℝ} {l : ℕ}
    {Xt : Analysis.Poly Mdeg}
    {xc : R2} {f₁ f₂ : R2 → ℝ} (hxc : g.NodeOK xc) (hr₀ : r₀ ≤ g.R₀)
    (hnd : ∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval Xt) x) (hN : N ≠ 0)
    (hl : l ≠ 0) (hc : 0 < c)
    (hf₁ : ContDiffOn ℝ ∞ f₁ (ball (0 : R2) r₀)) (hf₂ : ContDiffOn ℝ ∞ f₂ (ball (0 : R2) r₀))
    (Kdeg : ℕ) (i : Fin 2) :
    EqOn (fun x ↦ (Layer.vSRing g xc N l (Analysis.Poly.eval Xt) (fun y ↦ f₁ y - f₂ y) Kdeg x) i)
      (fun x ↦ (Layer.vSRing g xc N l (Analysis.Poly.eval Xt) f₁ Kdeg x) i -
        (Layer.vSRing g xc N l (Analysis.Poly.eval Xt) f₂ Kdeg x) i)
      (ball (0 : R2) r₀) ∧
    EqOn (fun x ↦ (Layer.vCRing g xc N l (Analysis.Poly.eval Xt) (fun y ↦ f₁ y - f₂ y) Kdeg x) i)
      (fun x ↦ (Layer.vCRing g xc N l (Analysis.Poly.eval Xt) f₁ Kdeg x) i -
        (Layer.vCRing g xc N l (Analysis.Poly.eval Xt) f₂ Kdeg x) i)
      (ball (0 : R2) r₀) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  obtain ⟨-, hA⟩ := reg_vMpres_lip_s_pot_4_aux_aRing_lin g hxc hr₀ hnd hN hl hc hf₁ hf₂
  obtain ⟨-, hK1⟩ := reg_vMpres_lip_s_pot_4_aux_aRing_smooth g hxc hr₀ hnd hN hl hc hf₁
  obtain ⟨-, hK2⟩ := reg_vMpres_lip_s_pot_4_aux_aRing_smooth g hxc hr₀ hnd hN hl hc hf₂
  obtain ⟨s1r, s1i⟩ := hK1 Kdeg
  obtain ⟨s2r, s2i⟩ := hK2 Kdeg
  have hAK := hA Kdeg
  have hre :
      EqOn (fun y ↦
        (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y)
          (fun y ↦ f₁ y - f₂ y) Kdeg y).re)
      (fun y ↦ (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) f₁ Kdeg y).re -
        (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) f₂ Kdeg y).re)
      (ball (0 : R2) r₀) := fun y hy ↦ by simp only [hAK hy, Complex.sub_re]
  have him :
      EqOn (fun y ↦
        (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y)
          (fun y ↦ f₁ y - f₂ y) Kdeg y).im)
      (fun y ↦ (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) f₁ Kdeg y).im -
        (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y) f₂ Kdeg y).im)
      (ball (0 : R2) r₀) := fun y hy ↦ by simp only [hAK hy, Complex.sub_im]
  have pI := fun x (hx : x ∈ ball (0 : R2) r₀) ↦
    (reg_vMpres_lip_s_pot_4_aux_perp_congr hS him i hx).trans
      ((reg_vMpres_lip_s_pot_4_aux_perp_sub hS s1i s2i i hx).symm)
  have pR := fun x (hx : x ∈ ball (0 : R2) r₀) ↦
    (reg_vMpres_lip_s_pot_4_aux_perp_congr hS hre i hx).trans
      ((reg_vMpres_lip_s_pot_4_aux_perp_sub hS s1r s2r i hx).symm)
  have hφ : Layer.phiL l (Analysis.Poly.eval Xt) = fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y := rfl
  constructor
  · intro x hx
    have e1 :
        (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y)
          (fun y ↦ f₁ y - f₂ y) Kdeg x).re =
        _ := hre hx
    have e2 := pI x hx
    simp only at e2
    simp only [Layer.vSRing, Layer.vParSRing, Layer.vPerpSRing, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, hφ, e1, e2]
    ring
  · intro x hx
    have e1 :
        (Layer.ARing g xc N (fun y ↦ (l : ℝ) * Analysis.Poly.eval Xt y)
          (fun y ↦ f₁ y - f₂ y) Kdeg x).im =
        _ := him hx
    have e2 := pR x hx
    simp only at e2
    simp only [Layer.vCRing, Layer.vParCRing, Layer.vPerpCRing, PiLp.add_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul, hφ,
      e1, e2]
    ring

/-- Lipschitz bound for the ring approximate velocity under `δ`-close data and presentations. -/
theorem reg_vMpres_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ) (l n : ℕ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegDataR Pr p κc B₁ D₁ τ R γ c r₀ → RegDataR Pr p κc B₂ D₂ τ R γ c r₀ →
      ∀ (δ : ℝ), 0 ≤ δ → DataCloseR B₁ B₂ D₁ D₂ τ δ →
      ∀ (P₁ P₂ : Analysis.Pres) (β' βd : ℝ), 0 ≤ β' → 0 ≤ βd →
      Evolution.PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) P₁ →
      Evolution.PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) P₂ →
      Evolution.PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) β' P₁ →
      Evolution.PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) β' P₂ →
      Evolution.PresDiff (Icc B₁.tIn τ) (n + 2 * p.M + 1) βd P₁ P₂ →
      ∀ (m s : Fin 2), ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n (fun x ↦ (Layer.vMpres g B₁.xc p.M D₁.X N P₁ m).g l s t x -
          (Layer.vMpres g B₂.xc p.M D₂.X N P₂ m).g l s t x) ≤
          ENNReal.ofReal (Lc * (βd + β' * δ)) := by
  have hS : IsOpen (ball (0 : R2) r₀) := isOpen_ball
  by_cases hr₀ : r₀ ≤ g.R₀
  swap
  · exact ⟨0, le_rfl, fun B₁ B₂ D₁ D₂ τ _ _ _ h₁ ↦ absurd h₁.r₀_le hr₀⟩
  obtain ⟨E, hE0, hE⟩ := reg_vMpres_size_s_unq_3_aux_env g r₀ hr₀ p.M N R c l p.M n
  obtain ⟨EX, hEX0, hEX⟩ := reg_vMpres_lip_s_pot_4_aux_env_X g r₀ hr₀ p.M N R c l p.M n
  refine ⟨(E + E) + (EX + EX), by positivity,
      fun B₁ B₂ D₁ D₂ τ _ htIn _ h₁ h₂ δ hδ hclose P₁ P₂ β' βd hβ' hβd
    hP₁ hP₂ hs₁ hs₂ hd m s t ht ↦ ?_⟩
  have ht2 : t ∈ Icc B₂.tIn τ := by rw [← htIn]; exact ht
  have hρr : γ * p.ell < r₀ := h₁.planar.radii
  have hsub1 : Evolution.Raw.seedSupp Pr p B₁.toBackground D₁ t ⊆ closedBall (0 : R2) (γ * p.ell) :=
    Evolution.seedSupp_subset h₁.planar t ht
  have hsub2 : Evolution.Raw.seedSupp Pr p B₂.toBackground D₂ t ⊆ closedBall (0 : R2) (γ * p.ell) :=
    Evolution.seedSupp_subset h₂.planar t ht2
  have hvan : ∀ (B : BgR g) (D : Evolution.KinData p.M) (P : Analysis.Pres),
      (∀ q, tsupport (P.g l q t) ⊆ closedBall (0 : R2) (γ * p.ell)) →
      ∀ x : R2, γ * p.ell < ‖x‖ → (Layer.vMpres g B.xc p.M D.X N P m).g l s t x = 0 := by
    intro B D P hsupp x hx
    have hUo : IsOpen (closedBall (0 : R2) (γ * p.ell))ᶜ := isClosed_closedBall.isOpen_compl
    refine reg_vMpres_size_s_unq_3_aux_out_zero g B.xc p.M D.X N P m l s t hUo
        (fun q k y hy ↦ ?_) x ?_
    · exact reg_vMpres_pkg_s_cyl_7_aux_aRing_zero g (B.xc t) N _ _ hUo
        (fun z hz ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hsupp q h')) k y hy
    · rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; exact hx
  have hvan1 := hvan B₁ D₁ P₁ (fun q ↦ (hP₁.supp l q t ht).trans hsub1)
  have hvan2 := hvan B₂ D₂ P₂ (fun q ↦ (hP₂.supp l q t ht).trans hsub2)
  have hvan12 : ∀ x : R2, γ * p.ell < ‖x‖ →
      (Layer.vMpres g B₁.xc p.M D₁.X N P₁ m).g l s t x -
        (Layer.vMpres g B₂.xc p.M D₂.X N P₂ m).g l s t
        x = 0 := fun x hx ↦ by
    grind
  rw [Evolution.cnorm_eq_cnormOn_ball_of_vanish hρr hvan12 n]
  by_cases hNl : N = 0 ∨ l = 0
  · have hzero : ∀ (B : BgR g) (D : Evolution.KinData p.M) (P : Analysis.Pres) (x : R2),
        (Layer.vMpres g B.xc p.M D.X N P m).g l s t x = 0 := by
      intro B D P x
      have hden : ∀ x, N ^ 2 * Layer.gradSq (Layer.phiL l (D.X t)) x = 0 := by
        intro x
        rcases hNl with hN | hl
        · simp [hN]
        · subst hl
          have : Layer.phiL 0 (D.X t) = fun _ ↦ 0 := by funext y; simp [Layer.phiL]
          rw [this]
          simp [Layer.gradSq, pd]
      exact reg_vMpres_size_s_unq_3_aux_out_zero g B.xc p.M D.X N P m l s t isOpen_univ
        (fun q k y _ ↦ reg_vMpres_pkg_s_cyl_7_aux_aRing_deg g (B.xc t) N _ _ hden k y) x
          (mem_univ x)
    have heq : (fun x ↦ (Layer.vMpres g B₁.xc p.M D₁.X N P₁ m).g l s t x -
        (Layer.vMpres g B₂.xc p.M D₂.X N P₂ m).g l s t x) =
        fun _ ↦ 0 := by grind
    rw [heq]
    refine (cnormOn_const_le _ n 0).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [abs_zero]; positivity
  · obtain ⟨hN, hl⟩ := not_or.1 hNl
    have hXt1 : ‖D₁.Xt t‖ ≤ R := h₁.planar.Xt_bd t ht
    have hXt2 : ‖D₂.Xt t‖ ≤ R := h₂.planar.Xt_bd t ht2
    have hnd1 : ∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval (D₁.Xt t)) x :=
      fun x hx ↦ h₁.planar.nondeg t ht x hx
    have hnd2 : ∀ x ∈ ball (0 : R2) r₀, c ≤ gradSq (Analysis.Poly.eval (D₂.Xt t)) x :=
      fun x hx ↦ h₂.planar.nondeg t ht2 x hx
    have hc : 0 < c := h₁.planar.c_pos
    have h12 : ‖D₁.Xt t - D₂.Xt t‖ ≤ δ := hclose.planar.Xt t ht
    have hx12 : ‖B₁.xc t - B₂.xc t‖ ≤ δ := hclose.xc t ht
    have hxc1 : g.NodeOK (B₁.xc t) := h₁.node_ok t ht
    have hxc2 : g.NodeOK (B₂.xc t) := h₂.node_ok t ht2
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
    have hA : ∀ q : Fin 2,
        (ContDiffOn ℝ ∞ (fun x ↦
          (Layer.vSRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (fun y ↦
          P₁.g l q t y - P₂.g l q t y) p.M x) m) (ball (0 : R2) r₀) ∧
          Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
            (Layer.vSRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (fun y ↦
              P₁.g l q t y - P₂.g l q t y) p.M x) m) ≤
            ENNReal.ofReal (E * βd)) ∧
        (ContDiffOn ℝ ∞ (fun x ↦
          (Layer.vCRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (fun y ↦
          P₁.g l q t y - P₂.g l q t y) p.M x) m) (ball (0 : R2) r₀) ∧
          Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
            (Layer.vCRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (fun y ↦
              P₁.g l q t y - P₂.g l q t y) p.M x) m) ≤
            ENNReal.ofReal (E * βd)) := fun q ↦
      hE (B₁.xc t) (D₁.Xt t) (fun y ↦ P₁.g l q t y - P₂.g l q t y) βd hxc1 hβd hXt1 hnd1 hN hl hc
        (hg12 q) (hbd q) m
    obtain ⟨hsmA, bA⟩ := Evolution.reg_uMpres_lip_aux_out_pair hS (by positivity)
      (fun q x ↦ (Layer.vSRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (fun y ↦
        P₁.g l q t y - P₂.g l q t y) p.M x) m)
      (fun q x ↦ (Layer.vCRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (fun y ↦
        P₁.g l q t y - P₂.g l q t y) p.M x) m) hA s
    have hW1 := fun q ↦ hE (B₁.xc t) (D₁.Xt t) (P₂.g l q t) β' hxc1 hβ' hXt1 hnd1 hN hl hc
        (hg2 q) (hb2 q) m
    have hW2 := fun q ↦ hE (B₂.xc t) (D₂.Xt t) (P₂.g l q t) β' hxc2 hβ' hXt2 hnd2 hN hl hc
        (hg2 q) (hb2 q) m
    have hWd := fun q ↦ hEX (B₁.xc t) (B₂.xc t) (D₁.Xt t) (D₂.Xt t) (P₂.g l q t) β' δ hxc1 hxc2 hβ'
        hδ hXt1 hXt2 h12 hx12
      hnd1 hnd2 hN hl hc (hg2 q) (hb2 q) m
    have hB : ∀ q : Fin 2,
        (ContDiffOn ℝ ∞ (fun x ↦
          (Layer.vSRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (P₂.g l q t) p.M x) m -
          (Layer.vSRing g (B₂.xc t) N l (Analysis.Poly.eval (D₂.Xt t)) (P₂.g l q t) p.M x) m)
          (ball (0 : R2) r₀) ∧
          Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
            (Layer.vSRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (P₂.g l q t) p.M x) m -
            (Layer.vSRing g (B₂.xc t) N l (Analysis.Poly.eval (D₂.Xt t)) (P₂.g l q t) p.M x) m) ≤
            ENNReal.ofReal (EX * β' * δ)) ∧
        (ContDiffOn ℝ ∞ (fun x ↦
          (Layer.vCRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (P₂.g l q t) p.M x) m -
          (Layer.vCRing g (B₂.xc t) N l (Analysis.Poly.eval (D₂.Xt t)) (P₂.g l q t) p.M x) m)
          (ball (0 : R2) r₀) ∧
          Analysis.cnormOn (ball (0 : R2) r₀) n (fun x ↦
            (Layer.vCRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (P₂.g l q t) p.M x) m -
            (Layer.vCRing g (B₂.xc t) N l (Analysis.Poly.eval (D₂.Xt t)) (P₂.g l q t) p.M x) m) ≤
            ENNReal.ofReal (EX * β' * δ)) := fun q ↦
      ⟨⟨(hW1 q).1.1.sub (hW2 q).1.1, (hWd q).1⟩, ⟨(hW1 q).2.1.sub (hW2 q).2.1, (hWd q).2⟩⟩
    obtain ⟨hsmB, bB⟩ := Evolution.reg_uMpres_lip_aux_out_pair hS (by positivity)
      (fun q x ↦
        (Layer.vSRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (P₂.g l q t) p.M x) m -
        (Layer.vSRing g (B₂.xc t) N l (Analysis.Poly.eval (D₂.Xt t)) (P₂.g l q t) p.M x) m)
      (fun q x ↦
        (Layer.vCRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (P₂.g l q t) p.M x) m -
        (Layer.vCRing g (B₂.xc t) N l (Analysis.Poly.eval (D₂.Xt t)) (P₂.g l q t) p.M x) m) hB s
    have hlin := fun q ↦ reg_vMpres_lip_s_pot_4_aux_env_lin g hxc1 hr₀ hnd1 hN hl hc
        (hg1 q) (hg2 q) p.M m
    have hsplit : EqOn (fun x ↦ (Layer.vMpres g B₁.xc p.M D₁.X N P₁ m).g l s t x -
        (Layer.vMpres g B₂.xc p.M D₂.X N P₂ m).g l s t x)
        (fun x ↦
          (∑ q : Fin 2, Layer.requad q
            ((Layer.vSRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (fun y ↦
              P₁.g l q t y - P₂.g l q t y) p.M x) m)
            ((Layer.vCRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (fun y ↦
              P₁.g l q t y - P₂.g l q t y) p.M x) m) s)
          + ∑ q : Fin 2, Layer.requad q
            ((Layer.vSRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (P₂.g l q t) p.M x) m -
              (Layer.vSRing g (B₂.xc t) N l (Analysis.Poly.eval (D₂.Xt t)) (P₂.g l q t) p.M x) m)
            ((Layer.vCRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (P₂.g l q t) p.M x) m -
              (Layer.vCRing g (B₂.xc t) N l
                (Analysis.Poly.eval (D₂.Xt t)) (P₂.g l q t) p.M x) m) s)
              (ball (0 : R2) r₀) := fun x hx ↦ by
      have e1 : ∀ q : Fin 2, (Layer.vSRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (fun y ↦
          P₁.g l q t y - P₂.g l q t y) p.M x) m = _ := fun q ↦ (hlin q).1 hx
      have e2 : ∀ q : Fin 2, (Layer.vCRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (fun y ↦
          P₁.g l q t y - P₂.g l q t y) p.M x) m = _ := fun q ↦ (hlin q).2 hx
      change (∑ q : Fin 2, Layer.requad q
          ((Layer.vSRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (P₁.g l q t) p.M x) m)
          ((Layer.vCRing g (B₁.xc t) N l (Analysis.Poly.eval (D₁.Xt t)) (P₁.g l q t) p.M x) m) s)
        - (∑ q : Fin 2, Layer.requad q
          ((Layer.vSRing g (B₂.xc t) N l (Analysis.Poly.eval (D₂.Xt t)) (P₂.g l q t) p.M x) m)
          ((Layer.vCRing g (B₂.xc t) N l (Analysis.Poly.eval (D₂.Xt t)) (P₂.g l q t) p.M x) m)
            s) = _
      simp only [e1, e2, Evolution.reg_uMpres_lip_aux_requad_sub, Finset.sum_sub_distrib]
      ring
    rw [cnormOn_congr hS hsplit n]
    refine (cnormOn_add_le hS hsmA hsmB (by positivity) (by positivity) bA bB).trans
        (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_nonneg hE0 hβd, mul_nonneg hEX0 (mul_nonneg hβ' hδ),
        mul_nonneg hE0 (mul_nonneg hβ' hδ), mul_nonneg hEX0 hβd]

/-- Lipschitz bound for `wMpres`, the approximate velocity minus its frozen part. -/
theorem reg_wMpres_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ) (l n : ℕ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegDataR Pr p κc B₁ D₁ τ R γ c r₀ → RegDataR Pr p κc B₂ D₂ τ R γ c r₀ →
      ∀ (δ : ℝ), 0 ≤ δ → DataCloseR B₁ B₂ D₁ D₂ τ δ →
      ∀ (P₁ P₂ : Analysis.Pres) (β' βd : ℝ), 0 ≤ β' → 0 ≤ βd →
      Evolution.PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) P₁ →
      Evolution.PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) P₂ →
      Evolution.PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) β' P₁ →
      Evolution.PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) β' P₂ →
      Evolution.PresDiff (Icc B₁.tIn τ) (n + 2 * p.M + 1) βd P₁ P₂ →
      ∀ (m s : Fin 2), ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n (fun x ↦ (Layer.wMpres g B₁.xc p.M D₁.X N (D₁.xi N) P₁ m).g l s t x -
          (Layer.wMpres g B₂.xc p.M D₂.X N (D₂.xi N) P₂ m).g l s t x) ≤
            ENNReal.ofReal (Lc * (βd + β' * δ)) := by
  obtain ⟨L1, hL1, h1⟩ := reg_vMpres_lip g Pr p κc N T R γ c r₀ l n
  obtain ⟨L2, hL2, h2⟩ := reg_uFrPres_lip Pr p κc N T R γ c r₀ n
  refine ⟨L1 + L2, add_nonneg hL1 hL2,
    fun B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose P₁ P₂ β' βd hβ' hβd hP₁ hP₂ hs₁ hs₂
      hd m s t ht ↦ ?_⟩
  have hmono : ∀ f : R2 → ℝ, Analysis.cnorm n f ≤ Analysis.cnorm (n + 2 * p.M + 1) f := fun f ↦ by
    unfold Analysis.cnorm
    exact iSup_mono fun w ↦ iSup_le fun hw ↦ le_iSup_of_le (hw.trans (by omega)) le_rfl
  have hs₁' : Evolution.PresSize (Icc B₁.tIn τ) n β' P₁ :=
    fun l' q s' hs' ↦ (hmono _).trans (hs₁ l' q s' hs')
  have hs₂' : Evolution.PresSize (Icc B₁.tIn τ) n β' P₂ :=
    fun l' q s' hs' ↦ (hmono _).trans (hs₂ l' q s' hs')
  have hd' : Evolution.PresDiff (Icc B₁.tIn τ) n βd P₁ P₂ :=
    ⟨hd.1, fun l' q s' hs' ↦ (hmono _).trans (hd.2 l' q s' hs')⟩
  have hv := h1 B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hclose P₁ P₂ β' βd hβ' hβd hP₁ hP₂ hs₁
      hs₂ hd m s t ht
  have hu := h2 B₁.toBackground B₂.toBackground D₁ D₂ τ hT htIn hA h₁.planar h₂.planar δ
      hδ hclose.planar
    P₁ P₂ β' βd hβ' hβd hP₁ hP₂ hs₁' hs₂' hd' l m s t ht
  have hvP₁ := reg_vMpres_pkg h₁ N P₁ hP₁ m
  have huP₁ := reg_uFrPres_pkg h₁.planar N P₁ hP₁ m
  have hP₂' : Evolution.PresPkg (Icc B₂.tIn τ)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) P₂ := by
    rw [← htIn]; exact hP₂
  have ht₂ : t ∈ Icc B₂.tIn τ := by rw [← htIn]; exact ht
  have hvP₂ := reg_vMpres_pkg h₂ N P₂ hP₂' m
  have huP₂ := reg_uFrPres_pkg h₂.planar N P₂ hP₂' m
  have hnn : 0 ≤ βd + β' * δ := by positivity
  by_cases hl : l ≤ P₁.L
  · have hl2 : l ≤ P₂.L := hd.1 ▸ hl
    have e : (fun x ↦ (Layer.wMpres g B₁.xc p.M D₁.X N (D₁.xi N) P₁ m).g l s t x -
        (Layer.wMpres g B₂.xc p.M D₂.X N (D₂.xi N) P₂ m).g l s t x) = fun x ↦
        ((Layer.vMpres g B₁.xc p.M D₁.X N P₁ m).g l s t x -
          (Layer.vMpres g B₂.xc p.M D₂.X N P₂ m).g l s t x) +
        -((uFrPres (D₁.xi N) P₁ m).g l s t x - (uFrPres (D₂.xi N) P₂ m).g l s t x) := by
      funext x
      simp only [Layer.wMpres, Analysis.Pres.add, Analysis.Pres.neg,
          Analysis.Pres.coef, Layer.vMpres,
          uFrPres, hl, hl2, ite_true]
      ring
    rw [e, ← Analysis.cnormOn_univ, add_mul]
    refine cnormOn_add_le isOpen_univ
        (((hvP₁.fam l s).smooth t ht).sub ((hvP₂.fam l s).smooth t ht₂))
      ((((huP₁.fam l s).smooth t ht).sub ((huP₂.fam l s).smooth t ht₂)).neg)
      (mul_nonneg hL1 hnn) (mul_nonneg hL2 hnn) ?_ ?_
    · rw [Analysis.cnormOn_univ]; exact hv
    · rw [Analysis.cnormOn_univ, reg_neg_size_aux]; exact hu
  · have hl2 : ¬ l ≤ P₂.L := hd.1 ▸ hl
    have e : (fun x ↦ (Layer.wMpres g B₁.xc p.M D₁.X N (D₁.xi N) P₁ m).g l s t x -
        (Layer.wMpres g B₂.xc p.M D₂.X N (D₂.xi N) P₂ m).g l s t x) = fun _ ↦ (0 : ℝ) := by
      funext x
      simp [Layer.wMpres, Analysis.Pres.add, Analysis.Pres.neg, Analysis.Pres.coef,
          Layer.vMpres, uFrPres, hl, hl2]
    rw [e, ← Analysis.cnormOn_univ]
    exact (cnormOn_const_le _ _ _).trans (by simp)

/-- Size bound for the quadratic vorticity term `FtO_quad` of piece `j`. -/
theorem reg_FtO_quad_size (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ → ∀ (Z : ℕ → Layer.Pres2),
      Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + (2 * p.M + 1)) β Z j →
      Evolution.PresSize (Icc B.tIn τ) n C (Raw.Def46r.FtO_quad B κc D N Z j) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  have hU := fun l : ℕ ↦ reg_vMpres_size g Pr p κc N T R γ c r₀ l n
  choose Cf hCf0 hCf using hU
  have hG := fun l : ℕ ↦ reg_presGrad_size Pr p κc N T R γ c r₀ l n
  choose Cg hCg0 hCg using hG
  obtain ⟨Cd, hCd0, hCd⟩ := reg_dot_size n Lmax
  set Cu : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Cf l with hCu
  set Cgs : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Cg l with hCgs
  have hCu0 : 0 ≤ Cu := Finset.sum_nonneg (fun l _ ↦ hCf0 l)
  have hCgs0 : 0 ≤ Cgs := Finset.sum_nonneg (fun l _ ↦ hCg0 l)
  set βI : ℝ := ((j : ℝ) + 1) * β with hβI
  have hβI0 : 0 ≤ βI := by positivity
  have hββI : β ≤ βI := by nlinarith
  have hjβI : ((j - 1 : ℕ) : ℝ) * β ≤ βI := by
    apply mul_le_mul_of_nonneg_right _ hβ
    have : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
    linarith
  have hjβI' : (j : ℝ) * β ≤ βI := by linarith
  refine ⟨Cd * (Cu * βI) * (Cgs * βI) + Cd * (Cu * βI) * (Cgs * βI), by positivity, ?_⟩
  intro B D τ hτ h Z hZ hZb hZs
  set I := Icc B.tIn τ with hI
  set K := Evolution.Raw.seedSupp Pr p B.toBackground D with hK
  have hn1 : n + 1 ≤ n + (2 * p.M + 1) := by omega
  have hom_pkg : PresPkg I K (Z j).om := hZ.om j le_rfl
  have hom_L : (Z j).om.L ≤ Lmax := hZb.om j le_rfl
  have hom_size : PresSize I (n + 2 * p.M + 1) βI (Z j).om := by
    have h1 := reg_aux_presSize_le (hZs.om j le_rfl) hββI
    rwa [← Nat.add_assoc] at h1
  have hS_pkg : ∀ m : ℕ, m ≤ j → PresPkg I K (Def46.sumTo Z m).th ∧
      PresPkg I K (Def46.sumTo Z m).om :=
    fun m hm ↦ reg_sumTo_pkg Z m (reg_aux_sumTo_hyp hZ hm)
  have hS_size : ∀ m : ℕ, m ≤ j → PresSize I (n + (2 * p.M + 1)) (m * β) (Def46.sumTo Z m).om :=
    fun m hm ↦ (reg_sumTo_size hβ Z m (reg_aux_sumTo_hyp hZ hm) (reg_aux_sumTo_hypS hZs hm)).2
  have hSj1_pkg : PresPkg I K (Def46.sumTo Z (j - 1)).om := (hS_pkg (j - 1) (Nat.sub_le j 1)).2
  have hSj1_L : (Def46.sumTo Z (j - 1)).om.L ≤ Lmax :=
    (reg_band_aux_sumTo hZb (j - 1) (Nat.sub_le j 1)).2
  have hSj1_size : PresSize I (n + 2 * p.M + 1) βI (Def46.sumTo Z (j - 1)).om := by
    have h1 := reg_aux_presSize_le (hS_size (j - 1) (Nat.sub_le j 1)) hjβI
    rwa [← Nat.add_assoc] at h1
  have hSj_pkg : PresPkg I K (omToTrig (Def46.sumTo Z j).om) := reg_omToTrig_pkg (hS_pkg j le_rfl).2
  have hSj_L : (omToTrig (Def46.sumTo Z j).om).L ≤ Lmax := (reg_band_aux_sumTo hZb j le_rfl).2
  have hSj_size : PresSize I (n + 1) βI (omToTrig (Def46.sumTo Z j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn1 (reg_aux_presSize_le (hS_size j le_rfl) hjβI'))
  have homT_pkg : PresPkg I K (omToTrig (Z j).om) := reg_omToTrig_pkg hom_pkg
  have homT_L : (omToTrig (Z j).om).L ≤ Lmax := hom_L
  have homT_size : PresSize I (n + 1) βI (omToTrig (Z j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn1 (reg_aux_presSize_le (hZs.om j le_rfl) hββI))
  have hUsize : ∀ (P : Analysis.Pres), PresPkg I K P → P.L ≤ Lmax →
      PresSize I (n + 2 * p.M + 1) βI P →
      ∀ m : Fin 2, PresSize I n (Cu * βI) (Layer.vMpres g B.xc p.M D.X N P m) := by
    intro P hP hPL hPs m
    exact reg_FtOm_quad_size_aux_bands (reg_vMpres_pkg h N P hP m) hPL Cf hCf0 βI hβI0
      (fun l hl q s hs ↦ hCf l B D τ hτ h P βI hβI0 hP hPs m q s hs)
  have hVsize : ∀ (P : Analysis.Pres), PresPkg I K P → P.L ≤ Lmax → PresSize I (n + 1) βI P →
      ∀ m : Fin 2, PresSize I n (Cgs * βI) (presGrad D.X N m P) := by
    intro P hP hPL hPs m
    exact reg_FtOm_quad_size_aux_bands (reg_presGrad_pkg h.planar N m P hP) hPL Cg hCg0 βI hβI0
      (fun l hl q s hs ↦ hCg l B.toBackground D τ hτ h.planar m P βI hβI0 hP hPs q s hs)
  have hdot1 : PresSize I n (Cd * (Cu * βI) * (Cgs * βI))
      (Analysis.Pres.dot (fun m ↦ Layer.vMpres g B.xc p.M D.X N (Z j).om m)
        (fun m ↦ presGrad D.X N m (omToTrig (Def46.sumTo Z j).om))) :=
    hCd I K _ _ (Cu * βI) (Cgs * βI) (by positivity) (by positivity)
      (fun m ↦ ⟨hom_L, hSj_L⟩)
      (fun m ↦ ⟨reg_vMpres_pkg h N _ hom_pkg m, reg_presGrad_pkg h.planar N m _ hSj_pkg⟩)
      (fun m ↦ ⟨hUsize _ hom_pkg hom_L hom_size m, hVsize _ hSj_pkg hSj_L hSj_size m⟩)
  have hdot2 : PresSize I n (Cd * (Cu * βI) * (Cgs * βI))
      (Analysis.Pres.dot (fun m ↦ Layer.vMpres g B.xc p.M D.X N (Def46.sumTo Z (j - 1)).om m)
        (fun m ↦ presGrad D.X N m (omToTrig (Z j).om))) :=
    hCd I K _ _ (Cu * βI) (Cgs * βI) (by positivity) (by positivity)
      (fun m ↦ ⟨hSj1_L, homT_L⟩)
      (fun m ↦ ⟨reg_vMpres_pkg h N _ hSj1_pkg m, reg_presGrad_pkg h.planar N m _ homT_pkg⟩)
      (fun m ↦ ⟨hUsize _ hSj1_pkg hSj1_L hSj1_size m, hVsize _ homT_pkg homT_L homT_size m⟩)
  have hp1 : PresPkg I K (Analysis.Pres.dot (fun m ↦ Layer.vMpres g B.xc p.M D.X N (Z j).om m)
      (fun m ↦ presGrad D.X N m (omToTrig (Def46.sumTo Z j).om))) :=
    reg_dot_pkg (fun m ↦ reg_vMpres_pkg h N _ hom_pkg m) (fun m ↦
      reg_presGrad_pkg h.planar N m _ hSj_pkg)
  have hp2 :
      PresPkg I K (Analysis.Pres.dot (fun m ↦
        Layer.vMpres g B.xc p.M D.X N (Def46.sumTo Z (j - 1)).om m)
      (fun m ↦ presGrad D.X N m (omToTrig (Z j).om))) :=
    reg_dot_pkg (fun m ↦ reg_vMpres_pkg h N _ hSj1_pkg m) (fun m ↦
      reg_presGrad_pkg h.planar N m _ homT_pkg)
  exact reg_Ppos_size (reg_add_size (by positivity) (by positivity) hp1 hp2 hdot1 hdot2)

/-- Lipschitz bound for the quadratic vorticity term `FtO_quad` of piece `j`. -/
theorem reg_FtO_quad_lip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T →
      B₁.tIn = B₂.tIn → B₁.Aflat = B₂.Aflat →
      RegDataR Pr p κc B₁ D₁ τ R γ c r₀ → RegDataR Pr p κc B₂ D₂ τ R γ c r₀ →
      ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D₁ D₂ τ δ →
      ∀ (Z₁ Z₂ : ℕ → Layer.Pres2) (βd : ℝ), 0 ≤ βd →
      Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) Z₁ j →
      Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) Z₂ j →
      Evolution.LevelsBand Lmax Z₁ j →
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₁ j →
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β Z₂ j →
      Evolution.LevelsDiff (Icc B₁.tIn τ) (n + (2 * p.M + 1)) βd Z₁ Z₂ j →
      Evolution.PresDiff (Icc B₁.tIn τ) n (Lc * (βd + δ)) (Raw.Def46r.FtO_quad B₁ κc D₁ N Z₁ j)
        (Raw.Def46r.FtO_quad B₂ κc D₂ N Z₂ j) := by
  -- Size bounds `β` are also size bounds `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨Lc, hLc, h⟩ := H (max β 0) (le_max_right β 0)
    have hm (Z : ℕ → Layer.Pres2) (I : Set ℝ) (m : ℕ)
        (hS : Evolution.LevelsSize I m β Z j) : Evolution.LevelsSize I m (max β 0) Z j :=
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hS.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hS.om i hi) (le_max_left β 0)⟩
    exact ⟨Lc, hLc,
      fun B₁ B₂ D₁ D₂ τ hτ ht ha hR₁ hR₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hS₁ hS₂ ↦
        h B₁ B₂ D₁ D₂ τ hτ ht ha hR₁ hR₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb (hm _ _ _ hS₁)
          (hm _ _ _ hS₂)⟩
  have hU := fun l : ℕ ↦ reg_vMpres_size g Pr p κc N T R γ c r₀ l n
  choose Cf hCf0 hCf using hU
  have hG := fun l : ℕ ↦ reg_presGrad_size Pr p κc N T R γ c r₀ l n
  choose Cg hCg0 hCg using hG
  have hUl := fun l : ℕ ↦ reg_vMpres_lip g Pr p κc N T R γ c r₀ l n
  choose Lf hLf0 hLf using hUl
  have hGl := fun l : ℕ ↦ reg_presGrad_lip Pr p κc N T R γ c r₀ l n
  choose Lg hLg0 hLg using hGl
  obtain ⟨Cd, hCd0, hCd⟩ := reg_dot_lip n Lmax
  set Cu : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Cf l with hCu
  set Cgs : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Cg l with hCgs
  set Lu : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Lf l with hLu
  set Lgs : ℝ := ∑ l ∈ Finset.range (Lmax + 1), Lg l with hLgs
  have hCu0 : 0 ≤ Cu := Finset.sum_nonneg (fun l _ ↦ hCf0 l)
  have hCgs0 : 0 ≤ Cgs := Finset.sum_nonneg (fun l _ ↦ hCg0 l)
  have hLu0 : 0 ≤ Lu := Finset.sum_nonneg (fun l _ ↦ hLf0 l)
  have hLgs0 : 0 ≤ Lgs := Finset.sum_nonneg (fun l _ ↦ hLg0 l)
  set jr : ℝ := (j : ℝ) + 1 with hjr
  have hjr0 : 0 ≤ jr := by positivity
  have hjr1 : 1 ≤ jr := by linarith
  set βI : ℝ := jr * β with hβI
  have hβI0 : 0 ≤ βI := by positivity
  refine ⟨2 * Cd * (Cu * Lgs + Cgs * Lu) * βI * (jr * (1 + β)) +
      2 * Cd * (Cu * Lgs + Cgs * Lu) * βI * βI,
    by positivity, ?_⟩
  intro B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl Z₁ Z₂ βd hβd hZ₁ hZ₂ hZb hZs₁ hZs₂ hZd
  have hβdI0 : 0 ≤ jr * βd := by positivity
  have hI2 : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [← htIn]
  have hτ2 : τ - B₂.tIn ≤ T := by rw [← htIn]; exact hτ
  have hn1 : n + 1 ≤ n + (2 * p.M + 1) := by omega
  have eo : n + (2 * p.M + 1) = n + 2 * p.M + 1 := by ring
  have p0 : 0 ≤ jr * βd + βI * δ := by positivity
  have p1 : 0 ≤ Cu * βI := by positivity
  have p2 : 0 ≤ Cgs * βI := by positivity
  have p3 : 0 ≤ Lu * (jr * βd + βI * δ) := by positivity
  have p4 : 0 ≤ Lgs * (jr * βd + βI * δ) := by positivity
  have p5 : 0 ≤ Cd * (Cu * βI * (Lgs * (jr * βd + βI * δ)) +
      Cgs * βI * (Lu * (jr * βd + βI * δ))) := by
    positivity
  have hjm : ((j - 1 : ℕ) : ℝ) ≤ jr := by
    have : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
    linarith
  have hjj : (j : ℝ) ≤ jr := by linarith
  have wβ : β ≤ βI := by nlinarith
  have wj : (j : ℝ) * β ≤ βI := mul_le_mul_of_nonneg_right hjj hβ
  have wj' : ((j - 1 : ℕ) : ℝ) * β ≤ βI := mul_le_mul_of_nonneg_right hjm hβ
  have wβd : βd ≤ jr * βd := by nlinarith
  have wjd : (j : ℝ) * βd ≤ jr * βd := mul_le_mul_of_nonneg_right hjj hβd
  have wjd' : ((j - 1 : ℕ) : ℝ) * βd ≤ jr * βd := mul_le_mul_of_nonneg_right hjm hβd
  have hCf₂ : ∀ (l : ℕ) (P : Analysis.Pres) (b : ℝ), 0 ≤ b →
      PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) P →
      PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) b P →
      ∀ (m s : Fin 2), ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n ((Layer.vMpres g B₂.xc p.M D₂.X N P m).g l s t) ≤
          ENNReal.ofReal (Cf l * b) := by
    grind
  have hCg₂ : ∀ (l : ℕ) (i : Fin 2) (P : Analysis.Pres) (b : ℝ), 0 ≤ b →
      PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) P →
      PresSize (Icc B₁.tIn τ) (n + 1) b P →
      ∀ (s : Fin 2), ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n ((presGrad D₂.X N i P).g l s t) ≤ ENNReal.ofReal (Cg l * b) := by
    intro l
    have h1 := hCg l B₂.toBackground D₂ τ hτ2 h₂.planar
    rw [hI2] at h1
    exact h1
  have hUfac : ∀ (P₁ P₂ : Analysis.Pres),
      PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) P₁ →
      PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) P₂ →
      P₁.L ≤ Lmax → P₁.L = P₂.L →
      PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI P₁ →
      PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI P₂ →
      PresDiff (Icc B₁.tIn τ) (n + 2 * p.M + 1) (jr * βd) P₁ P₂ →
      ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
        (Layer.vMpres g B₁.xc p.M D₁.X N P₁ m) ∧
        PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
        (Layer.vMpres g B₂.xc p.M D₂.X N P₂ m) ∧
        PresSize (Icc B₁.tIn τ) n (Cu * βI) (Layer.vMpres g B₁.xc p.M D₁.X N P₁ m) ∧
        PresSize (Icc B₁.tIn τ) n (Cu * βI) (Layer.vMpres g B₂.xc p.M D₂.X N P₂ m) ∧
        PresDiff (Icc B₁.tIn τ) n (Lu * (jr * βd + βI * δ)) (Layer.vMpres g B₁.xc p.M D₁.X N P₁ m)
          (Layer.vMpres g B₂.xc p.M D₂.X N P₂ m) := by
    intro P₁ P₂ hP₁ hP₂ hL hLe hs₁ hs₂ hd m
    have pk₁ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
        (Layer.vMpres g B₁.xc p.M D₁.X N P₁ m) := reg_vMpres_pkg h₁ N P₁ hP₁ m
    have pk₂ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
        (Layer.vMpres g B₂.xc p.M D₂.X N P₂ m) :=
      reg_aux_presPkg_era htIn (reg_vMpres_pkg h₂ N P₂ (reg_aux_presPkg_era htIn.symm hP₂) m)
    refine ⟨pk₁, pk₂, ?_, ?_, ?_⟩
    · exact reg_FtOm_quad_size_aux_bands pk₁ hL Cf hCf0 βI hβI0
        (fun l hl q s hs ↦ hCf l B₁ D₁ τ hτ h₁ P₁ βI hβI0 hP₁ hs₁ m q s hs)
    · exact reg_FtOm_quad_size_aux_bands pk₂ (hLe ▸ hL) Cf hCf0 βI hβI0
        (fun l hl q s hs ↦ hCf₂ l P₂ βI hβI0 hP₂ hs₂ m q s hs)
    · exact reg_FtOm_quad_lip_aux_bands pk₁ pk₂ hLe hL Lf hLf0 (jr * βd + βI * δ) p0
        (fun l hl q s hs ↦ hLf l B₁ B₂ D₁ D₂ τ hτ htIn hA h₁ h₂ δ hδ hcl P₁ P₂ βI
          (jr * βd) hβI0 hβdI0
          hP₁ hP₂ hs₁ hs₂ hd m q s hs)
  have hVfac : ∀ (P₁ P₂ : Analysis.Pres),
      PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) P₁ →
      PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) P₂ →
      P₁.L ≤ Lmax → P₁.L = P₂.L →
      PresSize (Icc B₁.tIn τ) (n + 1) βI P₁ → PresSize (Icc B₁.tIn τ) (n + 1) βI P₂ →
      PresDiff (Icc B₁.tIn τ) (n + 1) (jr * βd) P₁ P₂ →
      ∀ m : Fin 2, PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
        (presGrad D₁.X N m P₁) ∧ PresPkg (Icc B₁.tIn τ)
          (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
        (presGrad D₂.X N m P₂) ∧
        PresSize (Icc B₁.tIn τ) n (Cgs * βI) (presGrad D₁.X N m P₁) ∧
        PresSize (Icc B₁.tIn τ) n (Cgs * βI) (presGrad D₂.X N m P₂) ∧
        PresDiff (Icc B₁.tIn τ) n (Lgs * (jr * βd + βI * δ)) (presGrad D₁.X N m P₁)
          (presGrad D₂.X N m P₂) := by
    intro P₁ P₂ hP₁ hP₂ hL hLe hs₁ hs₂ hd m
    have pk₁ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
        (presGrad D₁.X N m P₁) := reg_presGrad_pkg h₁.planar N m P₁ hP₁
    have pk₂ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
        (presGrad D₂.X N m P₂) :=
      reg_aux_presPkg_era htIn (reg_presGrad_pkg h₂.planar N m P₂
        (reg_aux_presPkg_era htIn.symm hP₂))
    refine ⟨pk₁, pk₂, ?_, ?_, ?_⟩
    · exact reg_FtOm_quad_size_aux_bands pk₁ hL Cg hCg0 βI hβI0
        (fun l hl q s hs ↦ hCg l B₁.toBackground D₁ τ hτ h₁.planar m P₁ βI hβI0 hP₁ hs₁ q s hs)
    · exact reg_FtOm_quad_size_aux_bands pk₂ (hLe ▸ hL) Cg hCg0 βI hβI0
        (fun l hl q s hs ↦ hCg₂ l m P₂ βI hβI0 hP₂ hs₂ q s hs)
    · exact reg_FtOm_quad_lip_aux_bands pk₁ pk₂ hLe hL Lg hLg0 (jr * βd + βI * δ) p0
        (fun l hl q s hs ↦ hLg l B₁.toBackground B₂.toBackground D₁ D₂ τ hτ htIn hA h₁.planar
          h₂.planar δ hδ hcl.planar m P₁ P₂ βI (jr * βd) hβI0 hβdI0
          hP₁ hP₂ hs₁ hs₂ hd q s hs)
  have hA₁ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁) (Z₁ j).om :=
    hZ₁.om j le_rfl
  have hA₂ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂) (Z₂ j).om :=
    hZ₂.om j le_rfl
  have hAL : (Z₁ j).om.L ≤ Lmax := hZb.om j le_rfl
  have hALe : (Z₁ j).om.L = (Z₂ j).om.L := (hZd.om j le_rfl).1
  have hAs₁ : PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI (Z₁ j).om :=
    eo ▸ reg_aux_presSize_le (hZs₁.om j le_rfl) wβ
  have hAs₂ : PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI (Z₂ j).om :=
    eo ▸ reg_aux_presSize_le (hZs₂.om j le_rfl) wβ
  have hAd : PresDiff (Icc B₁.tIn τ) (n + 2 * p.M + 1) (jr * βd) (Z₁ j).om (Z₂ j).om :=
    eo ▸ reg_aux_presDiff_le (hZd.om j le_rfl) wβd
  have hSp₁ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Def46.sumTo Z₁ (j - 1)).om :=
    (reg_sumTo_pkg Z₁ (j - 1) (reg_aux_sumTo_hyp hZ₁ (Nat.sub_le j 1))).2
  have hSp₂ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (Def46.sumTo Z₂ (j - 1)).om :=
    (reg_sumTo_pkg Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₂ (Nat.sub_le j 1))).2
  have hSL : (Def46.sumTo Z₁ (j - 1)).om.L ≤ Lmax :=
    (reg_band_aux_sumTo hZb (j - 1) (Nat.sub_le j 1)).2
  have hSlip := (reg_sumTo_lip hβd Z₁ Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₁ (Nat.sub_le j 1))
    (reg_aux_sumTo_hyp hZ₂ (Nat.sub_le j 1)) (reg_aux_sumTo_hypD hZd (Nat.sub_le j 1))).2
  have hSLe : (Def46.sumTo Z₁ (j - 1)).om.L = (Def46.sumTo Z₂ (j - 1)).om.L := hSlip.1
  have hSs₁ : PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI (Def46.sumTo Z₁ (j - 1)).om :=
    eo ▸ reg_aux_presSize_le (reg_sumTo_size hβ Z₁ (j - 1) (reg_aux_sumTo_hyp hZ₁ (Nat.sub_le j 1))
      (reg_aux_sumTo_hypS hZs₁ (Nat.sub_le j 1))).2 wj'
  have hSs₂ : PresSize (Icc B₁.tIn τ) (n + 2 * p.M + 1) βI (Def46.sumTo Z₂ (j - 1)).om :=
    eo ▸ reg_aux_presSize_le (reg_sumTo_size hβ Z₂ (j - 1) (reg_aux_sumTo_hyp hZ₂ (Nat.sub_le j 1))
      (reg_aux_sumTo_hypS hZs₂ (Nat.sub_le j 1))).2 wj'
  have hSd : PresDiff (Icc B₁.tIn τ) (n + 2 * p.M + 1) (jr * βd) (Def46.sumTo Z₁ (j - 1)).om
      (Def46.sumTo Z₂ (j - 1)).om :=
    eo ▸ reg_aux_presDiff_le hSlip wjd'
  have hTp₁ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (omToTrig (Def46.sumTo Z₁ j).om) :=
    reg_omToTrig_pkg (reg_sumTo_pkg Z₁ j (reg_aux_sumTo_hyp hZ₁ le_rfl)).2
  have hTp₂ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (omToTrig (Def46.sumTo Z₂ j).om) :=
    reg_omToTrig_pkg (reg_sumTo_pkg Z₂ j (reg_aux_sumTo_hyp hZ₂ le_rfl)).2
  have hTL : (omToTrig (Def46.sumTo Z₁ j).om).L ≤ Lmax := (reg_band_aux_sumTo hZb j le_rfl).2
  have hTlip :=
    (reg_sumTo_lip hβd Z₁ Z₂ j (reg_aux_sumTo_hyp hZ₁ le_rfl) (reg_aux_sumTo_hyp hZ₂ le_rfl)
    (reg_aux_sumTo_hypD hZd le_rfl)).2
  have hTLe : (omToTrig (Def46.sumTo Z₁ j).om).L = (omToTrig (Def46.sumTo Z₂ j).om).L := hTlip.1
  have hTs₁ : PresSize (Icc B₁.tIn τ) (n + 1) βI (omToTrig (Def46.sumTo Z₁ j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn1 (reg_aux_presSize_le
      (reg_sumTo_size hβ Z₁ j (reg_aux_sumTo_hyp hZ₁ le_rfl)
        (reg_aux_sumTo_hypS hZs₁ le_rfl)).2 wj))
  have hTs₂ : PresSize (Icc B₁.tIn τ) (n + 1) βI (omToTrig (Def46.sumTo Z₂ j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn1 (reg_aux_presSize_le
      (reg_sumTo_size hβ Z₂ j (reg_aux_sumTo_hyp hZ₂ le_rfl)
        (reg_aux_sumTo_hypS hZs₂ le_rfl)).2 wj))
  have hTd : PresDiff (Icc B₁.tIn τ) (n + 1) (jr * βd) (omToTrig (Def46.sumTo Z₁ j).om)
      (omToTrig (Def46.sumTo Z₂ j).om) :=
    reg_omToTrig_lip (reg_aux_presDiff_order hn1 (reg_aux_presDiff_le hTlip wjd))
  have hWp₁ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (omToTrig (Z₁ j).om) := reg_omToTrig_pkg hA₁
  have hWp₂ : PresPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (omToTrig (Z₂ j).om) := reg_omToTrig_pkg hA₂
  have hWL : (omToTrig (Z₁ j).om).L ≤ Lmax := hAL
  have hWLe : (omToTrig (Z₁ j).om).L = (omToTrig (Z₂ j).om).L := hALe
  have hWs₁ : PresSize (Icc B₁.tIn τ) (n + 1) βI (omToTrig (Z₁ j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn1 (reg_aux_presSize_le (hZs₁.om j le_rfl) wβ))
  have hWs₂ : PresSize (Icc B₁.tIn τ) (n + 1) βI (omToTrig (Z₂ j).om) :=
    reg_omToTrig_size (reg_aux_presSize_order hn1 (reg_aux_presSize_le (hZs₂.om j le_rfl) wβ))
  have hWd : PresDiff (Icc B₁.tIn τ) (n + 1) (jr * βd) (omToTrig (Z₁ j).om) (omToTrig (Z₂ j).om) :=
    reg_omToTrig_lip (reg_aux_presDiff_order hn1 (reg_aux_presDiff_le (hZd.om j le_rfl) wβd))
  have F1 := hUfac _ _ hA₁ hA₂ hAL hALe hAs₁ hAs₂ hAd
  have G1 := hVfac _ _ hTp₁ hTp₂ hTL hTLe hTs₁ hTs₂ hTd
  have F2 := hUfac _ _ hSp₁ hSp₂ hSL hSLe hSs₁ hSs₂ hSd
  have G2 := hVfac _ _ hWp₁ hWp₂ hWL hWLe hWs₁ hWs₂ hWd
  have hdot1 : PresDiff (Icc B₁.tIn τ) n
      (Cd * (Cu * βI * (Lgs * (jr * βd + βI * δ)) + Cgs * βI * (Lu * (jr * βd + βI * δ))))
      (Analysis.Pres.dot (fun m ↦ Layer.vMpres g B₁.xc p.M D₁.X N (Z₁ j).om m)
        (fun m ↦ presGrad D₁.X N m (omToTrig (Def46.sumTo Z₁ j).om)))
      (Analysis.Pres.dot (fun m ↦ Layer.vMpres g B₂.xc p.M D₂.X N (Z₂ j).om m)
        (fun m ↦ presGrad D₂.X N m (omToTrig (Def46.sumTo Z₂ j).om))) :=
    hCd (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (fun m ↦ Layer.vMpres g B₁.xc p.M D₁.X N (Z₁ j).om m) (fun m ↦
        presGrad D₁.X N m (omToTrig (Def46.sumTo Z₁ j).om))
      (fun m ↦ Layer.vMpres g B₂.xc p.M D₂.X N (Z₂ j).om m) (fun m ↦
        presGrad D₂.X N m (omToTrig (Def46.sumTo Z₂ j).om))
      (Cu * βI) (Cgs * βI) (Lu * (jr * βd + βI * δ)) (Lgs * (jr * βd + βI * δ))
      p1 p2 p3 p4
      (fun m ↦ ⟨hAL, hTL⟩) (fun m ↦ ⟨(F1 m).1, (G1 m).1, (F1 m).2.1, (G1 m).2.1⟩)
      (fun m ↦ ⟨(F1 m).2.2.1, (F1 m).2.2.2.1, (G1 m).2.2.1, (G1 m).2.2.2.1⟩)
      (fun m ↦ ⟨(F1 m).2.2.2.2, (G1 m).2.2.2.2⟩)
  have hdot2 : PresDiff (Icc B₁.tIn τ) n
      (Cd * (Cu * βI * (Lgs * (jr * βd + βI * δ)) + Cgs * βI * (Lu * (jr * βd + βI * δ))))
      (Analysis.Pres.dot (fun m ↦ Layer.vMpres g B₁.xc p.M D₁.X N (Def46.sumTo Z₁ (j - 1)).om m)
        (fun m ↦ presGrad D₁.X N m (omToTrig (Z₁ j).om)))
      (Analysis.Pres.dot (fun m ↦ Layer.vMpres g B₂.xc p.M D₂.X N (Def46.sumTo Z₂ (j - 1)).om m)
        (fun m ↦ presGrad D₂.X N m (omToTrig (Z₂ j).om))) :=
    hCd (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D₁)
      (Evolution.Raw.seedSupp Pr p B₂.toBackground D₂)
      (fun m ↦ Layer.vMpres g B₁.xc p.M D₁.X N (Def46.sumTo Z₁ (j - 1)).om m) (fun m ↦
        presGrad D₁.X N m (omToTrig (Z₁ j).om))
      (fun m ↦ Layer.vMpres g B₂.xc p.M D₂.X N (Def46.sumTo Z₂ (j - 1)).om m) (fun m ↦
        presGrad D₂.X N m (omToTrig (Z₂ j).om))
      (Cu * βI) (Cgs * βI) (Lu * (jr * βd + βI * δ)) (Lgs * (jr * βd + βI * δ))
      p1 p2 p3 p4
      (fun m ↦ ⟨hSL, hWL⟩) (fun m ↦ ⟨(F2 m).1, (G2 m).1, (F2 m).2.1, (G2 m).2.1⟩)
      (fun m ↦ ⟨(F2 m).2.2.1, (F2 m).2.2.2.1, (G2 m).2.2.1, (G2 m).2.2.2.1⟩)
      (fun m ↦ ⟨(F2 m).2.2.2.2, (G2 m).2.2.2.2⟩)
  have hsum := reg_add_lip p5 p5
    (reg_dot_pkg (fun m ↦ (F1 m).1) (fun m ↦ (G1 m).1))
    (reg_dot_pkg (fun m ↦ (F2 m).1) (fun m ↦ (G2 m).1))
    (reg_dot_pkg (fun m ↦ (F1 m).2.1) (fun m ↦ (G1 m).2.1))
    (reg_dot_pkg (fun m ↦ (F2 m).2.1) (fun m ↦ (G2 m).2.1)) hdot1 hdot2
  refine reg_aux_presDiff_le (reg_Ppos_lip hsum) ?_
  exact (reg_FtOm_quad_lip_aux_arith hCd0 hCu0 hCgs0 hLu0 hLgs0 hβI0 hjr0 hβ hβd hδ).trans_eq
    (add_mul _ _ _).symm

end Evolution
end Ring
end EulerBlowup
