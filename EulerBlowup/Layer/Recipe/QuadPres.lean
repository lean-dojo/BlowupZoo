/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Basic
import EulerBlowup.Layer.NodeJets
import EulerBlowup.Layer.Velocity.Bounds
import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import EulerBlowup.Layer.Recipe.Smoothness
import CAS.CEGA

/-!
# Smooth sources and the quadratic presentation bound

The sources of a ring layer are smooth in space at every time (`src_rows_smooth_ring`), and the
quadratic term of the force, the model velocity of one presentation against the gradient of another,
has a presentation with small coefficients (`exists_cnorm_quad_pres_le_ring`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The pieces of a ring recipe as a sequence, `j ↦ piece j`. -/
@[expose]
def pieces (Pr : Layer.Profiles) (p : Layer.LayerParams) (R : NodeRecipeKin κ M B) (Nprev : ℝ) :
    ℕ → Layer.Pres2 :=
  fun j ↦ piece Pr p R Nprev j

/-- Presentation coefficients are smooth when the envelopes are. -/
private theorem src_rows_smooth_ring_aux_coef {P : Analysis.Pres} {t : ℝ}
    (h : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t)) (l : ℕ) (q : Fin 2) :
    ContDiff ℝ ∞ (Analysis.Pres.coef P l q t) := by
  unfold Analysis.Pres.coef
  by_cases hl : l ≤ P.L
  · simp only [hl, ite_true]; exact h l q
  · simp only [hl, ite_false]; exact contDiff_const

/-- A sum of presentations with smooth envelopes has smooth envelopes. -/
theorem src_rows_smooth_ring_aux_add {P Q : Analysis.Pres} {t : ℝ}
    (hP : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t))
    (hQ : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (Q.g l q t)) :
    ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((Analysis.Pres.add P Q).g l q t) := fun l q ↦
  (src_rows_smooth_ring_aux_coef hP l q).add (src_rows_smooth_ring_aux_coef hQ l q)

/-- Negation keeps the envelopes smooth. -/
private theorem src_rows_smooth_ring_aux_neg {P : Analysis.Pres} {t : ℝ}
    (hP : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t)) :
    ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((Analysis.Pres.neg P).g l q t) := fun l q ↦ (hP l q).neg

/-- The zero presentation has smooth envelopes. -/
private theorem src_rows_smooth_ring_aux_zero (t : ℝ) :
    ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (Analysis.Pres.zero.g l q t) := fun _ _ ↦ contDiff_const

/-- Multiplication by a smooth function keeps the envelopes smooth. -/
theorem src_rows_smooth_ring_aux_smulFun {P : Analysis.Pres} {t : ℝ} {a : ℝ → R2 → ℝ}
    (ha : ContDiff ℝ ∞ (a t))
    (hP : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t)) :
    ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((Analysis.Pres.smulFun a P).g l q t) :=
      fun l q ↦ ha.mul (hP l q)

/-- The oscillating part keeps the envelopes smooth. -/
private theorem src_rows_smooth_ring_aux_Ppos {P : Analysis.Pres} {t : ℝ}
    (hP : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t)) :
    ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((Analysis.Pres.Ppos P).g l q t) := by
  intro l q
  by_cases hl : l = 0
  · simp only [Analysis.Pres.Ppos, hl, ite_true]; exact contDiff_const
  · simp only [Analysis.Pres.Ppos, hl, ite_false]; exact hP l q

/-- Conversion to trigonometric form keeps the envelopes smooth. -/
theorem src_rows_smooth_ring_aux_omToTrig {P : Analysis.Pres} {t : ℝ}
    (hP : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t)) :
    ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((Layer.omToTrig P).g l q t) := by
  intro l q
  by_cases hq : q = 0
  · simp only [Layer.omToTrig, hq, ite_true]; exact (hP l 1).neg
  · simp only [Layer.omToTrig, hq, ite_false]; exact hP l 0

/-- The coefficient gradient keeps the envelopes smooth. -/
private theorem src_rows_smooth_ring_aux_presGradCoeff {P : Analysis.Pres} {t : ℝ}
    (hP : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t)) (i : Fin 2) :
    ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((Layer.presGradCoeff i P).g l q t) := fun l q ↦
  contDiff_top_partialDeriv (i := i) (hP l q)

/-- The gradient of a presentation has smooth envelopes when the phase and the envelopes are smooth.
-/
theorem src_rows_smooth_ring_aux_presGrad {P : Analysis.Pres} {t : ℝ} {X : ℝ → R2 → ℝ}
    (hX : ContDiff ℝ ∞ (X t))
    (N : ℝ) (hP : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t)) (i : Fin 2) :
    ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((Layer.presGrad X N i P).g l q t) := by
  intro l q
  have hXi : ContDiff ℝ ∞ (fun x ↦ N * l * pd i (X t) x) :=
    contDiff_const.mul (contDiff_top_partialDeriv (i := i) hX)
  by_cases hq : q = 0
  · simp only [Layer.presGrad, hq, ite_true]
    exact (contDiff_top_partialDeriv (i := i) (hP l 0)).sub ((hP l 1).mul hXi)
  · simp only [Layer.presGrad, hq, ite_false]
    exact (contDiff_top_partialDeriv (i := i) (hP l 1)).add ((hP l 0).mul hXi)

/-- A product of presentations with smooth envelopes has smooth envelopes. -/
theorem src_rows_smooth_ring_aux_mul {P Q : Analysis.Pres} {t : ℝ}
    (hP : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t))
    (hQ : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (Q.g l q t)) :
    ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((Analysis.Pres.mul P Q).g l q t) := by
  intro l q
  change ContDiff ℝ ∞ (fun x ↦ ∑ l₁ ∈ Finset.range (P.L + 1), ∑ l₂ ∈ Finset.range (Q.L + 1), _)
  refine ContDiff.sum fun l₁ _ ↦ ContDiff.sum fun l₂ _ ↦ ?_
  by_cases hq : q = 0
  · simp only [hq, ite_true]
    refine ContDiff.add ?_ ?_
    · split_ifs
      · exact (((hP l₁ 0).mul (hQ l₂ 1)).add ((hP l₁ 1).mul (hQ l₂ 0))).div_const _
      · exact contDiff_const
    · split_ifs
      · exact (contDiff_const.mul
            (((hP l₁ 0).mul (hQ l₂ 1)).sub ((hP l₁ 1).mul (hQ l₂ 0)))).div_const _
      · exact contDiff_const
  · simp only [hq, ite_false]
    refine ContDiff.add ?_ ?_
    · split_ifs
      · exact (((hP l₁ 1).mul (hQ l₂ 1)).sub ((hP l₁ 0).mul (hQ l₂ 0))).div_const _
      · exact contDiff_const
    · split_ifs
      · exact (((hP l₁ 1).mul (hQ l₂ 1)).add ((hP l₁ 0).mul (hQ l₂ 0))).div_const _
      · exact contDiff_const

/-- A dot product of presentations with smooth envelopes has smooth envelopes. -/
theorem src_rows_smooth_ring_aux_dot {U V : Fin 2 → Analysis.Pres} {t : ℝ}
    (hU : ∀ (m : Fin 2) (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((U m).g l q t))
    (hV : ∀ (m : Fin 2) (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((V m).g l q t)) :
    ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((Analysis.Pres.dot U V).g l q t) :=
  src_rows_smooth_ring_aux_add (src_rows_smooth_ring_aux_mul (hU 0) (hV 0))
    (src_rows_smooth_ring_aux_mul (hU 1) (hV 1))

/-- A finite sum of presentation pairs with smooth envelopes has smooth envelopes. -/
theorem src_rows_smooth_ring_aux_sum2 {F : ℕ → Layer.Pres2} {t : ℝ}
    (hF : ∀ i, (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((F i).th.g l q t)) ∧
      (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((F i).om.g l q t))) :
    ∀ n, (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((Layer.Pres2.sum F n).th.g l q t)) ∧
      (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((Layer.Pres2.sum F n).om.g l q t))
  | 0 => ⟨src_rows_smooth_ring_aux_zero t, src_rows_smooth_ring_aux_zero t⟩
  | n + 1 => by
      have ih := src_rows_smooth_ring_aux_sum2 hF n
      exact ⟨src_rows_smooth_ring_aux_add ih.1 (hF n).1, src_rows_smooth_ring_aux_add ih.2 (hF n).2⟩

/-- The phase of a ring recipe is smooth at every time. -/
theorem src_rows_smooth_ring_aux_X (R : NodeRecipeKin κ M B) (t : ℝ) : ContDiff ℝ ∞ (R.X t) := by
  have h : R.X t = fun x ↦ ∑ ij : Analysis.Idx M,
      (R.Xt t ij / ((Nat.factorial (ij.1.1 : ℕ) : ℝ) * (Nat.factorial (ij.1.2 : ℕ) : ℝ))) *
        Analysis.monom ij.1.1 ij.1.2 x := by
    funext x
    simp only [NodeRecipeKin.X, Analysis.Poly.eval, Analysis.monom]
    exact Finset.sum_congr rfl fun ij _ ↦ by ring
  rw [h]
  exact ContDiff.sum fun ij _ ↦ contDiff_const.mul (Analysis.monom_contDiff _ _)

/-- The node radius is smooth. -/
private theorem src_rows_smooth_ring_aux_radN (rg : RingGeom) (xc : R2) :
    ContDiff ℝ ∞ (rg.radN xc) := by
  have : rg.radN xc = fun x ↦ rg.r₀ + (xc 1 + x 1) := by rfl
  rw [this]
  exact contDiff_const.add (contDiff_const.add (Analysis.contDiff_coord 1))

/-- The inverse node radius is smooth on the core disc of an admissible node. -/
private theorem src_rows_smooth_ring_aux_radN_inv (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc) :
    ContDiffOn ℝ ∞ (fun x ↦ (rg.radN xc x)⁻¹) (Metric.ball (0 : R2) rg.R₀) :=
  (src_rows_smooth_ring_aux_radN rg xc).contDiffOn.inv fun x hx ↦
    (radN_pos_of_mem_ball rg xc hxc x hx).ne'

/-- `1 / r` times a smooth function supported in the ball of radius `ℓ' ≤ R₀ / 2` is smooth. -/
private theorem src_rows_smooth_ring_aux_rinv_mul (rg : RingGeom) (xc : R2)
    (hxc : rg.NodeOK xc) {ℓ' : ℝ}
    (hℓ : ℓ' ≤ rg.R₀ / 2) {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : tsupport f ⊆ Metric.ball (0 : R2) ℓ') :
    ContDiff ℝ ∞ (fun x ↦ (rg.radN xc x)⁻¹ * f x) :=
  contDiff_mul_of_tsupport_subset Metric.isOpen_ball (src_rows_smooth_ring_aux_radN_inv rg xc hxc)
    hf (hsupp.trans (Metric.ball_subset_ball (by linarith [rg.R₀_pos])))

/-- The truncated amplitude of a smooth envelope has smooth real and imaginary parts supported in
the support of the envelope. -/
private theorem src_rows_smooth_ring_aux_ARing (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) :
    ContDiff ℝ ∞ (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).re) ∧
      ContDiff ℝ ∞ (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).im) ∧
      tsupport (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).re) ⊆ tsupport g ∧
      tsupport (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).im) ⊆ tsupport g := by
  have ha := fun k ↦ contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp k
  have ere : (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).re) =
      fun x ↦ ∑ k ∈ Finset.range (K + 1), (aRing rg xc N (Layer.phiL l X) g k x).re := by
    funext x; simp [ARing, Complex.re_sum]
  have eim : (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).im) =
      fun x ↦ ∑ k ∈ Finset.range (K + 1), (aRing rg xc N (Layer.phiL l X) g k x).im := by
    funext x; simp [ARing, Complex.im_sum]
  have hsub : ∀ (F : ℕ → R2 → ℝ), (∀ k, tsupport (F k) ⊆ tsupport g) →
      tsupport (fun x ↦ ∑ k ∈ Finset.range (K + 1), F k x) ⊆ tsupport g := by
    intro F hF
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport g)
    by_contra hxg
    apply hx
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have : x ∉ tsupport (F k) := fun h' ↦ hxg (hF k h')
    exact image_eq_zero_of_notMem_tsupport this
  rw [ere, eim]
  exact ⟨ContDiff.sum fun k _ ↦ (ha k).1, ContDiff.sum fun k _ ↦ (ha k).2.1,
    hsub _ fun k ↦ (ha k).2.2.1, hsub _ fun k ↦ (ha k).2.2.2⟩

/-- For the zeroth harmonic the amplitude terms vanish. -/
theorem src_rows_smooth_ring_aux_aRing_zero (rg : RingGeom) (xc : R2) (X : R2 → ℝ)
    (N : ℝ) (g : R2 → ℝ) :
    ∀ k, aRing rg xc N (Layer.phiL 0 X) g k = fun _ ↦ 0 := by
  have h0 : ∀ x, Layer.gradSq (Layer.phiL 0 X) x = 0 := by
    intro x
    have : Layer.phiL 0 X = fun _ ↦ (0 : ℝ) := by funext y; simp [Layer.phiL]
    simp [Layer.gradSq, this, pd]
  intro k
  cases k with
  | zero => funext x; simp [aRing, h0]
  | succ k => funext x; simp [aRing, h0]

/-- For the zeroth harmonic the truncated amplitude vanishes. -/
private theorem src_rows_smooth_ring_aux_ARing_zero (rg : RingGeom) (xc : R2) (X : R2 → ℝ) (N : ℝ)
    (g : R2 → ℝ) (K : ℕ) :
    ARing rg xc N (Layer.phiL 0 X) g K = fun _ ↦ 0 := by
  funext x
  simp [ARing, src_rows_smooth_ring_aux_aRing_zero]

/-- The support of `a f` lies in the support of `f`. -/
private theorem src_rows_smooth_ring_aux_tsupp_mul_right (a f : R2 → ℝ) :
    tsupport (fun x ↦ a x * f x) ⊆ tsupport f := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)
  by_contra hxg
  exact hx (by simp [image_eq_zero_of_notMem_tsupport hxg])

/-- The components of the `sin` and `cos` velocity coefficients are smooth. -/
private theorem src_rows_smooth_ring_aux_vSC (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (hX : ContDiff ℝ ∞ X) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (m : Fin 2) :
    ContDiff ℝ ∞ (fun x ↦ vSRing rg xc N l X g K x m) ∧
    ContDiff ℝ ∞ (fun x ↦ vCRing rg xc N l X g K x m) := by
  have hℓ : ℓ' ≤ rg.R₀ / 2 := by
    have := h.ℓ'_le
    unfold ell0Ring at this
    exact this.trans ((min_le_right _ _).trans (min_le_left _ _))
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hA := src_rows_smooth_ring_aux_ARing_zero rg xc X N g K
    have e1 : (fun x ↦ vSRing rg xc N 0 X g K x m) = fun _ ↦ 0 := by
      funext x
      simp [vSRing, vParSRing, vPerpSRing, hA, perpGrad, pd]
    have e2 : (fun x ↦ vCRing rg xc N 0 X g K x m) = fun _ ↦ 0 := by
      funext x
      simp [vCRing, vParCRing, vPerpCRing, hA, perpGrad, pd]
    rw [e1, e2]
    exact ⟨contDiff_const, contDiff_const⟩
  · obtain ⟨hre, him, sre, sim⟩ := src_rows_smooth_ring_aux_ARing rg xc hxc X M γ CX ℓ' h N hN l
        hl g hg hsupp K
    have hpX := displacedSiteJets_ring_perp_smooth_aux hX m
    have hpre := displacedSiteJets_ring_perp_smooth_aux hre m
    have hpim := displacedSiteJets_ring_perp_smooth_aux him m
    have fS : ContDiff ℝ ∞ (fun x ↦
        N * l * (ARing rg xc N (Layer.phiL l X) g K x).re * perpGrad X x m) :=
      (contDiff_const.mul hre).mul hpX.1
    have fC : ContDiff ℝ ∞ (fun x ↦
        N * l * (ARing rg xc N (Layer.phiL l X) g K x).im * perpGrad X x m) :=
      (contDiff_const.mul him).mul hpX.1
    have sS : tsupport (fun x ↦
        N * l * (ARing rg xc N (Layer.phiL l X) g K x).re * perpGrad X x m) ⊆
        Metric.ball (0 : R2) ℓ' := by
      have e : (fun x ↦ N * l * (ARing rg xc N (Layer.phiL l X) g K x).re * perpGrad X x m) =
          fun x ↦ (N * l * perpGrad X x m) * (ARing rg xc N (Layer.phiL l X) g K x).re := by
            funext x; ring
      rw [e]; exact (src_rows_smooth_ring_aux_tsupp_mul_right _ _).trans (sre.trans hsupp)
    have sC : tsupport (fun x ↦
        N * l * (ARing rg xc N (Layer.phiL l X) g K x).im * perpGrad X x m) ⊆
        Metric.ball (0 : R2) ℓ' := by
      have e : (fun x ↦ N * l * (ARing rg xc N (Layer.phiL l X) g K x).im * perpGrad X x m) =
          fun x ↦ (N * l * perpGrad X x m) * (ARing rg xc N (Layer.phiL l X) g K x).im := by
            funext x; ring
      rw [e]; exact (src_rows_smooth_ring_aux_tsupp_mul_right _ _).trans (sim.trans hsupp)
    have parS := src_rows_smooth_ring_aux_rinv_mul rg xc hxc hℓ fS sS
    have parC := src_rows_smooth_ring_aux_rinv_mul rg xc hxc hℓ fC sC
    have perS := src_rows_smooth_ring_aux_rinv_mul rg xc hxc hℓ hpim.1
        (hpim.2.trans (sim.trans hsupp))
    have perC := src_rows_smooth_ring_aux_rinv_mul rg xc hxc hℓ hpre.1
        (hpre.2.trans (sre.trans hsupp))
    have eS : (fun x ↦ vSRing rg xc N l X g K x m) = fun x ↦
        (rg.radN xc x)⁻¹ * (N * l * (ARing rg xc N (Layer.phiL l X) g K x).re * perpGrad X x m) +
        (rg.radN xc x)⁻¹ * perpGrad (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) x m := by
      funext x
      simp only [vSRing, vParSRing, vPerpSRing, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have eC : (fun x ↦ vCRing rg xc N l X g K x m) = fun x ↦
        (rg.radN xc x)⁻¹ * (N * l * (ARing rg xc N (Layer.phiL l X) g K x).im * perpGrad X x m) +
        -((rg.radN xc x)⁻¹ * perpGrad (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) x m) := by
      funext x
      simp only [vCRing, vParCRing, vPerpCRing, PiLp.add_apply, PiLp.smul_apply,
          PiLp.neg_apply, smul_eq_mul]
      ring
    rw [eS, eC]
    exact ⟨parS.add perS, parC.add perC.neg⟩

/-- `Layer.requad` of smooth functions is smooth. -/
private theorem src_rows_smooth_ring_aux_requad {a b : R2 → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b)
    (q s : Fin 2) :
    ContDiff ℝ ∞ (fun x ↦ Layer.requad q (a x) (b x) s) := by
  by_cases hq : q = 0 <;> by_cases hs : s = 0 <;>
      simp only [Layer.requad, hq, hs, ite_true, ite_false]
  exacts [ha, hb, hb.neg, ha]

/-- The model velocity of a presentation with smooth envelopes supported in the ball of radius `ℓ'`
has smooth envelopes. -/
private theorem src_rows_smooth_ring_aux_vMpres (rg : RingGeom) (xc : ℝ → R2) (t : ℝ)
    (hxc : rg.NodeOK (xc t))
    (X : ℝ → R2 → ℝ) (hX : ContDiff ℝ ∞ (X t)) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseRegimeRing rg (X t) M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) {P : Analysis.Pres} (hP : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t))
    (hPs : ∀ (l : ℕ) (q : Fin 2), tsupport (P.g l q t) ⊆ Metric.ball (0 : R2) ℓ') (m : Fin 2) :
    ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((vMpres rg xc M X N P m).g l q t) := by
  intro l s
  simp only [vMpres]
  refine ContDiff.sum fun q _ ↦ ?_
  have hv := src_rows_smooth_ring_aux_vSC rg (xc t) hxc (X t) hX M γ CX ℓ' h N hN l (P.g l q t)
      (hP l q) (hPs l q) M m
  exact src_rows_smooth_ring_aux_requad hv.1 hv.2 q s

/-- The frozen packet velocity of a presentation with smooth envelopes has smooth envelopes. -/
private theorem src_rows_smooth_ring_aux_uFrPres (ξ : ℝ → R2) {P : Analysis.Pres} {t : ℝ}
    (hP : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t)) (m : Fin 2) :
    ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((Layer.uFrPres ξ P m).g l q t) := by
  intro l s
  simp only [Layer.uFrPres]
  refine ContDiff.sum fun q _ ↦ ?_
  exact src_rows_smooth_ring_aux_requad (((hP l q).mul contDiff_const).div_const _)
      contDiff_const q s

/-- The model velocity minus its frozen part has smooth envelopes. -/
private theorem src_rows_smooth_ring_aux_wMpres (rg : RingGeom) (xc : ℝ → R2) (t : ℝ)
    (hxc : rg.NodeOK (xc t))
    (X : ℝ → R2 → ℝ) (hX : ContDiff ℝ ∞ (X t)) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseRegimeRing rg (X t) M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (ξ : ℝ → R2) {P : Analysis.Pres}
    (hP : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t))
    (hPs : ∀ (l : ℕ) (q : Fin 2), tsupport (P.g l q t) ⊆ Metric.ball (0 : R2) ℓ') (m : Fin 2) :
    ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((wMpres rg xc M X N ξ P m).g l q t) :=
  src_rows_smooth_ring_aux_add
    (src_rows_smooth_ring_aux_vMpres rg xc t hxc X hX M γ CX ℓ' h N hN hP hPs m)
    (src_rows_smooth_ring_aux_neg (src_rows_smooth_ring_aux_uFrPres ξ hP m))

/-- The piece family at stage `j` is `piece i` for `1 ≤ i ≤ j` and zero for `i = 0` or `i > j`. -/
private theorem src_rows_smooth_ring_aux_pieceFam (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B) (Nprev : ℝ) :
    ∀ j i, (1 ≤ i → i ≤ j → pieceFam Pr p R Nprev j i = piece Pr p R Nprev i) ∧
      (i = 0 ∨ j < i → pieceFam Pr p R Nprev j i = Layer.Pres2.zero) := by
  intro j
  induction j with
  | zero =>
      intro i
      refine ⟨fun h1 h2 ↦ by omega, fun _ ↦ by simp [pieceFam]⟩
  | succ j ih =>
      intro i
      constructor
      · intro h1 h2
        rcases Nat.lt_or_ge j i with hji | hij
        · have hi : i = j + 1 := by omega
          subst hi
          rfl
        · have e : pieceFam Pr p R Nprev (j + 1) i = pieceFam Pr p R Nprev j i := by
            simp [pieceFam, hij]
          rw [e]
          exact (ih i).1 h1 hij
      · intro hi
        rcases hi with hi | hi
        · subst hi
          have e : pieceFam Pr p R Nprev (j + 1) 0 = pieceFam Pr p R Nprev j 0 := by simp [pieceFam]
          rw [e]; exact (ih 0).2 (Or.inl rfl)
        · have h1 : ¬ (i ≤ j) := by omega
          have h2 : i ≠ j + 1 := by omega
          simp [pieceFam, h1, h2]

/-- The components of the Taylor polynomial of the background velocity are smooth. -/
private theorem src_rows_smooth_ring_aux_PMU (B : NodeBackground g) (k : ℕ) (t : ℝ) (i : Fin 2) :
    ContDiff ℝ ∞ (fun x ↦ B.PMU k t x i) := by
  have h0 := Layer.brace_split_aux_taylor k (fun y ↦ B.U t y 0)
  have h1 := Layer.brace_split_aux_taylor k (fun y ↦ B.U t y 1)
  fin_cases i
  · convert h0 using 1; funext x; simp [Layer.Background.PMU, Analysis.taylorTruncVec]
  · convert h1 using 1; funext x; simp [Layer.Background.PMU, Analysis.taylorTruncVec]

/-- Presentation coefficients are supported where the envelopes are. -/
private theorem src_rows_smooth_ring_aux_coef_supp {P : Analysis.Pres} {t : ℝ} {S : Set R2}
    (h : ∀ (l : ℕ) (q : Fin 2), tsupport (P.g l q t) ⊆ S) (l : ℕ) (q : Fin 2) :
    tsupport (Analysis.Pres.coef P l q t) ⊆ S := by
  by_cases hl : l ≤ P.L
  · have : Analysis.Pres.coef P l q t = P.g l q t := by funext x; simp [Analysis.Pres.coef, hl]
    rw [this]; exact h l q
  · have : Analysis.Pres.coef P l q t = 0 := by funext x; simp [Analysis.Pres.coef, hl]
    rw [this, tsupport_eq_empty_iff.2 rfl]; exact empty_subset _

/-- A sum of presentations has envelopes supported in any common support set. -/
private theorem src_rows_smooth_ring_aux_add_supp {P Q : Analysis.Pres} {t : ℝ} {S : Set R2}
    (hP : ∀ (l : ℕ) (q : Fin 2), tsupport (P.g l q t) ⊆ S)
    (hQ : ∀ (l : ℕ) (q : Fin 2), tsupport (Q.g l q t) ⊆ S) :
    ∀ (l : ℕ) (q : Fin 2), tsupport ((Analysis.Pres.add P Q).g l q t) ⊆ S := by
  intro l q
  have e : (Analysis.Pres.add P Q).g l q t = Analysis.Pres.coef P l q t +
      Analysis.Pres.coef Q l q t := by rfl
  rw [e]
  exact (tsupport_add _ _).trans
    (union_subset (src_rows_smooth_ring_aux_coef_supp hP l q)
      (src_rows_smooth_ring_aux_coef_supp hQ l q))

/-- The zero presentation is supported in any set. -/
private theorem src_rows_smooth_ring_aux_zero_supp (t : ℝ) (S : Set R2) :
    ∀ (l : ℕ) (q : Fin 2), tsupport (Analysis.Pres.zero.g l q t) ⊆ S := by
  intro l q
  rw [show Analysis.Pres.zero.g l q t = (0 : R2 → ℝ) from rfl, tsupport_eq_empty_iff.2 rfl]
  exact empty_subset _

/-- A finite sum of presentation pairs has envelopes supported in any common support set. -/
private theorem src_rows_smooth_ring_aux_sum2_supp {F : ℕ → Layer.Pres2} {t : ℝ} {S : Set R2}
    (hF : ∀ i, (∀ (l : ℕ) (q : Fin 2), tsupport ((F i).th.g l q t) ⊆ S) ∧
      (∀ (l : ℕ) (q : Fin 2), tsupport ((F i).om.g l q t) ⊆ S)) :
    ∀ n, (∀ (l : ℕ) (q : Fin 2), tsupport ((Layer.Pres2.sum F n).th.g l q t) ⊆ S) ∧
      (∀ (l : ℕ) (q : Fin 2), tsupport ((Layer.Pres2.sum F n).om.g l q t) ⊆ S)
  | 0 => ⟨src_rows_smooth_ring_aux_zero_supp t S, src_rows_smooth_ring_aux_zero_supp t S⟩
  | n + 1 => by
      have ih := src_rows_smooth_ring_aux_sum2_supp hF n
      exact ⟨src_rows_smooth_ring_aux_add_supp ih.1 (hF n).1,
          src_rows_smooth_ring_aux_add_supp ih.2 (hF n).2⟩

/-- The sources of a ring layer are smooth in space: under the recipe hypotheses, at every time of
the stage, the pieces and the envelopes of every swirl and vorticity row of piece `j` are smooth. -/
theorem src_rows_smooth_ring (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∀ (p : Layer.LayerParams), p.β = β →
      ∀ {κ : ℝ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg →
      ∀ j, 1 ≤ j → ∀ t ∈ Icc B.tIn B.τ,
        (∀ (r : RowGamma) (l : ℕ) (q : Fin 2),
          ContDiff ℝ ∞ ((Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j r).g l q t)) ∧
        (∀ (r : RowOmega) (l : ℕ) (q : Fin 2),
          ContDiff ℝ ∞ ((Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j r).g l q t)) := by
  intro p hp κ g B R K Nprev hH j _ t ht
  have hX : ContDiff ℝ ∞ (R.X t) := src_rows_smooth_ring_aux_X R t
  have hxc : g.NodeOK (B.xc t) := hH.wf.node_ok t ht
  have hph := hH.phase t ht
  have hN : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hH.gauge.N_ge
  set Z := pieceFam Pr p R Nprev j with hZdef
  have hZ : ∀ i, (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((Z i).th.g l q t)) ∧
      (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((Z i).om.g l q t)) ∧
      (∀ (l : ℕ) (q : Fin 2), tsupport ((Z i).th.g l q t) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell)) ∧
      (∀ (l : ℕ) (q : Fin 2), tsupport ((Z i).om.g l q t) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell)) := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ j
    · rw [hZdef, (src_rows_smooth_ring_aux_pieceFam Pr p R Nprev j i).1 hi.1 hi.2]
      have hs := piece_smooth_ring Pr β Cg p hp R K Nprev hH i hi.1 t ht
      have hsu := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
      exact ⟨fun l q ↦ (hs l q).1.1, fun l q ↦ (hs l q).2.1.1,
        fun l q ↦ ((hsu.1 i hi.1 l q).1).trans hsu.2, fun l q ↦
          ((hsu.1 i hi.1 l q).2.1).trans hsu.2⟩
    · have hi' : i = 0 ∨ j < i := by omega
      rw [hZdef, (src_rows_smooth_ring_aux_pieceFam Pr p R Nprev j i).2 hi']
      exact ⟨src_rows_smooth_ring_aux_zero t, src_rows_smooth_ring_aux_zero t,
        src_rows_smooth_ring_aux_zero_supp t _, src_rows_smooth_ring_aux_zero_supp t _⟩
  have hS : ∀ n, (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((sumTo Z n).th.g l q t)) ∧
      (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((sumTo Z n).om.g l q t)) := fun n ↦
    src_rows_smooth_ring_aux_sum2 (F := fun i ↦ Z (i + 1)) (fun i ↦
      ⟨(hZ (i + 1)).1, (hZ (i + 1)).2.1⟩) n
  have hSs : ∀ n, (∀ (l : ℕ) (q : Fin 2), tsupport ((sumTo Z n).th.g l q t) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell)) ∧
      (∀ (l : ℕ) (q : Fin 2), tsupport ((sumTo Z n).om.g l q t) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell)) := fun n ↦
    src_rows_smooth_ring_aux_sum2_supp (F := fun i ↦ Z (i + 1)) (fun i ↦
      ⟨(hZ (i + 1)).2.2.1, (hZ (i + 1)).2.2.2⟩) n
  have hvM : ∀ {P : Analysis.Pres}, (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t)) →
      (∀ (l : ℕ) (q : Fin 2), tsupport (P.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell)) →
      ∀ m, ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((vMpres g B.xc p.M R.X p.N P m).g l q t) :=
    fun hP hPs m ↦ src_rows_smooth_ring_aux_vMpres g B.xc t hxc R.X hX p.M _ _ _ hph p.N hN hP hPs m
  have hwM : ∀ {P : Analysis.Pres}, (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t)) →
      (∀ (l : ℕ) (q : Fin 2), tsupport (P.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell)) →
      ∀ m, ∀ (l : ℕ) (q : Fin 2),
        ContDiff ℝ ∞ ((wMpres g B.xc p.M R.X p.N (R.xi p.N) P m).g l q t) :=
    fun hP hPs m ↦ src_rows_smooth_ring_aux_wMpres g B.xc t hxc R.X hX p.M _ _ _ hph p.N hN
      (R.xi p.N) hP hPs m
  have hPMU := src_rows_smooth_ring_aux_PMU B
  have hTT := Layer.brace_split_aux_taylor
  have aU : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ B.PMU p.M t x i - B.PMU 1 t x i) := fun i ↦
    (hPMU p.M t i).sub (hPMU 1 t i)
  have aTh : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦
      pd i (B.PMTh p.M t) x - pd i (B.PMTh 1 t) x) := fun i ↦
    (contDiff_top_partialDeriv (i := i) (hTT p.M (B.Th t))).sub
      (contDiff_top_partialDeriv (i := i) (hTT 1 (B.Th t)))
  have aOm : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ pd i (B.PMOm p.M t) x) := fun i ↦
    contDiff_top_partialDeriv (i := i) (hTT p.M (B.Om t))
  have aOmR : ContDiff ℝ ∞ (fun x ↦ -B.PMOmOverR p.M t x) := (hTT p.M _).neg
  have aInvR : ContDiff ℝ ∞ (fun x ↦ -B.PMinvR p.M t x) := (hTT p.M _).neg
  have aInvR3 : ContDiff ℝ ∞ (fun x ↦ -B.PMinvR3 p.M t x) := (hTT p.M _).neg
  have aStr : ContDiff ℝ ∞ (fun x ↦ -(B.PMU p.M t x 1 * B.PMinvR p.M t x) -
      B.mu t * (B.PMrcOverR p.M t x - 1)) :=
    ((hPMU p.M t 1).mul (hTT p.M _)).neg.sub (contDiff_const.mul ((hTT p.M _).sub contDiff_const))
  have aKap : ContDiff ℝ ∞ (fun x ↦ B.PMkappa p.M t x - B.kappaC t) :=
    (hTT p.M _).sub contDiff_const
  have aGz : ContDiff ℝ ∞ (fun x ↦ -(B.PMgz p.M t x - B.gz t)) :=
    ((hTT p.M _).sub contDiff_const).neg
  obtain ⟨hZth, hZom, _, hZoms⟩ := hZ j
  constructor
  · intro r
    cases r with
    | G1 =>
        exact src_rows_smooth_ring_aux_add
            (src_rows_smooth_ring_aux_smulFun (aU 0)
              (src_rows_smooth_ring_aux_presGradCoeff hZth 0))
          (src_rows_smooth_ring_aux_smulFun (aU 1) (src_rows_smooth_ring_aux_presGradCoeff hZth 1))
    | G2 => exact src_rows_smooth_ring_aux_zero t
    | G3 =>
        exact src_rows_smooth_ring_aux_add
            (src_rows_smooth_ring_aux_smulFun (aTh 0) (hvM hZom hZoms 0))
          (src_rows_smooth_ring_aux_smulFun (aTh 1) (hvM hZom hZoms 1))
    | G4 =>
        exact src_rows_smooth_ring_aux_add
            (src_rows_smooth_ring_aux_smulFun contDiff_const (hwM hZom hZoms 0))
          (src_rows_smooth_ring_aux_smulFun contDiff_const (hwM hZom hZoms 1))
    | G5 =>
        exact src_rows_smooth_ring_aux_Ppos (src_rows_smooth_ring_aux_add
          (src_rows_smooth_ring_aux_dot (fun m ↦ hvM hZom hZoms m)
            (fun m ↦ src_rows_smooth_ring_aux_presGrad hX p.N (hS j).1 m))
          (src_rows_smooth_ring_aux_dot (fun m ↦ hvM (hS (j - 1)).2 (hSs (j - 1)).2 m)
            (fun m ↦ src_rows_smooth_ring_aux_presGrad hX p.N hZth m)))
    | G6 => exact src_rows_smooth_ring_aux_zero t
    | G7 => exact src_rows_smooth_ring_aux_zero t
  · have hHl : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((Def46r.FtO_Hline B R p.N Z j).g l q t) :=
      src_rows_smooth_ring_aux_add (src_rows_smooth_ring_aux_add
        (src_rows_smooth_ring_aux_smulFun contDiff_const
          (src_rows_smooth_ring_aux_uFrPres _ hZom 0))
        (src_rows_smooth_ring_aux_smulFun contDiff_const
          (src_rows_smooth_ring_aux_uFrPres _ hZom 1)))
        (src_rows_smooth_ring_aux_smulFun contDiff_const
          (src_rows_smooth_ring_aux_uFrPres _ hZom 1))
    have hAd : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((Def46r.FtO_advectBg B R p.N Z j).g l q t) :=
      src_rows_smooth_ring_aux_add (src_rows_smooth_ring_aux_add
        (src_rows_smooth_ring_aux_smulFun (aOm 0) (hvM hZom hZoms 0))
        (src_rows_smooth_ring_aux_smulFun (aOm 1) (hvM hZom hZoms 1)))
        (src_rows_smooth_ring_aux_smulFun aOmR (hvM hZom hZoms 1))
    intro r
    cases r with
    | O1 =>
        exact src_rows_smooth_ring_aux_add
          (src_rows_smooth_ring_aux_smulFun (aU 0)
            (src_rows_smooth_ring_aux_presGradCoeff (src_rows_smooth_ring_aux_omToTrig hZom) 0))
          (src_rows_smooth_ring_aux_smulFun (aU 1)
            (src_rows_smooth_ring_aux_presGradCoeff (src_rows_smooth_ring_aux_omToTrig hZom) 1))
    | O2 => exact src_rows_smooth_ring_aux_zero t
    | O3 => exact hHl
    | O4 => exact src_rows_smooth_ring_aux_add hAd (src_rows_smooth_ring_aux_neg hHl)
    | O5 => exact src_rows_smooth_ring_aux_smulFun aStr (src_rows_smooth_ring_aux_omToTrig hZom)
    | O6 => exact src_rows_smooth_ring_aux_zero t
    | O7 =>
        intro l s
        simp only [Def46r.srcOmega, Def46r.FtO_torqueJet]
        refine ContDiff.sum fun q _ ↦ src_rows_smooth_ring_aux_requad contDiff_const ?_ q s
        exact (aKap.mul ((hZth l q).mul
            (contDiff_const.mul (contDiff_top_partialDeriv (i := 0) hX)))).neg
    | O8 =>
        intro l s
        simp only [Def46r.srcOmega, Def46r.FtO_torqueCurv]
        refine ContDiff.sum fun q _ ↦ src_rows_smooth_ring_aux_requad contDiff_const ?_ q s
        exact (contDiff_const.mul ((hZth l q).mul (contDiff_const.mul
          ((contDiff_top_partialDeriv (i := 0) hX).sub contDiff_const)))).neg
    | O9 =>
        intro l s
        simp only [Def46r.srcOmega, Def46r.FtO_torqueEnv]
        refine ContDiff.sum fun q _ ↦ src_rows_smooth_ring_aux_requad ?_ contDiff_const q s
        exact ((hTT p.M _).mul (contDiff_top_partialDeriv (i := 0) (hZth l q))).neg
    | O10 => exact src_rows_smooth_ring_aux_smulFun contDiff_const hZth
    | O11 => exact src_rows_smooth_ring_aux_smulFun aGz hZth
    | O12 =>
        exact src_rows_smooth_ring_aux_Ppos (src_rows_smooth_ring_aux_add
          (src_rows_smooth_ring_aux_dot (fun m ↦ hvM hZom hZoms m)
            (fun m ↦ src_rows_smooth_ring_aux_presGrad hX p.N
              (src_rows_smooth_ring_aux_omToTrig (hS j).2) m))
          (src_rows_smooth_ring_aux_dot (fun m ↦ hvM (hS (j - 1)).2 (hSs (j - 1)).2 m)
            (fun m ↦ src_rows_smooth_ring_aux_presGrad hX p.N
              (src_rows_smooth_ring_aux_omToTrig hZom) m)))
    | O13 =>
        exact src_rows_smooth_ring_aux_Ppos (src_rows_smooth_ring_aux_smulFun aInvR
          (src_rows_smooth_ring_aux_add
            (src_rows_smooth_ring_aux_mul (hvM hZom hZoms 1)
              (src_rows_smooth_ring_aux_omToTrig (hS j).2))
            (src_rows_smooth_ring_aux_mul (hvM (hS (j - 1)).2 (hSs (j - 1)).2 1)
              (src_rows_smooth_ring_aux_omToTrig hZom))))
    | O14 =>
        exact src_rows_smooth_ring_aux_Ppos (src_rows_smooth_ring_aux_smulFun aInvR3
          (src_rows_smooth_ring_aux_presGrad hX p.N
            (src_rows_smooth_ring_aux_mul hZth
              (src_rows_smooth_ring_aux_add (hS (j - 1)).1 (hS j).1)) 0))
    | O15 => exact src_rows_smooth_ring_aux_zero t
    | O16 => exact src_rows_smooth_ring_aux_zero t

/-- The half-plane `r > 0` of offsets is open, and an offset lies in it exactly when the point lies
in the half-plane of the ring. -/
theorem isOpen_halfPlaneN_and_mem_iff (rg : RingGeom) (xc : R2) :
    IsOpen (halfPlaneN rg xc) ∧ ∀ x, x ∈ halfPlaneN rg xc ↔ xc + x ∈ Ring3D.halfPlane rg.r₀ := by
  constructor
  · have hc : Continuous (fun x : R2 ↦ rg.radN xc x) := by
      unfold RingGeom.radN RingGeom.rad Ring3D.rr
      fun_prop
    exact isOpen_lt continuous_const hc
  · intro x
    change 0 < rg.r₀ + (xc + x) 1 ↔ -rg.r₀ < (xc + x) 1
    constructor <;> intro h <;> linarith

/-- For an admissible node the ball of radius `ℓ' ≤ R₀ / 2` lies in the half-plane `r > 0` of
offsets. -/
private theorem lemma47_quad_pres_bound_ring_aux_ball_half (rg : RingGeom) (xc : R2)
    (hxc : rg.NodeOK xc)
    (ℓ' : ℝ) (hℓ : ℓ' ≤ rg.R₀ / 2) :
    Metric.ball (0 : R2) ℓ' ⊆ halfPlaneN rg xc := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have h2 : ‖xc‖ ≤ rg.R₀ / 2 := hxc
  have h3 : |(xc + x) 1| ≤ ‖xc + x‖ := by
    have := PiLp.norm_apply_le (xc + x) 1
    simpa [Real.norm_eq_abs] using this
  have h4 : ‖xc + x‖ ≤ ‖xc‖ + ‖x‖ := norm_add_le _ _
  have h5 := rg.R₀_le
  have h6 := rg.r₀_pos
  change 0 < rg.r₀ + (xc + x) 1
  have := (abs_le.mp (h3.trans h4)).1
  linarith

/-- The four parts of the packet velocity are smooth and vanish off the support of the envelope. -/
theorem vParts_ring_contDiff_eq_zero_off (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) :
    ∀ i : Fin 2,
      (ContDiff ℝ ∞ (fun x ↦ vParSRing rg xc N l X g K x i) ∧ ∀ y, y ∉ tsupport g →
        vParSRing rg xc N l X g K y i = 0) ∧
      (ContDiff ℝ ∞ (fun x ↦ vParCRing rg xc N l X g K x i) ∧ ∀ y, y ∉ tsupport g →
        vParCRing rg xc N l X g K y i = 0) ∧
      (ContDiff ℝ ∞ (fun x ↦ vPerpSRing rg xc N l X g K x i) ∧ ∀ y, y ∉ tsupport g →
        vPerpSRing rg xc N l X g K y i = 0) ∧
      (ContDiff ℝ ∞ (fun x ↦ vPerpCRing rg xc N l X g K x i) ∧ ∀ y, y ∉ tsupport g →
        vPerpCRing rg xc N l X g K y i = 0) := by
  intro i
  have hℓR : ℓ' ≤ rg.R₀ / 2 :=
    (h.ℓ'_le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hU := (isOpen_halfPlaneN_and_mem_iff rg xc).1
  have hBU := lemma47_quad_pres_bound_ring_aux_ball_half rg xc hxc ℓ' hℓR
  have hsup0 := vParts_ring_eq_zero_of_notMem rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K
  have hA := contDiff_ARing rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K
  have hre : ContDiff ℝ ∞ (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).re) :=
    Complex.reCLM.contDiff.comp hA
  have him : ContDiff ℝ ∞ (fun x ↦ (ARing rg xc N (Layer.phiL l X) g K x).im) :=
    Complex.imCLM.contDiff.comp hA
  have hXs : ContDiff ℝ (⊤ : ℕ∞) X := (abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' h).1
  have hPX : ContDiff ℝ ∞ (perpGrad X) := BoussinesqBlowup.contDiff_perpGrad hXs
  have hPre : ContDiff ℝ ∞ (perpGrad fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) :=
    BoussinesqBlowup.contDiff_perpGrad hre
  have hPim : ContDiff ℝ ∞ (perpGrad fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) :=
    BoussinesqBlowup.contDiff_perpGrad him
  have hrinv : ContDiffOn ℝ ∞ (fun x ↦ (rg.radN xc x)⁻¹) (halfPlaneN rg xc) := by
    have hr : ContDiff ℝ ∞ (fun x : R2 ↦ rg.radN xc x) := by
      unfold RingGeom.radN RingGeom.rad Ring3D.rr
      fun_prop
    exact hr.contDiffOn.inv fun x hx ↦ ne_of_gt hx
  have hcomp : ∀ (F : R2 → R2), ContDiff ℝ ∞ F → ContDiff ℝ ∞ (fun x ↦ F x i) :=
    fun F hF ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp hF
  have hglue : ∀ f : R2 → ℝ, ContDiffOn ℝ ∞ f (halfPlaneN rg xc) → (∀ y, y ∉ tsupport g → f y = 0) →
      ContDiff ℝ ∞ f := fun f hf hz ↦
    Layer.contDiff_of_contDiffOn_tsupport_subset hU hf
      (((Layer.tsupport_subset_tsupport_of_eq_zero hz).trans hsupp).trans hBU)
  have hz1 : ∀ y, y ∉ tsupport g → vParSRing rg xc N l X g K y i = 0 := fun y hy ↦ by cas
  have hz2 : ∀ y, y ∉ tsupport g → vParCRing rg xc N l X g K y i = 0 := fun y hy ↦ by grind
  have hz3 : ∀ y, y ∉ tsupport g → vPerpSRing rg xc N l X g K y i = 0 := fun y hy ↦ by grind
  have hz4 : ∀ y, y ∉ tsupport g → vPerpCRing rg xc N l X g K y i = 0 := fun y hy ↦ by grind
  refine ⟨⟨hglue _ ?_ hz1, hz1⟩, ⟨hglue _ ?_ hz2, hz2⟩, ⟨hglue _ ?_ hz3, hz3⟩,
      ⟨hglue _ ?_ hz4, hz4⟩⟩
  · have e : (fun x ↦ vParSRing rg xc N l X g K x i) =
        fun x ↦ ((rg.radN xc x)⁻¹ * (N * l * (ARing rg xc N (Layer.phiL l X) g K x).re)) *
          (perpGrad X x) i := by
      rfl
    rw [e]
    exact (hrinv.mul (contDiff_const.mul hre).contDiffOn).mul (hcomp _ hPX).contDiffOn
  · have e : (fun x ↦ vParCRing rg xc N l X g K x i) =
        fun x ↦ ((rg.radN xc x)⁻¹ * (N * l * (ARing rg xc N (Layer.phiL l X) g K x).im)) *
          (perpGrad X x) i := by
      rfl
    rw [e]
    exact (hrinv.mul (contDiff_const.mul him).contDiffOn).mul (hcomp _ hPX).contDiffOn
  · have e : (fun x ↦ vPerpSRing rg xc N l X g K x i) =
        fun x ↦ (rg.radN xc x)⁻¹ *
          (perpGrad (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) x) i := by
      rfl
    rw [e]
    exact hrinv.mul (hcomp _ hPim).contDiffOn
  · have e : (fun x ↦ vPerpCRing rg xc N l X g K x i) =
        fun x ↦
          -((rg.radN xc x)⁻¹ * (perpGrad (fun y ↦
            (ARing rg xc N (Layer.phiL l X) g K y).re) x) i) := by
      rfl
    rw [e]
    exact (hrinv.mul (hcomp _ hPre).contDiffOn).neg

/-- Sizes of the four parts of the packet velocity: the parallel parts have `C^i` norm at most
`Cs (γ + CX) ^ es G₁ / N λ ^ i` and the perpendicular parts that times `λ / (N l)`. -/
private theorem lemma47_quad_pres_bound_ring_aux_q_pieces (imax : ℕ) (Cs : ℝ)
    (es : ℕ) (hCs : 0 ≤ Cs)
    (rg : RingGeom) (hst : ∀ (xc : R2), rg.NodeOK xc →
      ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
        EnvHypRing rg g ℓ' G0 lam (N * l) imax →
        ∀ j K : ℕ, j + 2 * K + 1 ≤ imax →
          Layer.cnormV j (vParSRing rg xc N l X g K) ≤
            ENNReal.ofReal (Cs * (γ + CX) ^ es * (G0 / (N * l) * lam ^ j)) ∧
          Layer.cnormV j (vParCRing rg xc N l X g K) ≤
            ENNReal.ofReal (Cs * (γ + CX) ^ es * (G0 / (N * l) * lam ^ j)) ∧
          Layer.cnormV j (vPerpSRing rg xc N l X g K) ≤
            ENNReal.ofReal (Cs * (γ + CX) ^ es * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) ∧
          Layer.cnormV j (vPerpCRing rg xc N l X g K) ≤
            ENNReal.ofReal (Cs * (γ + CX) ^ es * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)))
    (xc : R2) (hxc : rg.NodeOK xc) (X : R2 → ℝ) (Mt : ℕ) (γ CX ℓ' : ℝ)
    (hX : PhaseRegimeRing rg X Mt γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (G₁ lam : ℝ) (hG₁ : 0 ≤ G₁)
    (hE : EnvHypRing rg g ℓ' (G₁ * l) lam (N * l) imax) (m : ℕ) (hm : m + 2 * Mt + 2 ≤ imax) :
    (ContDiff ℝ ∞ (vParSRing rg xc N l X g Mt) ∧ ContDiff ℝ ∞ (vParCRing rg xc N l X g Mt) ∧
      ContDiff ℝ ∞ (vPerpSRing rg xc N l X g Mt) ∧ ContDiff ℝ ∞ (vPerpCRing rg xc N l X g Mt)) ∧
    (∀ x, x ∉ tsupport g → vParSRing rg xc N l X g Mt x = 0 ∧ vParCRing rg xc N l X g Mt x = 0 ∧
      vPerpSRing rg xc N l X g Mt x = 0 ∧ vPerpCRing rg xc N l X g Mt x = 0) ∧
    (∀ i ≤ m, ∀ k : Fin 2,
      Analysis.cn i (fun x ↦ vParSRing rg xc N l X g Mt x k) ≤
        Cs * (γ + CX) ^ es * (G₁ / N) * lam ^ i ∧
      Analysis.cn i (fun x ↦ vParCRing rg xc N l X g Mt x k) ≤
        Cs * (γ + CX) ^ es * (G₁ / N) * lam ^ i ∧
      Analysis.cn i (fun x ↦ vPerpSRing rg xc N l X g Mt x k) ≤
        Cs * (γ + CX) ^ es * (G₁ / N * (lam / (N * l))) * lam ^ i ∧
      Analysis.cn i (fun x ↦ vPerpCRing rg xc N l X g Mt x k) ≤
        Cs * (γ + CX) ^ es * (G₁ / N * (lam / (N * l))) * lam ^ i) := by
  have hγ := hX.one_le_γ
  have hCX := hX.CX_pos
  have hg := hE.smooth
  have hsupp := hE.supp
  have hlam0 : 0 ≤ lam := le_trans (inv_pos.2 rg.r₀_pos).le hE.r0inv_le_lam
  have hv := vParts_ring_contDiff_eq_zero_off rg xc hxc X Mt γ CX ℓ' hX N hN l hl g hg hsupp Mt
  have hParS : ContDiff ℝ ∞ (vParSRing rg xc N l X g Mt) := contDiff_euclidean.2 fun k ↦ (hv k).1.1
  have hParC : ContDiff ℝ ∞ (vParCRing rg xc N l X g Mt) :=
    contDiff_euclidean.2 fun k ↦ (hv k).2.1.1
  have hPerpS : ContDiff ℝ ∞ (vPerpSRing rg xc N l X g Mt) :=
    contDiff_euclidean.2 fun k ↦ (hv k).2.2.1.1
  have hPerpC : ContDiff ℝ ∞ (vPerpCRing rg xc N l X g Mt) :=
    contDiff_euclidean.2 fun k ↦ (hv k).2.2.2.1
  have hsup := vParts_ring_eq_zero_of_notMem rg xc hxc X Mt γ CX ℓ' hX N hN l hl g hg hsupp Mt
  refine ⟨⟨hParS, hParC, hPerpS, hPerpC⟩, hsup, fun i hi k ↦ ?_⟩
  obtain ⟨hPS, hPC, hQS, hQC⟩ := hst xc hxc X Mt γ CX ℓ' hX N hN l hl g _ lam hE i Mt (by omega)
  have hGl : G₁ * l / (N * l) = G₁ / N := by field_simp
  rw [hGl] at hPS hPC hQS hQC
  have hA0 : 0 ≤ Cs * (γ + CX) ^ es * (G₁ / N * lam ^ i) := by positivity
  have hB0 : 0 ≤ Cs * (γ + CX) ^ es * (G₁ / N * (lam / (N * l)) * lam ^ i) := by positivity
  have hcomp_le : ∀ (F : R2 → R2) (r : ℝ), 0 ≤ r → Layer.cnormV i F ≤ ENNReal.ofReal r →
      Analysis.cn i (fun x ↦ F x k) ≤ r := by
    intro F r hr hF
    apply Layer.cn_le_of_cnorm_le hr
    refine le_trans ?_ hF
    unfold Layer.cnormV
    fin_cases k
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hcomp_le _ _ hA0 hPS).trans (le_of_eq (by ring))
  · exact (hcomp_le _ _ hA0 hPC).trans (le_of_eq (by ring))
  · exact (hcomp_le _ _ hB0 hQS).trans (le_of_eq (by ring))
  · exact (hcomp_le _ _ hB0 hQC).trans (le_of_eq (by ring))

/-- Bounds on the combined velocities `vS g₀ - vC g₁` and `vS g₁ + vC g₀` of a mode with two
envelopes, the step of `exists_cnorm_quad_pres_le_ring` that pairs the quadrature slots. -/
theorem paired_slot_velocity_bounds (imax : ℕ) (Cs : ℝ) (es : ℕ) (hCs : 0 ≤ Cs)
    (rg : RingGeom) (hst : ∀ (xc : R2), rg.NodeOK xc →
      ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
        EnvHypRing rg g ℓ' G0 lam (N * l) imax →
        ∀ j K : ℕ, j + 2 * K + 1 ≤ imax →
          Layer.cnormV j (vParSRing rg xc N l X g K) ≤
            ENNReal.ofReal (Cs * (γ + CX) ^ es * (G0 / (N * l) * lam ^ j)) ∧
          Layer.cnormV j (vParCRing rg xc N l X g K) ≤
            ENNReal.ofReal (Cs * (γ + CX) ^ es * (G0 / (N * l) * lam ^ j)) ∧
          Layer.cnormV j (vPerpSRing rg xc N l X g K) ≤
            ENNReal.ofReal (Cs * (γ + CX) ^ es * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) ∧
          Layer.cnormV j (vPerpCRing rg xc N l X g K) ≤
            ENNReal.ofReal (Cs * (γ + CX) ^ es * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)))
    (xc : R2) (hxc : rg.NodeOK xc) (X : R2 → ℝ) (Mt : ℕ) (γ CX ℓ' : ℝ)
    (hX : PhaseRegimeRing rg X Mt γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l) (g₀ g₁ : R2 → ℝ) (G₁ lam : ℝ) (hG₁ : 0 ≤ G₁)
    (hE₀ : EnvHypRing rg g₀ ℓ' (G₁ * l) lam (N * l) imax)
    (hE₁ : EnvHypRing rg g₁ ℓ' (G₁ * l) lam (N * l) imax)
    (m : ℕ) (hm : m + 2 * Mt + 2 ≤ imax) :
    let w0 : R2 → R2 := fun x ↦ vSRing rg xc N l X g₀ Mt x - vCRing rg xc N l X g₁ Mt x
    let w1 : R2 → R2 := fun x ↦ vCRing rg xc N l X g₀ Mt x + vSRing rg xc N l X g₁ Mt x
    let wp0 : R2 → R2 := fun x ↦ vPerpSRing rg xc N l X g₀ Mt x - vPerpCRing rg xc N l X g₁ Mt x
    let wp1 : R2 → R2 := fun x ↦ vPerpCRing rg xc N l X g₀ Mt x + vPerpSRing rg xc N l X g₁ Mt x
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
      Layer.requad 0 (vSRing rg xc N l X g₀ Mt x k) (vCRing rg xc N l X g₀ Mt x k) 0
        + Layer.requad 1 (vSRing rg xc N l X g₁ Mt x k) (vCRing rg xc N l X g₁ Mt x k) 0 =
          w0 x k ∧
      Layer.requad 0 (vSRing rg xc N l X g₀ Mt x k) (vCRing rg xc N l X g₀ Mt x k) 1
        + Layer.requad 1 (vSRing rg xc N l X g₁ Mt x k) (vCRing rg xc N l X g₁ Mt x k) 1 =
          w1 x k) := by
  intro w0 w1 wp0 wp1
  have hγ := hX.one_le_γ
  have hCX := hX.CX_pos
  have hlam1 : 1 ≤ lam := by
    have hℓ1 : ℓ' ≤ 1 := hX.ℓ'_le.trans (min_le_left _ _)
    have h0 : 0 ≤ lam := le_trans (inv_pos.2 rg.r₀_pos).le hE₀.r0inv_le_lam
    nlinarith [hE₀.lam_ell]
  have hratio : lam / (N * l) ≤ 1 := (div_le_one (by positivity)).mpr hE₀.lam_le
  have hBA : Cs * (γ + CX) ^ es * (G₁ / N * (lam / (N * l))) ≤ Cs * (γ + CX) ^ es * (G₁ / N) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc G₁ / N * (lam / (N * l)) ≤ G₁ / N * 1 := by gcongr
      _ = G₁ / N := mul_one _
  obtain ⟨hs, hsupp, hb, hd0, hd1⟩ := Layer.quad_pres_packets_combine (X := X) (lam := lam)
    (PS := fun g ↦ vParSRing rg xc N l X g Mt) (PC := fun g ↦ vParCRing rg xc N l X g Mt)
    (QS := fun g ↦ vPerpSRing rg xc N l X g Mt) (QC := fun g ↦ vPerpCRing rg xc N l X g Mt)
    hBA (zero_le_one.trans hlam1) hE₀.supp hE₁.supp
    (lemma47_quad_pres_bound_ring_aux_q_pieces imax Cs es hCs rg hst xc hxc X Mt γ CX ℓ' hX N
      hN l hl g₀ G₁ lam
      hG₁ hE₀ m hm)
    (lemma47_quad_pres_bound_ring_aux_q_pieces imax Cs es hCs rg hst xc hxc X Mt γ CX ℓ' hX N
      hN l hl g₁ G₁ lam
      hG₁ hE₁ m hm)
    (fun g x ↦ by
      simp only [vParSRing, PiLp.smul_apply, smul_eq_mul]
      linear_combination ((rg.radN xc x)⁻¹ * (N * l * (ARing rg xc N (Layer.phiL l X) g Mt x).re)) *
        Layer.perpGrad_dot_grad_eq_zero X x)
    (fun g x ↦ by
      simp only [vParCRing, PiLp.smul_apply, smul_eq_mul]
      linear_combination ((rg.radN xc x)⁻¹ * (N * l * (ARing rg xc N (Layer.phiL l X) g Mt x).im)) *
        Layer.perpGrad_dot_grad_eq_zero X x)
  refine ⟨hs, hsupp, fun i hi k ↦ ?_, hd0, hd1, fun k x ↦ ?_⟩
  · obtain ⟨b1, b2, b3, b4⟩ := hb i hi k
    exact ⟨b1.trans_eq (by ring), b2.trans_eq (by ring), b3.trans_eq (by ring),
        b4.trans_eq (by ring)⟩
  · unfold Layer.requad
    simp only [ite_true, one_ne_zero, ite_false]
    constructor
    · change vSRing rg xc N l X g₀ Mt x k + -vCRing rg xc N l X g₁ Mt x k =
          (vSRing rg xc N l X g₀ Mt x - vCRing rg xc N l X g₁ Mt x) k
      rw [PiLp.sub_apply]; ring
    · change vCRing rg xc N l X g₀ Mt x k + vSRing rg xc N l X g₁ Mt x k =
          (vCRing rg xc N l X g₀ Mt x + vSRing rg xc N l X g₁ Mt x) k
      rw [PiLp.add_apply]

/-- The quadratic presentation bound on the ring: the model velocity of `P` dotted with the gradient
of `Q` has smooth envelopes with `C^m` norm at most `C (γ + CX) ^ e G1 G2 (L + 1)³ / N λ ^ (m + 1)`,
for presentations with at most `L` modes whose envelopes satisfy the envelope hypotheses with sizes
`G1 l` and `G2`. -/
theorem exists_cnorm_quad_pres_le_ring (rg : RingGeom) : ∀ (m Mt L : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (xc : ℝ → R2) (Xt : ℝ → R2 → ℝ) (t : ℝ), rg.NodeOK (xc t) →
    ∀ (γ CX ℓ' : ℝ), PhaseRegimeRing rg (Xt t) Mt γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (P Q : Analysis.Pres) (G1 G2 lam : ℝ), 0 ≤ G1 → 0 ≤ G2 →
      P.L ≤ L → Q.L ≤ L →
      (∀ s : Fin 2, P.g 0 s t = fun _ ↦ 0) → (∀ s : Fin 2, Q.g 0 s t = fun _ ↦ 0) →
      (∀ l : ℕ, 1 ≤ l → l ≤ P.L → ∀ s : Fin 2,
          EnvHypRing rg (P.g l s t) ℓ' (G1 * l) lam (N * l) (m + 2 * Mt + 2)) →
      (∀ l : ℕ, 1 ≤ l → l ≤ Q.L → ∀ s : Fin 2,
          EnvHypRing rg (Q.g l s t) ℓ' G2 lam (N * l) (m + 2 * Mt + 2)) →
      ∀ (l : ℕ) (s : Fin 2),
        ContDiff ℝ ∞ ((Analysis.Pres.dot (fun q ↦ vMpres rg xc Mt Xt N P q) (fun q ↦
          Layer.presGrad Xt N q Q)).g l s t) ∧
        Analysis.cnorm m ((Analysis.Pres.dot (fun q ↦ vMpres rg xc Mt Xt N P q) (fun q ↦
          Layer.presGrad Xt N q Q)).g l s t) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e *
            (G1 * G2 * ((L : ℝ) + 1) ^ 3 / N * lam ^ (m + 1))) := by
  intro m Mt L
  obtain ⟨Cs, hCs, es, hst⟩ := exists_cnormV_vParts_ring_le rg (m + 2 * Mt + 2)
  set κ : ℝ := (8 * 2 ^ m * ((m : ℝ) + 1) + 8 * 4 ^ m * ((m : ℝ) + 1) ^ 2) * Cs
  refine ⟨2 * κ, by positivity, es + 1, ?_⟩
  intro xc Xt t hxc γ CX ℓ' hX N hN P Q G1 G2 lam hG1 hG2 hPL hQL _ hQ0 hEP hEQ l s
  have hγ := hX.one_le_γ
  have hCX := hX.CX_pos
  obtain ⟨hXsm, hXbd⟩ := abs_iteratedPartialDeriv_phase_le_ring rg (Xt t) Mt γ CX ℓ' hX
  have hN0 : 0 < N := by linarith
  have hUg : ∀ (q : Fin 2) (l₁ : ℕ) (a : Fin 2) (x : R2), (vMpres rg xc Mt Xt N P q).g l₁ a t x =
      ∑ q' : Fin 2, Layer.requad q' ((vSRing rg (xc t) N l₁ (Xt t) (P.g l₁ q' t) Mt x) q)
        ((vCRing rg (xc t) N l₁ (Xt t) (P.g l₁ q' t) Mt x) q) a := fun q l₁ a x ↦ rfl
  have hVg0 : ∀ (q : Fin 2) (l₂ : ℕ) (x : R2), (Layer.presGrad Xt N q Q).g l₂ 0 t x =
      pd q (Q.g l₂ 0 t) x - Q.g l₂ 1 t x * (N * l₂ * pd q (Xt t) x) := fun q l₂ x ↦ rfl
  have hVg1 : ∀ (q : Fin 2) (l₂ : ℕ) (x : R2), (Layer.presGrad Xt N q Q).g l₂ 1 t x =
      pd q (Q.g l₂ 1 t) x + Q.g l₂ 0 t x * (N * l₂ * pd q (Xt t) x) := fun q l₂ x ↦ rfl
  have hU0 : ∀ (q : Fin 2) (a : Fin 2) (x : R2), (vMpres rg xc Mt Xt N P q).g 0 a t x = 0 := by
    intro q a x
    rw [hUg]
    have hz : ∀ q' : Fin 2, vSRing rg (xc t) N 0 (Xt t) (P.g 0 q' t) Mt x = 0 ∧
        vCRing rg (xc t) N 0 (Xt t) (P.g 0 q' t) Mt x = 0 :=
          fun q' ↦ pjw_s_pot_6_auxv_vSC0 rg (xc t) N (Xt t) _ Mt x
    simp only [Fin.sum_univ_two, (hz 0).1, (hz 0).2, (hz 1).1, (hz 1).2, Layer.requad, ite_true,
        one_ne_zero, ite_false,
      neg_zero, PiLp.zero_apply]
    split_ifs <;> simp
  have hV0 : ∀ (q : Fin 2) (b : Fin 2) (x : R2), (Layer.presGrad Xt N q Q).g 0 b t x = 0 := by
    intro q b x
    have hpd : ∀ b', pd q (Q.g 0 b' t) x = 0 := fun b' ↦ by rw [hQ0 b']; simp [pd]
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · rw [hVg0, hpd, hQ0 1]; simp
    · rw [hVg1, hpd, hQ0 0]; simp
  set Pi : Fin 2 → Fin 2 → ℕ → ℕ → R2 → ℝ := fun a b l₁ l₂ x ↦
    (vMpres rg xc Mt Xt N P 0).g l₁ a t x * (Layer.presGrad Xt N 0 Q).g l₂ b t x +
      (vMpres rg xc Mt Xt N P 1).g l₁ a t x * (Layer.presGrad Xt N 1 Q).g l₂ b t x with hPidef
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
    have hlam : 1 ≤ lam := by
      have hE0 := hEP l₁ h1p hl₁ 0
      have hℓ1 : ℓ' ≤ 1 := hX.ℓ'_le.trans (min_le_left _ _)
      have h0 : 0 ≤ lam := le_trans (inv_pos.2 rg.r₀_pos).le hE0.r0inv_le_lam
      nlinarith [hE0.lam_ell]
    obtain ⟨⟨sw0, sw1, swp0, swp1⟩, hsupW, hbW, hpar0, hpar1, hid⟩ :=
      paired_slot_velocity_bounds (m + 2 * Mt + 2) Cs es hCs rg hst (xc t) hxc (Xt t) Mt γ
        CX ℓ' hX N hN l₁ h1p
        (P.g l₁ 0 t) (P.g l₁ 1 t) G1 lam hG1 (hEP l₁ h1p hl₁ 0) (hEP l₁ h1p hl₁ 1) m le_rfl
    have hQd : ∀ b' : Fin 2, ContDiff ℝ ∞ (Q.g l₂ b' t) ∧ tsupport (Q.g l₂ b' t) ⊆
        Metric.ball (0 : R2) ℓ' ∧
        ∀ i ≤ m + 1, Analysis.cn i (Q.g l₂ b' t) ≤ G2 * lam ^ i := by
      intro b'
      have hE := hEQ l₂ h2p hl₂ b'
      refine ⟨hE.smooth, hE.supp, fun i hi ↦ ?_⟩
      exact Layer.cn_le_of_cnorm_le (by positivity) (hE.bound i (by omega))
    set Bw : ℝ := 4 * Cs * (γ + CX) ^ es * (G1 / N)
    set Bp : ℝ := 2 * Cs * (γ + CX) ^ es * (G1 / N * (lam / (N * l₁)))
    have hBw0 : 0 ≤ Bw := by positivity
    have hBp0 : 0 ≤ Bp := by positivity
    have harith := Layer.quad_bound_arith m L l₁ l₂ N lam G1 G2 Cs (γ + CX) γ CX es
        hN0 hlam hG1 hG2
      hCs rfl hγ hCX h1p (hl₂.trans hQL)
    have hUW : ∀ (k : Fin 2) (x : R2),
        (vMpres rg xc Mt Xt N P k).g l₁ 0 t x =
          (vSRing rg (xc t) N l₁ (Xt t) (P.g l₁ 0 t) Mt x -
            vCRing rg (xc t) N l₁ (Xt t) (P.g l₁ 1 t) Mt x) k ∧
        (vMpres rg xc Mt Xt N P k).g l₁ 1 t x =
          (vCRing rg (xc t) N l₁ (Xt t) (P.g l₁ 0 t) Mt x +
            vSRing rg (xc t) N l₁ (Xt t) (P.g l₁ 1 t) Mt x) k := by
      intro k x
      obtain ⟨e0, e1⟩ := hid k x
      rw [hUg, hUg, Fin.sum_univ_two, Fin.sum_univ_two]
      exact ⟨e0, e1⟩
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · obtain ⟨hh, hhs, hhb⟩ := hQd 0
      obtain ⟨hh', hh's, hh'b⟩ := hQd 1
      have hcore := Layer.cnorm_velocity_dot_grad_le (Xt t) γ CX ℓ' hγ hCX hXsm hXbd m N l₂ lam
          G2 Bw Bp (-1) hN0.le hlam
        hG2 hBw0 hBp0 (by norm_num) _ _ hh hh' hhs hh's hhb hh'b _ _ sw0 swp0 (fun k ↦ (hsupW k).1)
        (fun k ↦ (hsupW k).2.2.1) (fun i hi k ↦ (hbW i hi k).1)
          (fun i hi k ↦ (hbW i hi k).2.2.1) hpar0
      have hfun : Pi 0 0 l₁ l₂ = fun x ↦ ∑ k : Fin 2,
          (vSRing rg (xc t) N l₁ (Xt t) (P.g l₁ 0 t) Mt x -
            vCRing rg (xc t) N l₁ (Xt t) (P.g l₁ 1 t) Mt x) k *
            (pd k (Q.g l₂ 0 t) x + (-1) * (Q.g l₂ 1 t x * (N * ↑l₂ * pd k (Xt t) x))) := by
        funext x; rw [hPidef, Fin.sum_univ_two]
        simp only [(hUW 0 x).1, (hUW 1 x).1, hVg0]; ring
      rw [hfun]
      exact ⟨hcore.1, hcore.2.trans (ENNReal.ofReal_le_ofReal harith)⟩
    · obtain ⟨hh, hhs, hhb⟩ := hQd 1
      obtain ⟨hh', hh's, hh'b⟩ := hQd 0
      have hcore := Layer.cnorm_velocity_dot_grad_le (Xt t) γ CX ℓ' hγ hCX hXsm hXbd m N l₂ lam
          G2 Bw Bp 1 hN0.le hlam
        hG2 hBw0 hBp0 (by norm_num) _ _ hh hh' hhs hh's hhb hh'b _ _ sw0 swp0 (fun k ↦ (hsupW k).1)
        (fun k ↦ (hsupW k).2.2.1) (fun i hi k ↦ (hbW i hi k).1)
          (fun i hi k ↦ (hbW i hi k).2.2.1) hpar0
      have hfun : Pi 0 1 l₁ l₂ = fun x ↦ ∑ k : Fin 2,
          (vSRing rg (xc t) N l₁ (Xt t) (P.g l₁ 0 t) Mt x -
            vCRing rg (xc t) N l₁ (Xt t) (P.g l₁ 1 t) Mt x) k *
            (pd k (Q.g l₂ 1 t) x + 1 * (Q.g l₂ 0 t x * (N * ↑l₂ * pd k (Xt t) x))) := by cas
      rw [hfun]
      exact ⟨hcore.1, hcore.2.trans (ENNReal.ofReal_le_ofReal harith)⟩
    · obtain ⟨hh, hhs, hhb⟩ := hQd 0
      obtain ⟨hh', hh's, hh'b⟩ := hQd 1
      have hcore := Layer.cnorm_velocity_dot_grad_le (Xt t) γ CX ℓ' hγ hCX hXsm hXbd m N l₂ lam
          G2 Bw Bp (-1) hN0.le hlam
        hG2 hBw0 hBp0 (by norm_num) _ _ hh hh' hhs hh's hhb hh'b _ _ sw1 swp1
          (fun k ↦ (hsupW k).2.1)
        (fun k ↦ (hsupW k).2.2.2) (fun i hi k ↦ (hbW i hi k).2.1)
          (fun i hi k ↦ (hbW i hi k).2.2.2) hpar1
      have hfun : Pi 1 0 l₁ l₂ = fun x ↦ ∑ k : Fin 2,
          (vCRing rg (xc t) N l₁ (Xt t) (P.g l₁ 0 t) Mt x +
            vSRing rg (xc t) N l₁ (Xt t) (P.g l₁ 1 t) Mt x) k *
            (pd k (Q.g l₂ 0 t) x + (-1) * (Q.g l₂ 1 t x * (N * ↑l₂ * pd k (Xt t) x))) := by
        funext x; rw [hPidef, Fin.sum_univ_two]
        simp only [(hUW 0 x).2, (hUW 1 x).2, hVg0]; ring
      rw [hfun]
      exact ⟨hcore.1, hcore.2.trans (ENNReal.ofReal_le_ofReal harith)⟩
    · obtain ⟨hh, hhs, hhb⟩ := hQd 1
      obtain ⟨hh', hh's, hh'b⟩ := hQd 0
      have hcore := Layer.cnorm_velocity_dot_grad_le (Xt t) γ CX ℓ' hγ hCX hXsm hXbd m N l₂ lam
          G2 Bw Bp 1 hN0.le hlam
        hG2 hBw0 hBp0 (by norm_num) _ _ hh hh' hhs hh's hhb hh'b _ _ sw1 swp1
          (fun k ↦ (hsupW k).2.1)
        (fun k ↦ (hsupW k).2.2.2) (fun i hi k ↦ (hbW i hi k).2.1)
          (fun i hi k ↦ (hbW i hi k).2.2.2) hpar1
      have hfun : Pi 1 1 l₁ l₂ = fun x ↦ ∑ k : Fin 2,
          (vCRing rg (xc t) N l₁ (Xt t) (P.g l₁ 0 t) Mt x +
            vSRing rg (xc t) N l₁ (Xt t) (P.g l₁ 1 t) Mt x) k *
            (pd k (Q.g l₂ 1 t) x + 1 * (Q.g l₂ 0 t x * (N * ↑l₂ * pd k (Xt t) x))) := by cas
      rw [hfun]
      exact ⟨hcore.1, hcore.2.trans (ENNReal.ofReal_le_ofReal harith)⟩
  exact (Layer.pres_dot_g_cnorm_le (fun q ↦ vMpres rg xc Mt Xt N P q) (fun q ↦
      Layer.presGrad Xt N q Q) rfl rfl
    hPL hQL hPi l s).imp id fun h ↦ h.trans_eq (congrArg ENNReal.ofReal (by rw [hcb]; ring))

/-- The envelopes of every piece `i` satisfy `EnvHypRing` with radius `γ* ℓ`, frequency `N ^ (2β)`
and sizes from the envelope bound. -/
theorem row_G3_aux_envHyp (rg : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg →
      ∀ (C₀ : ℝ) (i mtop : ℕ), 1 ≤ i → ∀ s ∈ Icc B.tIn B.τ,
      (∀ m ≤ mtop, EnvBoundAt (pieces Pr p R Nprev) p κ B R C₀ i m s) →
      ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
        EnvHypRing rg ((piece Pr p R Nprev i).th.g l q s) (p.gammaStar * p.ell)
          (max 0 (C₀ * Real.log p.N ^ C₀ * envScale p R i s)) (p.N ^ (2 * p.β)) (p.N * l) mtop ∧
        EnvHypRing rg ((piece Pr p R Nprev i).om.g l q s) (p.gammaStar * p.ell)
          (max 0 (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R i s))) (p.N ^ (2 * p.β))
            (p.N * l) mtop := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨N₀, hN₀⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by linarith)
  refine ⟨N₀, fun p hpβ hpN κ B R K Nprev hH C₀ i mtop hi s hs hE l hl q ↦ ?_⟩
  have hwf := hH.wf
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hγ1 : 1 ≤ p.gammaStar := (hH.phase B.tIn htIn).one_le_γ
  have hβ1 : 2 * p.β ≤ 1 := by linarith [p.β_le]
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hr0 : rg.r₀⁻¹ ≤ p.N ^ (2 * p.β) := by
    have h1 : rg.r₀⁻¹ ≤ p.gauge Cg := hH.r0_gauge.2
    have h2 : p.gauge Cg ≤ p.N ^ (2 * p.β) := by
      have := hN₀ p.N hpN
      rw [one_mul, ← hpβ] at this
      exact this
    exact h1.trans h2
  have hlamle : p.N ^ (2 * p.β) ≤ p.N * l := by
    calc p.N ^ (2 * p.β) ≤ p.N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hβ1
      _ = p.N * 1 := by rw [Real.rpow_one, mul_one]
      _ ≤ p.N * l := mul_le_mul_of_nonneg_left hl1 hNpos.le
  have hlamell : 1 ≤ p.N ^ (2 * p.β) * (p.gammaStar * p.ell) := by
    have : p.N ^ (2 * p.β) * p.ell = 1 := by
      unfold Layer.LayerParams.ell
      rw [← Real.rpow_add hNpos]; simp
    calc (1 : ℝ) ≤ p.gammaStar := hγ1
      _ = p.N ^ (2 * p.β) * p.ell * p.gammaStar := by rw [this, one_mul]
      _ = p.N ^ (2 * p.β) * (p.gammaStar * p.ell) := by ring
  have hlamPow : ∀ i' : ℕ, Layer.lamPow p i' = (p.N ^ (2 * p.β)) ^ i' := fun i' ↦ by
    rw [Layer.lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  obtain ⟨⟨hs1, -⟩, ⟨hs2, -⟩, -, -⟩ := piece_smooth_ring Pr β Cg p hpβ R K Nprev hH i hi s hs l q
  obtain ⟨hsub, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH s hs
  obtain ⟨u1, u2, -, -⟩ := hsub i hi l q
  constructor
  · refine ⟨hs1, u1.trans hball, le_max_left _ _, hr0, hlamle, hlamell, fun i' hi' ↦ ?_⟩
    have hb := ((hE i' hi') l q).1
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hlamPow]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · refine ⟨hs2, u2.trans hball, le_max_left _ _, hr0, hlamle, hlamell, fun i' hi' ↦ ?_⟩
    have hb := ((hE i' hi') l q).2
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hlamPow]
    calc B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R i s * (p.N ^ (2 * p.β)) ^ i')
        = (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R i s)) *
          (p.N ^ (2 * p.β)) ^ i' := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The `sin` and `cos` velocity coefficients of one envelope are smooth with `C^i` norm at most
`C (γ + CX) ^ e G0 / (N l) λ ^ i`. -/
private theorem row_G3_aux_vM (rg : RingGeom) (imax : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHypRing rg g ℓ' G0 lam (N * l) imax →
      ∀ (i : ℕ), i + 2 * M + 1 ≤ imax → ∀ (m : Fin 2),
        (ContDiff ℝ ∞ (fun x ↦ vSRing rg xc N l X g M x m) ∧
          Analysis.cnorm i (fun x ↦ vSRing rg xc N l X g M x m) ≤
            ENNReal.ofReal (C * (γ + CX) ^ e' * (G0 / (N * l) * lam ^ i))) ∧
        (ContDiff ℝ ∞ (fun x ↦ vCRing rg xc N l X g M x m) ∧
          Analysis.cnorm i (fun x ↦ vCRing rg xc N l X g M x m) ≤
            ENNReal.ofReal (C * (γ + CX) ^ e' * (G0 / (N * l) * lam ^ i))) := by
  obtain ⟨C, hC0, e', hsb⟩ := exists_cnormV_vParts_ring_le rg imax
  refine ⟨2 * C, by positivity, e', ?_⟩
  intro xc hxc X M γ CX ℓ' hP N hN l hl g G0 lam hE i hi m
  obtain ⟨h1, h2, h3, h4⟩ := hsb xc hxc X M γ CX ℓ' hP N hN l hl g G0 lam hE i M hi
  obtain ⟨c1, c2, c3, c4⟩ :=
    displacedSiteJets_ring_pieces_aux rg xc hxc X M γ CX ℓ' hP N hN l hl g hE.smooth hE.supp M m
  have hγ : 0 ≤ γ + CX := by linarith [hP.one_le_γ, hP.CX_pos]
  have hNl : 0 < N * l := mul_pos (by linarith) (by exact_mod_cast hl)
  have hlam0 : 0 ≤ lam := le_trans (inv_nonneg.2 rg.r₀_pos.le) hE.r0inv_le_lam
  have hq : lam / (N * l) ≤ 1 := (div_le_one hNl).2 hE.lam_le
  have hB0 : 0 ≤ C * (γ + CX) ^ e' * (G0 / (N * l) * lam ^ i) := by
    have := hE.G0_nonneg; positivity
  have hperp : C * (γ + CX) ^ e' * (G0 / (N * l) * (lam / (N * l)) * lam ^ i) ≤
      C * (γ + CX) ^ e' * (G0 / (N * l) * lam ^ i) := by nlinarith
  have comp : ∀ (v : R2 → R2) (k : Fin 2), Analysis.cnorm i (fun x ↦ v x k) ≤ Layer.cnormV i v := by
    intro v k; fin_cases k
    · exact le_max_left _ _
    · exact le_max_right _ _
  have eS : (fun x ↦ vSRing rg xc N l X g M x m) =
      fun x ↦ vParSRing rg xc N l X g M x m + vPerpSRing rg xc N l X g M x m := by rfl
  have eC : (fun x ↦ vCRing rg xc N l X g M x m) =
      fun x ↦ vParCRing rg xc N l X g M x m + vPerpCRing rg xc N l X g M x m := by rfl
  have e2 : ENNReal.ofReal (2 * C * (γ + CX) ^ e' * (G0 / (N * l) * lam ^ i)) =
      ENNReal.ofReal (C * (γ + CX) ^ e' * (G0 / (N * l) * lam ^ i)) +
        ENNReal.ofReal (C * (γ + CX) ^ e' * (G0 / (N * l) * lam ^ i)) := by
    rw [← ENNReal.ofReal_add hB0 hB0]; ring_nf
  refine ⟨⟨by rw [eS]; exact c1.add c3, ?_⟩, ⟨by rw [eC]; exact c2.add c4, ?_⟩⟩
  · rw [eS, e2]
    refine (Analysis.cnorm_add_le (c1.of_le (by exact_mod_cast le_top))
        (c3.of_le (by exact_mod_cast le_top))).trans ?_
    exact add_le_add ((comp _ m).trans h1)
        (((comp _ m).trans h3).trans (ENNReal.ofReal_le_ofReal hperp))
  · rw [eC, e2]
    refine (Analysis.cnorm_add_le (c2.of_le (by exact_mod_cast le_top))
        (c4.of_le (by exact_mod_cast le_top))).trans ?_
    exact add_le_add ((comp _ m).trans h2)
        (((comp _ m).trans h4).trans (ENNReal.ofReal_le_ofReal hperp))

/-- The model velocity of a presentation has smooth envelopes with `C^i` norm at most
`C (γ + CX) ^ e G0 / (N l) λ ^ i`. -/
theorem row_G3_aux_vMpres (rg : RingGeom) (imax : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
    ∀ (xc : ℝ → R2) (t : ℝ), rg.NodeOK (xc t) →
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg (X t) M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (P : Analysis.Pres) (l : ℕ), 1 ≤ l → ∀ (G0 lam : ℝ),
      (∀ q : Fin 2, EnvHypRing rg (P.g l q t) ℓ' G0 lam (N * l) imax) →
      ∀ (i : ℕ), i + 2 * M + 1 ≤ imax → ∀ (m s : Fin 2),
        ContDiff ℝ ∞ ((vMpres rg xc M X N P m).g l s t) ∧
        Analysis.cnorm i ((vMpres rg xc M X N P m).g l s t) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e' * (G0 / (N * l) * lam ^ i)) := by
  obtain ⟨C, hC0, e', hv⟩ := row_G3_aux_vM rg imax
  refine ⟨2 * C, by positivity, e', ?_⟩
  intro xc t hxc X M γ CX ℓ' hP N hN P l hl G0 lam hE i hi m s
  have hq := fun q ↦ hv (xc t) hxc (X t) M γ CX ℓ' hP N hN l hl (P.g l q t) G0 lam (hE q) i hi m
  have hlam0 : 0 ≤ lam := le_trans (inv_nonneg.2 rg.r₀_pos.le) (hE 0).r0inv_le_lam
  have hγ : 0 ≤ γ + CX := by linarith [hP.one_le_γ, hP.CX_pos]
  have hB0 : 0 ≤ C * (γ + CX) ^ e' * (G0 / (N * l) * lam ^ i) := by
    have := (hE 0).G0_nonneg; positivity
  have e2 : ENNReal.ofReal (2 * C * (γ + CX) ^ e' * (G0 / (N * l) * lam ^ i)) =
      ENNReal.ofReal (C * (γ + CX) ^ e' * (G0 / (N * l) * lam ^ i)) +
        ENNReal.ofReal (C * (γ + CX) ^ e' * (G0 / (N * l) * lam ^ i)) := by
    rw [← ENNReal.ofReal_add hB0 hB0]; ring_nf
  have e : (vMpres rg xc M X N P m).g l s t = fun x ↦ ∑ q : Fin 2,
      Layer.requad q ((vSRing rg (xc t) N l (X t) (P.g l q t) M x) m)
        ((vCRing rg (xc t) N l (X t) (P.g l q t) M x) m) s := rfl
  rw [e, e2]
  fin_cases s
  · simp only [Fin.sum_univ_two, Layer.requad, Fin.isValue, ite_true, ite_false,
      show ((1 : Fin 2) = 0) = False by decide]
    refine ⟨(hq 0).1.1.add (hq 1).2.1.neg, ?_⟩
    refine (Analysis.cnorm_add_le ((hq 0).1.1.of_le (by exact_mod_cast le_top))
      ((hq 1).2.1.neg.of_le (by exact_mod_cast le_top))).trans ?_
    exact add_le_add (hq 0).1.2 ((Layer.cnorm_neg_le hB0 (hq 1).2.2).trans le_rfl)
  · simp only [Fin.sum_univ_two, Layer.requad, Fin.isValue, ite_true, ite_false,
      show ((1 : Fin 2) = 0) = False by decide]
    refine ⟨(hq 0).2.1.add (hq 1).1.1, ?_⟩
    exact (Analysis.cnorm_add_le ((hq 0).2.1.of_le (by exact_mod_cast le_top))
      ((hq 1).1.1.of_le (by exact_mod_cast le_top))).trans (add_le_add (hq 0).2.2 (hq 1).1.2)

/-- A field jointly smooth on `[a, b] × V`, with `V` open and containing the closed ball of radius
`2 ρ`, agrees on the ball of radius `ρ` with a field jointly smooth on `[a, b] × R2`. -/
theorem recipe_iterHyp_s_pot_6_aux_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b ρ : ℝ} {V : Set R2} (hV : IsOpen V)
    (hρ : 0 < ρ) (hρV : Metric.closedBall (0 : R2) (2 * ρ) ⊆ V) (F : ℝ → R2 → E)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ V)) :
    ∃ Ft : ℝ → R2 → E, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ft z.1 z.2) (Icc a b ×ˢ univ) ∧
      ∀ t, ∀ x ∈ Metric.ball (0 : R2) ρ, Ft t x = F t x := by
  let χ : ContDiffBump (0 : R2) := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  refine ⟨fun t x ↦ χ x • F t x, ?_, fun t x hx ↦ ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    rintro ⟨t, x⟩ ⟨_, -⟩
    by_cases hx : x ∈ V
    · refine ⟨univ ×ˢ V, isOpen_univ.prod hV, ⟨mem_univ _, hx⟩, ?_⟩
      have hs : (Icc a b ×ˢ univ) ∩ (univ ×ˢ V) = Icc a b ×ˢ V := by grind
      rw [hs]
      exact ((χ.contDiff.comp contDiff_snd).contDiffOn).smul hF
    · have hxs : x ∉ tsupport χ := fun h ↦ hx (hρV (by rw [χ.tsupport_eq] at h; simpa [χ] using h))
      refine ⟨univ ×ˢ (tsupport χ)ᶜ, isOpen_univ.prod (isClosed_tsupport _).isOpen_compl,
          ⟨mem_univ _, hxs⟩, ?_⟩
      refine (contDiffOn_const (c := (0 : E))).congr fun z hz ↦ ?_
      have : χ z.2 = 0 := image_eq_zero_of_notMem_tsupport hz.2.2
      simp [this]
  · change χ x • F t x = F t x
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_smul]

end Layer
end Ring
end EulerBlowup
