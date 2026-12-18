/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.Products
import EulerBlowup.Layer.Velocity.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import PDE.Analysis.Normed.PiLp.CompareExp

public import EulerBlowup.Layer.NodeJets.NormalVelocity

/-!
# Displaced site jets of a ring packet

`displacedSiteJets_ring` proves all the bounds of `DisplacedSiteJets` for a packet in the ring
phase regime with constants polynomial in `γ + CX`. The packet and the components of its velocity
are smooth with `C^n` norms of order `(N l) ^ n` (`displacedSiteJets_ring_scal_cn_aux`,
`displacedSiteJets_ring_vK_cn_aux`), mean value bounds give the variation from the node, and the
velocity at the node is bounded explicitly (`displacedSiteJets_ring_nodebound_aux`). The tower
reads these jets at nodes that drift slightly from the point where a layer is centred (book chapter
15, "Layers around a moving node"). `DisplacedSiteJets` and the normal velocity bound are in
`EulerBlowup.Layer.NodeJets.NormalVelocity`.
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

/-- If all iterated partial derivatives of order `n` at `x` are at most `A`, the `n`-th Fréchet
derivative there has norm at most `2 ^ n A`. -/
private theorem displacedSiteJets_ring_bridge_aux (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f) (x : R2)
    (n : ℕ) (A : ℝ)
    (h : ∀ w : List (Fin 2), w.length = n → |iteratedPartialDeriv w f x| ≤ A) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ 2 ^ n * A := by
  have hb := (BoussinesqBlowup.iteratedFDeriv_iterPartial f hf x).2 n
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : Nonempty {w : List (Fin 2) // w.length = n} := ⟨⟨List.replicate n 0, by simp⟩⟩
  refine ciSup_le fun w ↦ ?_
  exact h w.val w.property

/-- Mean value bound: the `n`-th derivative moves by at most `C |δ|` from 0 to `δ` when the
`(n + 1)`-th derivative is bounded by `C` everywhere. -/
private theorem displacedSiteJets_ring_mv_aux (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f) (n : ℕ) (C : ℝ)
    (h : ∀ y : R2, ‖iteratedFDeriv ℝ (n + 1) f y‖ ≤ C) (δ : R2) :
    ‖iteratedFDeriv ℝ n f δ - iteratedFDeriv ℝ n f 0‖ ≤ C * ‖δ‖ := by
  have hd : ∀ y ∈ (Set.univ : Set R2), DifferentiableAt ℝ (iteratedFDeriv ℝ n f) y := fun y _ ↦
    (hf.differentiable_iteratedFDeriv (m := n) (by exact_mod_cast ENat.natCast_lt_top n)) y
  have hb : ∀ y ∈ (Set.univ : Set R2), ‖fderiv ℝ (iteratedFDeriv ℝ n f) y‖ ≤ C := fun y _ ↦ by
    rw [norm_fderiv_iteratedFDeriv]; exact h y
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le hd hb (Set.mem_univ 0) (Set.mem_univ δ)
  simpa using this

/-- Gradient of the packet at the node: `cos ϑ ∇g(0) - sin ϑ g(0) l N ∇X(0)`, using `X(0) = 0`. -/
private theorem displacedSiteJets_ring_grad_aux (X g : R2 → ℝ) (hX : Differentiable ℝ X)
    (hg : Differentiable ℝ g)
    (hX0 : X 0 = 0) (N : ℝ) (l : ℕ) (ϑ : ℝ) :
    Layer.gradV (Layer.packet N l X ϑ g) 0 =
      Real.cos ϑ • Layer.gradV g 0 - (Real.sin ϑ * g 0 * ((l : ℝ) * N)) • Layer.gradV X 0 := by
  have hΦ : HasFDerivAt (fun x ↦ Layer.phaseΦ N l X ϑ x) (N • ((l : ℝ) • fderiv ℝ X 0)) 0 := by
    unfold Layer.phaseΦ Layer.phiL
    exact (((hX 0).hasFDerivAt.const_mul (l : ℝ)).const_mul N).add_const ϑ
  have hΦ0 : Layer.phaseΦ N l X ϑ 0 = ϑ := by unfold Layer.phaseΦ Layer.phiL; rw [hX0]; ring
  have hcos : HasFDerivAt (fun x ↦ Real.cos (Layer.phaseΦ N l X ϑ x))
      (-Real.sin (Layer.phaseΦ N l X ϑ 0) • (N • ((l : ℝ) • fderiv ℝ X 0))) 0 :=
    (Real.hasDerivAt_cos _).comp_hasFDerivAt 0 hΦ
  have hp : HasFDerivAt (Layer.packet N l X ϑ g)
      (g 0 • (-Real.sin (Layer.phaseΦ N l X ϑ 0) • (N • ((l : ℝ) • fderiv ℝ X 0))) +
        Real.cos (Layer.phaseΦ N l X ϑ 0) • fderiv ℝ g 0) 0 := by
    unfold Layer.packet; exact (hg 0).hasFDerivAt.mul hcos
  have hpd : ∀ i, pd i (Layer.packet N l X ϑ g) 0 =
      Real.cos ϑ * pd i g 0 - Real.sin ϑ * g 0 * ((l : ℝ) * N) * pd i X 0 := by
    intro i
    unfold pd
    rw [hp.fderiv, hΦ0]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  unfold Layer.gradV
  rw [hpd 0, hpd 1]
  ext j
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A function smooth on an open set agrees near each of its points with a globally smooth function.
-/
private theorem displacedSiteJets_ring_loc_aux {F : R2 → ℝ} {U : Set R2} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U)
    {δ : R2} (hδ : δ ∈ U) :
    ∃ G : R2 → ℝ, ContDiff ℝ ∞ G ∧ ∃ V : Set R2, IsOpen V ∧ δ ∈ V ∧ V ⊆ U ∧ ∀ y ∈ V, G y = F y := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU δ hδ
  let χ : ContDiffBump δ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun y ↦ χ y * F y, ?_, Metric.ball δ (ε / 4), Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity),
    (Metric.ball_subset_ball (by linarith)).trans hball, fun y hy ↦ ?_⟩
  · refine Layer.contDiff_of_contDiffOn_tsupport_subset (U := U) hU
        (χ.contDiff.contDiffOn.mul hF) ?_
    refine (tsupport_mul_subset_left (f := fun y ↦ χ y) (g := F)).trans ?_
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hball
  · have h1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp only [h1, one_mul]

/-- Functions that agree on an open neighbourhood of `δ` have the same jets at `δ`. -/
private theorem displacedSiteJets_ring_locjet_aux {F G : R2 → ℝ} {V : Set R2} (hV : IsOpen V)
    (hGF : ∀ y ∈ V, G y = F y)
    {δ : R2} (hδ : δ ∈ V) :
    (∀ w : List (Fin 2), iteratedPartialDeriv w G δ = iteratedPartialDeriv w F δ) ∧
      ∀ n : ℕ, iteratedFDeriv ℝ n G δ = iteratedFDeriv ℝ n F δ := by
  refine ⟨fun w ↦ Layer.iteratedPartialDeriv_congr_of_eqOn hV hGF w δ hδ, fun n ↦ ?_⟩
  have hev : G =ᶠ[nhds δ] F := Filter.eventually_of_mem (hV.mem_nhds hδ) hGF
  exact (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev n).self_of_nhds

/-- Multiplying by `1 / r` keeps a function supported in the ball of radius `ℓ' ≤ R₀ / 2` smooth
with the same support. -/
private theorem displacedSiteJets_ring_weight_aux (rg : RingGeom) (xc : R2)
    (hxc : rg.NodeOK xc) {ℓ' : ℝ}
    (hℓR : ℓ' ≤ rg.R₀ / 2) {F : R2 → ℝ} (hF : ContDiff ℝ ∞ F)
    (hsupp : tsupport F ⊆ Metric.ball (0 : R2) ℓ') :
    ContDiff ℝ ∞ (fun x ↦ (rg.radN xc x)⁻¹ * F x) ∧ tsupport (fun x ↦ (rg.radN xc x)⁻¹ * F x) ⊆
      tsupport F := by
  obtain ⟨ρ, hρs, hρV, -⟩ := exists_smooth_inv_radN rg xc hxc
  have hR := rg.R₀_pos
  have heq : (fun x ↦ (rg.radN xc x)⁻¹ * F x) = fun x ↦ ρ x * F x := by
    funext y
    by_cases hFy : F y = 0
    · rw [hFy, mul_zero, mul_zero]
    · have hy : y ∈ Metric.ball (0 : R2) (3 / 4 * rg.R₀) :=
        (hsupp.trans (Metric.ball_subset_ball (by linarith)))
          (subset_tsupport _ (Function.mem_support.2 hFy))
      rw [hρV y hy]
  rw [heq]
  exact ⟨hρs.mul hF, tsupport_mul_subset_right (f := ρ) (g := F)⟩

/-- The components of the perpendicular gradient of a smooth function are smooth and supported in
its support. -/
theorem displacedSiteJets_ring_perp_smooth_aux {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (fun x ↦ (perpGrad f x) i) ∧ tsupport (fun x ↦ (perpGrad f x) i) ⊆ tsupport f := by
  have heq : (fun x ↦ (perpGrad f x) i) = fun x ↦
      -(pd 1 f x) * (e 0 : R2) i + pd 0 f x * (e 1 : R2) i := by
    rfl
  rw [heq]
  refine ⟨((contDiff_top_partialDeriv (i := 1) hf).neg.mul contDiff_const).add
    ((contDiff_top_partialDeriv (i := 0) hf).mul contDiff_const),
      Layer.tsupport_subset_tsupport_of_eq_zero fun y hy ↦ ?_⟩
  have h0 : pd 0 f y = 0 := Layer.iteratedPartialDeriv_eq_zero_of_notMem (F := f) le_rfl [0] hy
  have h1 : pd 1 f y = 0 := Layer.iteratedPartialDeriv_eq_zero_of_notMem (F := f) le_rfl [1] hy
  simp [h0, h1]

/-- The components of the four parts of the packet velocity are smooth. -/
theorem displacedSiteJets_ring_pieces_aux (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    (K : ℕ) (i : Fin 2) :
    ContDiff ℝ ∞ (fun x ↦ vParSRing rg xc N l X g K x i) ∧
    ContDiff ℝ ∞ (fun x ↦ vParCRing rg xc N l X g K x i) ∧
      ContDiff ℝ ∞ (fun x ↦ vPerpSRing rg xc N l X g K x i) ∧
      ContDiff ℝ ∞ (fun x ↦ vPerpCRing rg xc N l X g K x i) := by
  have hℓR : ℓ' ≤ rg.R₀ / 2 := h.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hXs : ContDiff ℝ ∞ X := contDiff_of_phaseHypRing X M γ CX ℓ' h.hx
  obtain ⟨hAKre, hAKim, hAKreT, hAKimT, -, -⟩ :=
    contDiff_ARing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K
  obtain ⟨hPXs, -⟩ := displacedSiteJets_ring_perp_smooth_aux hXs i
  obtain ⟨hPIs, hPIt⟩ := displacedSiteJets_ring_perp_smooth_aux hAKim i
  obtain ⟨hPRs, hPRt⟩ := displacedSiteJets_ring_perp_smooth_aux hAKre i
  have eParS : (fun x ↦ vParSRing rg xc N l X g K x i) = fun x ↦ (rg.radN xc x)⁻¹ *
      ((N * l * (ARing rg xc N (Layer.phiL l X) g K x).re) * (perpGrad X x) i) := by
    funext x; unfold vParSRing; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have eParC : (fun x ↦ vParCRing rg xc N l X g K x i) = fun x ↦ (rg.radN xc x)⁻¹ *
      ((N * l * (ARing rg xc N (Layer.phiL l X) g K x).im) * (perpGrad X x) i) := by
    funext x; unfold vParCRing; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have ePerpS : (fun x ↦ vPerpSRing rg xc N l X g K x i) = fun x ↦ (rg.radN xc x)⁻¹ *
      (perpGrad (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) x) i := by rfl
  have ePerpC : (fun x ↦ vPerpCRing rg xc N l X g K x i) = fun x ↦ (rg.radN xc x)⁻¹ *
      (-(perpGrad (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) x) i) := by
    funext x; unfold vPerpCRing; simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hF1 : ContDiff ℝ ∞ (fun x ↦
      (N * l * (ARing rg xc N (Layer.phiL l X) g K x).re) * (perpGrad X x) i) :=
    (contDiff_const.mul hAKre).mul hPXs
  have hF1t : tsupport (fun x ↦
      (N * l * (ARing rg xc N (Layer.phiL l X) g K x).re) * (perpGrad X x) i) ⊆
      Metric.ball (0 : R2) ℓ' :=
    ((tsupport_mul_subset_left).trans
      ((tsupport_mul_subset_right (f := fun _ : R2 ↦ N * l)).trans hAKreT)).trans hsupp
  have hF2 : ContDiff ℝ ∞ (fun x ↦
      (N * l * (ARing rg xc N (Layer.phiL l X) g K x).im) * (perpGrad X x) i) :=
    (contDiff_const.mul hAKim).mul hPXs
  have hF2t : tsupport (fun x ↦
      (N * l * (ARing rg xc N (Layer.phiL l X) g K x).im) * (perpGrad X x) i) ⊆
      Metric.ball (0 : R2) ℓ' :=
    ((tsupport_mul_subset_left).trans
      ((tsupport_mul_subset_right (f := fun _ : R2 ↦ N * l)).trans hAKimT)).trans hsupp
  have hF4 : ContDiff ℝ ∞ (fun x ↦
      -(perpGrad (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) x) i) := hPRs.neg
  have hF4t : tsupport (fun x ↦
      -(perpGrad (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) x) i) ⊆
      Metric.ball (0 : R2) ℓ' :=
    ((tsupport_neg _).le.trans hPRt).trans (hAKreT.trans hsupp)
  rw [eParS, eParC, ePerpS, ePerpC]
  exact ⟨(displacedSiteJets_ring_weight_aux rg xc hxc hℓR hF1 hF1t).1,
    (displacedSiteJets_ring_weight_aux rg xc hxc hℓR hF2 hF2t).1,
    (displacedSiteJets_ring_weight_aux rg xc hxc hℓR hPIs (hPIt.trans (hAKimT.trans hsupp))).1,
    (displacedSiteJets_ring_weight_aux rg xc hxc hℓR hF4 hF4t).1⟩

/-- The `sin` and `cos` coefficients of the packet velocity are smooth and supported in the support
of the envelope. -/
private theorem displacedSiteJets_ring_vSC_aux (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    (K : ℕ) (i : Fin 2) :
    ContDiff ℝ ∞ (fun x ↦ vSRing rg xc N l X g K x i) ∧
    ContDiff ℝ ∞ (fun x ↦ vCRing rg xc N l X g K x i) ∧
      tsupport (fun x ↦ vSRing rg xc N l X g K x i) ⊆ tsupport g ∧
      tsupport (fun x ↦ vCRing rg xc N l X g K x i) ⊆ tsupport g := by
  have hsup0 := vParts_ring_eq_zero_of_notMem rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K
  obtain ⟨s1, s2, s3, s4⟩ :=
    displacedSiteJets_ring_pieces_aux rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K i
  have hvS : ContDiff ℝ ∞ (fun x ↦ vSRing rg xc N l X g K x i) := by
    have : (fun x ↦ vSRing rg xc N l X g K x i) =
        fun x ↦ vParSRing rg xc N l X g K x i + vPerpSRing rg xc N l X g K x i := by rfl
    rw [this]; exact s1.add s3
  have hvC : ContDiff ℝ ∞ (fun x ↦ vCRing rg xc N l X g K x i) := by
    have : (fun x ↦ vCRing rg xc N l X g K x i) =
        fun x ↦ vParCRing rg xc N l X g K x i + vPerpCRing rg xc N l X g K x i := by rfl
    rw [this]; exact s2.add s4
  refine ⟨hvS, hvC, Layer.tsupport_subset_tsupport_of_eq_zero fun y hy ↦
      ?_, Layer.tsupport_subset_tsupport_of_eq_zero fun y hy ↦ ?_⟩
  · obtain ⟨h1, -, h3, -⟩ := hsup0 y hy
    change vSRing rg xc N l X g K y i = 0
    unfold vSRing; rw [h1, h3]; simp
  · obtain ⟨-, h2, -, h4⟩ := hsup0 y hy
    change vCRing rg xc N l X g K y i = 0
    unfold vCRing; rw [h2, h4]; simp

/-- The `C^j` norm of a component of `P + Q` is at most the sum of the vector norms of `P` and `Q`.
-/
private theorem displacedSiteJets_ring_sumcn_aux {j : ℕ} {P Q : R2 → R2} {a b : ℝ} (i : Fin 2)
    (hP : ContDiff ℝ ∞ (fun x ↦ P x i)) (hQ : ContDiff ℝ ∞ (fun x ↦ Q x i))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hPa : Layer.cnormV j P ≤ ENNReal.ofReal a) (hQb : Layer.cnormV j Q ≤ ENNReal.ofReal b) :
    Analysis.cnorm j (fun x ↦ (P x + Q x) i) ≤ ENNReal.ofReal (a + b) := by
  have hPi : Analysis.cnorm j (fun x ↦ P x i) ≤ ENNReal.ofReal a := by
    unfold Layer.cnormV at hPa
    fin_cases i
    · exact (le_max_left _ _).trans hPa
    · exact (le_max_right _ _).trans hPa
  have hQi : Analysis.cnorm j (fun x ↦ Q x i) ≤ ENNReal.ofReal b := by
    unfold Layer.cnormV at hQb
    fin_cases i
    · exact (le_max_left _ _).trans hQb
    · exact (le_max_right _ _).trans hQb
  have := Layer.cnorm_add_le_ofReal hP hQ ha hb hPi hQi
  simpa only [PiLp.add_apply] using this

/-- Lemma 4.5 on the ring for all orders up to `J` with one constant: `‖g sin Φ‖_{C^j}` and
`‖g cos Φ‖_{C^j}` are at most `C (γ + CX) ^ e ∑_i ‖g‖_{C^i} (N l) ^ (j - i)`. -/
private theorem displacedSiteJets_ring_l45_aux (rg : RingGeom) : ∀ J : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ j, j ≤ J → ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (ϑ : ℝ) (g : R2 → ℝ),
      ContDiff ℝ ∞ g → tsupport g ⊆ Metric.ball (0 : R2) ℓ' →
      Analysis.cnorm j (fun x ↦ g x * Real.sin (Layer.phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e * ∑ i ∈ Finset.range (j + 1),
            Analysis.cn i g * (N * l) ^ (j - i)) ∧
        Analysis.cnorm j (fun x ↦ g x * Real.cos (Layer.phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e * ∑ i ∈ Finset.range (j + 1),
            Analysis.cn i g * (N * l) ^ (j - i))
  | 0 => by
      obtain ⟨C, hC, e, hb⟩ := exists_cnorm_mul_sin_cos_phase_le_ring rg 0
      refine ⟨C, hC, e, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      exact hb
  | J + 1 => by
      obtain ⟨C, hC, e, hb⟩ := displacedSiteJets_ring_l45_aux rg J
      obtain ⟨C', _, e', hb'⟩ := exists_cnorm_mul_sin_cos_phase_le_ring rg (J + 1)
      refine ⟨max C C', le_max_of_le_left hC, max e e',
          fun j hj X M γ CX ℓ' h N hN l hl ϑ g hg hs ↦ ?_⟩
      have hb1 : 1 ≤ γ + CX := by linarith [h.one_le_γ, h.CX_pos]
      have hS : 0 ≤ ∑ i ∈ Finset.range (j + 1), Analysis.cn i g * (N * l) ^ (j - i) :=
        Finset.sum_nonneg fun i _ ↦
          mul_nonneg (by unfold Analysis.cn; exact ENNReal.toReal_nonneg) (by positivity)
      have mono : ∀ (C₀ : ℝ) (e₀ : ℕ), C₀ ≤ max C C' → e₀ ≤ max e e' →
          C₀ * (γ + CX) ^ e₀ * ∑ i ∈ Finset.range (j + 1), Analysis.cn i g * (N * l) ^ (j - i) ≤
            max C C' * (γ + CX) ^ (max e e') * ∑ i ∈ Finset.range (j + 1),
              Analysis.cn i g * (N * l) ^ (j - i) := by
        intro C₀ e₀ hC₀ he₀
        have hp : (γ + CX) ^ e₀ ≤ (γ + CX) ^ (max e e') := pow_le_pow_right₀ hb1 he₀
        have hM : 0 ≤ max C C' := le_max_of_le_left hC
        exact mul_le_mul_of_nonneg_right (mul_le_mul hC₀ hp (by positivity) hM) hS
      rcases Nat.lt_or_ge j (J + 1) with hlt | hge
      · obtain ⟨h1, h2⟩ := hb j (by omega) X M γ CX ℓ' h N hN l hl ϑ g hg hs
        exact ⟨h1.trans (ENNReal.ofReal_le_ofReal (mono C e (le_max_left _ _) (le_max_left _ _))),
          h2.trans (ENNReal.ofReal_le_ofReal (mono C e (le_max_left _ _) (le_max_left _ _)))⟩
      · obtain rfl : j = J + 1 := le_antisymm hj hge
        obtain ⟨h1, h2⟩ := hb' X M γ CX ℓ' h N hN l hl ϑ g hg hs
        exact ⟨h1.trans (ENNReal.ofReal_le_ofReal
            (mono C' e' (le_max_right _ _) (le_max_right _ _))),
          h2.trans (ENNReal.ofReal_le_ofReal (mono C' e' (le_max_right _ _) (le_max_right _ _)))⟩

/-- A sum `∑_{i ≤ n} c_i L ^ (n - i)` with `c_i ≤ a λ ^ i` and `λ ≤ L` is at most `(n + 1) a L ^ n`.
-/
private theorem displacedSiteJets_ring_geom_aux (n : ℕ) (a lam L : ℝ) (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    (hlamL : lam ≤ L)
    (c : ℕ → ℝ) (hc : ∀ i, i ≤ n → c i ≤ a * lam ^ i) :
    ∑ i ∈ Finset.range (n + 1), c i * L ^ (n - i) ≤ (n + 1) * a * L ^ n := by
  have hL : 0 ≤ L := hlam.trans hlamL
  calc ∑ i ∈ Finset.range (n + 1), c i * L ^ (n - i) ≤ ∑ _ ∈ Finset.range (n + 1), a * L ^ n := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        calc c i * L ^ (n - i) ≤ a * lam ^ i * L ^ (n - i) := mul_le_mul_of_nonneg_right (hc i hi')
              (by positivity)
          _ ≤ a * L ^ i * L ^ (n - i) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam hlamL i) ha) (by positivity)
          _ = a * L ^ n := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi']
    _ = (n + 1) * a * L ^ n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- The packet has `C^n` norm at most `C45 (γ + CX) ^ e45 (n + 1) G0 (N l) ^ n`. -/
private theorem displacedSiteJets_ring_scal_cn_aux (rg : RingGeom) (imax : ℕ) (C45 : ℝ) (e45 : ℕ)
    (hC45 : 0 ≤ C45)
    (h45 : ∀ j, j ≤ imax → ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (ϑ : ℝ) (g : R2 → ℝ),
      ContDiff ℝ ∞ g → tsupport g ⊆ Metric.ball (0 : R2) ℓ' →
      Analysis.cnorm j (fun x ↦ g x * Real.sin (Layer.phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C45 * (γ + CX) ^ e45 * ∑ i ∈ Finset.range (j + 1),
            Analysis.cn i g * (N * l) ^ (j - i)) ∧
        Analysis.cnorm j (fun x ↦ g x * Real.cos (Layer.phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C45 * (γ + CX) ^ e45 * ∑ i ∈ Finset.range (j + 1),
            Analysis.cn i g * (N * l) ^ (j - i)))
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (G0 lam : ℝ) (hE : EnvHypRing rg g ℓ' G0 lam (N * l) imax)
    (hlam0 : 0 ≤ lam) (ϑ : ℝ)
    (n : ℕ) (hn : n ≤ imax) :
    Analysis.cnorm n (Layer.packet N l X ϑ g) ≤
      ENNReal.ofReal (C45 * (γ + CX) ^ e45 * ((n + 1) * G0 * (N * l) ^ n)) := by
  have hb0 : 0 ≤ γ + CX := by linarith [h.one_le_γ, h.CX_pos]
  have hG0 := hE.G0_nonneg
  have hpk : Layer.packet N l X ϑ g = fun x ↦ g x * Real.cos (Layer.phaseΦ N l X ϑ x) := rfl
  rw [hpk]
  refine ((h45 n hn X M γ CX ℓ' h N hN l hl ϑ g hE.smooth hE.supp).2).trans
      (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact displacedSiteJets_ring_geom_aux n G0 lam (N * l) hE.G0_nonneg hlam0 hE.lam_le
      (fun i ↦ Analysis.cn i g)
    (fun i hi ↦ Layer.cn_le_of_cnorm_le (by positivity) (hE.bound i (hi.trans hn)))

/-- Each component of the explicit packet velocity is smooth with `C^n` norm at most a constant
times `(n + 1) (γ + CX) ^ e G0 (N l) ^ n / (N l)`. -/
private theorem displacedSiteJets_ring_vK_cn_aux (rg : RingGeom) (xc : R2)
    (hxc : rg.NodeOK xc) (imax : ℕ)
    (C45 : ℝ) (e45 : ℕ) (hC45 : 0 ≤ C45)
    (h45 : ∀ j, j ≤ imax → ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (ϑ : ℝ) (g : R2 → ℝ),
      ContDiff ℝ ∞ g → tsupport g ⊆ Metric.ball (0 : R2) ℓ' →
      Analysis.cnorm j (fun x ↦ g x * Real.sin (Layer.phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C45 * (γ + CX) ^ e45 * ∑ i ∈ Finset.range (j + 1),
            Analysis.cn i g * (N * l) ^ (j - i)) ∧
        Analysis.cnorm j (fun x ↦ g x * Real.cos (Layer.phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C45 * (γ + CX) ^ e45 * ∑ i ∈ Finset.range (j + 1),
            Analysis.cn i g * (N * l) ^ (j - i)))
    (C₂ : ℝ) (e₂ : ℕ) (hC₂ : 0 ≤ C₂)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (G0 lam : ℝ) (hE : EnvHypRing rg g ℓ' G0 lam (N * l) imax)
    (hlam0 : 0 ≤ lam) (K : ℕ)
    (hsb : ∀ j, j + 2 * K + 1 ≤ imax →
        Layer.cnormV j (vParSRing rg xc N l X g K) ≤
          ENNReal.ofReal (C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * lam ^ j)) ∧
        Layer.cnormV j (vParCRing rg xc N l X g K) ≤
          ENNReal.ofReal (C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * lam ^ j)) ∧
        Layer.cnormV j (vPerpSRing rg xc N l X g K) ≤
          ENNReal.ofReal (C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) ∧
        Layer.cnormV j (vPerpCRing rg xc N l X g K) ≤
          ENNReal.ofReal (C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)))
    (ϑ : ℝ) (i : Fin 2) (n : ℕ) (hn : n + 2 * K + 1 ≤ imax) :
    ContDiff ℝ ∞ (fun x ↦ vKRing rg xc N (Layer.phiL l X) ϑ g K x i) ∧
    Analysis.cnorm n (fun x ↦ vKRing rg xc N (Layer.phiL l X) ϑ g K x i) ≤
      ENNReal.ofReal (4 * C45 * C₂ * (n + 1) * (γ + CX) ^ (e45 + e₂) * G0 *
        (N * l) ^ n / (N * l)) := by
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hG0 := hE.G0_nonneg
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl : 0 < N * l := by nlinarith
  have hq1 : lam / (N * l) ≤ 1 := (div_le_one hNl).2 hE.lam_le
  have hXs : ContDiff ℝ ∞ X := contDiff_of_phaseHypRing X M γ CX ℓ' h.hx
  obtain ⟨hPS, hPC, hQS, hQC⟩ :=
    displacedSiteJets_ring_pieces_aux rg xc hxc X M γ CX ℓ' h N hN l hl g hE.smooth hE.supp K i
  obtain ⟨hvS, hvC, hvSt, hvCt⟩ :=
    displacedSiteJets_ring_vSC_aux rg xc hxc X M γ CX ℓ' h N hN l hl g hE.smooth hE.supp K i
  have hcnS : ∀ j, j ≤ n → Analysis.cn j (fun x ↦ vSRing rg xc N l X g K x i) ≤
      2 * C₂ * (γ + CX) ^ e₂ * G0 / (N * l) * lam ^ j ∧
      Analysis.cn j (fun x ↦ vCRing rg xc N l X g K x i) ≤
        2 * C₂ * (γ + CX) ^ e₂ * G0 / (N * l) * lam ^ j := by
    intro j hj
    obtain ⟨h1, h2, h3, h4⟩ := hsb j (by omega)
    have ha : 0 ≤ C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * lam ^ j) := by positivity
    have hb : 0 ≤ C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j) := by positivity
    have hab : C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * lam ^ j) + C₂ * (γ + CX) ^ e₂ *
        (G0 / (N * l) * (lam / (N * l)) * lam ^ j) ≤
        2 * C₂ * (γ + CX) ^ e₂ * G0 / (N * l) * lam ^ j := by
      have : C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j) ≤
          C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * lam ^ j) := by
        nlinarith
      have e1 : 2 * C₂ * (γ + CX) ^ e₂ * G0 / (N * l) * lam ^ j =
          2 * (C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * lam ^ j)) := by ring
      rw [e1]; linarith
    have hS := displacedSiteJets_ring_sumcn_aux (P := vParSRing rg xc N l X g K)
        (Q := vPerpSRing rg xc N l X g K) i hPS hQS ha hb h1 h3
    have hC := displacedSiteJets_ring_sumcn_aux (P := vParCRing rg xc N l X g K)
        (Q := vPerpCRing rg xc N l X g K) i hPC hQC ha hb h2 h4
    exact ⟨(Layer.cn_le_of_cnorm_le (by positivity) hS).trans hab,
        (Layer.cn_le_of_cnorm_le (by positivity) hC).trans hab⟩
  have hΦs : ContDiff ℝ ∞ (fun x ↦ Layer.phaseΦ N l X ϑ x) := by
    unfold Layer.phaseΦ Layer.phiL;
        exact (contDiff_const.mul (contDiff_const.mul hXs)).add contDiff_const
  have hsin : ContDiff ℝ ∞ (fun x ↦ Real.sin (Layer.phaseΦ N l X ϑ x)) := Real.contDiff_sin.comp hΦs
  have hcos : ContDiff ℝ ∞ (fun x ↦ Real.cos (Layer.phaseΦ N l X ϑ x)) := Real.contDiff_cos.comp hΦs
  have hA0 : 0 ≤ 2 * C₂ * (γ + CX) ^ e₂ * G0 / (N * l) := by positivity
  have hbS := ((h45 n (by omega) X M γ CX ℓ' h N hN l hl ϑ _ hvS (hvSt.trans hE.supp)).1).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (displacedSiteJets_ring_geom_aux n (2 * C₂ * (γ + CX) ^ e₂ * G0 / (N * l)) lam (N * l) hA0
        hlam0 hE.lam_le
        (fun j ↦ Analysis.cn j (fun x ↦ vSRing rg xc N l X g K x i)) (fun j hj ↦ (hcnS j hj).1))
          (by positivity)))
  have hbC := ((h45 n (by omega) X M γ CX ℓ' h N hN l hl ϑ _ hvC (hvCt.trans hE.supp)).2).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (displacedSiteJets_ring_geom_aux n (2 * C₂ * (γ + CX) ^ e₂ * G0 / (N * l)) lam (N * l) hA0
        hlam0 hE.lam_le
        (fun j ↦ Analysis.cn j (fun x ↦ vCRing rg xc N l X g K x i)) (fun j hj ↦ (hcnS j hj).2))
          (by positivity)))
  have hT0 : 0 ≤ C45 * (γ + CX) ^ e45 *
      ((n + 1) * (2 * C₂ * (γ + CX) ^ e₂ * G0 / (N * l)) * (N * l) ^ n) := by positivity
  have hsum := Layer.cnorm_add_le_ofReal (hvS.mul hsin) (hvC.mul hcos) hT0 hT0 hbS hbC
  have hid := vK_ring_eq_sin_add_cos rg xc hxc X M γ CX ℓ' h N hN l hl g
      hE.smooth hE.supp K ϑ
  have heq : (fun x ↦ vKRing rg xc N (Layer.phiL l X) ϑ g K x i) = fun x ↦
      vSRing rg xc N l X g K x i * Real.sin (Layer.phaseΦ N l X ϑ x) +
        vCRing rg xc N l X g K x i *
        Real.cos (Layer.phaseΦ N l X ϑ x) := by
    funext x; rw [hid x]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [heq]
  refine ⟨(hvS.mul hsin).add (hvC.mul hcos), hsum.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))⟩
  rw [pow_add]; ring

/-- The half-plane `r > 0` about the node is open and contains the ball of radius `R₀`, and the
recentred velocity of the packet is smooth on it. -/
private theorem displacedSiteJets_ring_KN_aux (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts rg.r₀ Kop)
    (xc : R2) (hxc : rg.NodeOK xc) (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseRegimeRing rg X M γ CX ℓ')
    (N : ℝ) (l : ℕ) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (ϑ : ℝ)
    (i : Fin 2) :
    IsOpen (halfPlaneN rg xc) ∧ Metric.ball (0 : R2) rg.R₀ ⊆ halfPlaneN rg xc ∧
      ContDiffOn ℝ ∞ (fun x ↦ KN Kop xc (Layer.packet N l X ϑ g) x i) (halfPlaneN rg xc) := by
  have hR := rg.R₀_pos
  have hℓR : ℓ' ≤ rg.R₀ / 2 := h.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hXs : ContDiff ℝ ∞ X := contDiff_of_phaseHypRing X M γ CX ℓ' h.hx
  have hrad_eq : (fun y ↦ rg.radN xc y) = fun y ↦ (rg.r₀ + xc 1) + y 1 := by cas
  have hradc : Continuous (fun y ↦ rg.radN xc y) := by
    rw [hrad_eq]; exact continuous_const.add
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hopen : IsOpen (halfPlaneN rg xc) := isOpen_lt continuous_const hradc
  have hball : Metric.ball (0 : R2) rg.R₀ ⊆ halfPlaneN rg xc := fun y hy ↦
    radN_pos_of_mem_ball rg xc hxc y hy
  refine ⟨hopen, hball, ?_⟩
  set f' : R2 → ℝ := fun y ↦ Layer.packet N l X ϑ g (y - xc) with hf'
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
  have hmaps : Set.MapsTo (fun x : R2 ↦ xc + x) (halfPlaneN rg xc) (Ring3D.halfPlane rg.r₀) := by
    intro x hx
    have hx' : 0 < rg.radN xc x := hx
    rw [congrFun hrad_eq x] at hx'
    change -rg.r₀ < (xc + x) 1
    rw [PiLp.add_apply]; linarith
  have hcomp : ContDiffOn ℝ ∞ (fun x ↦ Kop f' (xc + x)) (halfPlaneN rg xc) :=
    hKs.comp (contDiff_const.add contDiff_id).contDiffOn hmaps
  exact (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hcomp

/-- At a point of an open set, the `n`-th derivative of a component of the recentred velocity is at
most `2 ^ n` times the sum of the bound on its difference with the explicit velocity and the bound
on the explicit velocity. -/
private theorem displacedSiteJets_ring_vel_aux {KNi vKi : R2 → ℝ} {U : Set R2} (hU : IsOpen U)
    (hKNi : ContDiffOn ℝ ∞ KNi U)
    (hvKi : ContDiff ℝ ∞ vKi) {δ : R2} (hδ : δ ∈ U) (n : ℕ) {bz bv : ℝ}
    (hbz : 0 ≤ bz) (hbv : 0 ≤ bv)
    (hD : Analysis.cnormOn U n (fun x ↦ KNi x - vKi x) ≤ ENNReal.ofReal bz)
    (hV : Analysis.cnorm n vKi ≤ ENNReal.ofReal bv) :
    ‖iteratedFDeriv ℝ n KNi δ‖ ≤ 2 ^ n * (bz + bv) := by
  obtain ⟨G, hGs, V, hVo, hδV, hVU, hGV⟩ := displacedSiteJets_ring_loc_aux hU hKNi hδ
  obtain ⟨_, hfd⟩ := displacedSiteJets_ring_locjet_aux hVo hGV hδV
  rw [← hfd n]
  refine displacedSiteJets_ring_bridge_aux G hGs δ n (bz + bv) fun w hw ↦ ?_
  have hsplit : G = fun x ↦ (G x - vKi x) + vKi x := by funext x; ring
  have h1 : iteratedPartialDeriv w (fun x ↦ G x - vKi x) δ =
      iteratedPartialDeriv w (fun x ↦ KNi x - vKi x) δ :=
    Layer.iteratedPartialDeriv_congr_of_eqOn hVo (fun y hy ↦ by
      show G y - vKi y = KNi y - vKi y; rw [hGV y hy]) w δ hδV
  have hGs' : ContDiff ℝ w.length (fun x ↦ G x - vKi x) :=
    (hGs.sub hvKi).of_le (by exact_mod_cast le_top)
  have hvs' : ContDiff ℝ w.length vKi := hvKi.of_le (by exact_mod_cast le_top)
  have hadd := congrFun (Analysis.iterPartial_add hGs' hvs' w le_rfl) δ
  rw [hsplit, hadd, h1]
  have hb1 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hbz hD w (le_of_eq hw) δ (hVU hδV)
  have hb2 := Analysis.abs_iterPartial_le_of_cnorm_le hbv hV w (le_of_eq hw) δ
  exact (abs_add_le _ _).trans (add_le_add hb1 hb2)

/-- Mean value bound on a convex set, for a function that is locally smooth there. -/
private theorem displacedSiteJets_ring_mvOn_aux {f : R2 → ℝ} {s : Set R2} (hs : Convex ℝ s)
    (h0 : (0 : R2) ∈ s) {δ : R2} (hδ : δ ∈ s)
    (hloc : ∀ y ∈ s, ∃ G : R2 → ℝ, ContDiff ℝ ∞ G ∧ G =ᶠ[nhds y] f) (n : ℕ) (C : ℝ)
    (hb : ∀ y ∈ s, ‖iteratedFDeriv ℝ (n + 1) f y‖ ≤ C) :
    ‖iteratedFDeriv ℝ n f δ - iteratedFDeriv ℝ n f 0‖ ≤ C * ‖δ‖ := by
  have key : ∀ y ∈ s, DifferentiableAt ℝ (iteratedFDeriv ℝ n f) y ∧
      ‖fderiv ℝ (iteratedFDeriv ℝ n f) y‖ = ‖iteratedFDeriv ℝ (n + 1) f y‖ := by
    intro y hy
    obtain ⟨G, hG, hGf⟩ := hloc y hy
    have hev : iteratedFDeriv ℝ n G =ᶠ[nhds y] iteratedFDeriv ℝ n f :=
      Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hGf n
    have hev1 : iteratedFDeriv ℝ (n + 1) G =ᶠ[nhds y] iteratedFDeriv ℝ (n + 1) f :=
      Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hGf (n + 1)
    have hGd : DifferentiableAt ℝ (iteratedFDeriv ℝ n G) y :=
      (hG.differentiable_iteratedFDeriv (m := n) (by exact_mod_cast ENat.natCast_lt_top n)) y
    refine ⟨hev.differentiableAt_iff.mp hGd, ?_⟩
    rw [← hev.fderiv_eq, norm_fderiv_iteratedFDeriv, hev1.self_of_nhds]
  have hd : ∀ y ∈ s, DifferentiableAt ℝ (iteratedFDeriv ℝ n f) y := fun y hy ↦ (key y hy).1
  have hb' : ∀ y ∈ s, ‖fderiv ℝ (iteratedFDeriv ℝ n f) y‖ ≤ C := fun y hy ↦ by
    rw [(key y hy).2]; exact hb y hy
  have := hs.norm_image_sub_le_of_norm_fderiv_le hd hb' h0 hδ
  simpa using this

/-- `Re (i e^{iϑ}) = -sin ϑ` and `|e^{iϑ}| = 1`. -/
private theorem displacedSiteJets_ring_trig_aux (ϑ : ℝ) :
    (Complex.I * Complex.exp (Complex.I * ϑ)).re = -Real.sin ϑ ∧
    ‖Complex.exp (Complex.I * ϑ)‖ = 1 := by
  have hE : Complex.exp (Complex.I * ϑ) = (Real.cos ϑ : ℂ) + (Real.sin ϑ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  refine ⟨?_, ?_⟩
  · rw [hE]; simp [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.sin_ofReal_re]
  · rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I ϑ

/-- Algebra for the velocity at the node: its norm is at most
`r⁻¹ (‖D0‖ + ‖D1‖ + 2 ‖η‖ (|a| |sin ϑ| + ‖S‖))` and its pairing with a multiple of the wave vector
only sees the derivative terms. -/
private theorem displacedSiteJets_ring_nodealg_aux (r : ℝ) (hr : 0 < r) (ϑ a t s : ℝ)
    (S D0 D1 A : ℂ)
    (hA : A = (a : ℂ) + S)
    (w η v : R2) (hη : η = t • w)
    (hv : v = -(r⁻¹ • Layer.perp
      ((Complex.exp (Complex.I * ϑ) * (D0 + Complex.I * A * ((η 0 : ℝ) : ℂ))).re • e 0 +
        (Complex.exp (Complex.I * ϑ) * (D1 + Complex.I * A * ((η 1 : ℝ) : ℂ))).re • e 1))) :
    ‖v‖ ≤ r⁻¹ * (‖D0‖ + ‖D1‖ + 2 * ‖η‖ * (|a| * |Real.sin ϑ| + ‖S‖)) ∧
      |inner ℝ (s • w) v| ≤ |s| * ‖w‖ * (r⁻¹ * (‖D0‖ + ‖D1‖)) := by
  obtain ⟨hIE, hE1⟩ := displacedSiteJets_ring_trig_aux ϑ
  set E := Complex.exp (Complex.I * ϑ)
  have hz : ∀ (D : ℂ) (c : ℝ), (E * (D + Complex.I * A * (c : ℂ))).re =
      (E * D).re + c * (Complex.I * E * S).re - a * c * Real.sin ϑ := by
    intro D c
    have : E * (D + Complex.I * A * (c : ℂ)) = E * D + (c : ℂ) * (Complex.I * E * S) +
        ((a * c : ℝ) : ℂ) * (Complex.I * E) := by
      cas
    rw [this, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, hIE]; ring
  have hzb : ∀ (D : ℂ) (c : ℝ), |(E * (D + Complex.I * A * (c : ℂ))).re| ≤
      ‖D‖ + |c| * (|a| * |Real.sin ϑ| + ‖S‖) := by
    intro D c
    rw [hz]
    have h1 : |(E * D).re| ≤ ‖D‖ :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hE1, one_mul])
    have h2 : |c * (Complex.I * E * S).re| ≤ |c| * ‖S‖ := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (abs_nonneg c)
      rw [norm_mul, norm_mul, Complex.norm_I, hE1]; simp
    have h3 : |a * c * Real.sin ϑ| = |c| * (|a| * |Real.sin ϑ|) := by rw [abs_mul, abs_mul]; ring
    calc |(E * D).re + c * (Complex.I * E * S).re - a * c * Real.sin ϑ|
        ≤ |(E * D).re + c * (Complex.I * E * S).re| + |a * c * Real.sin ϑ| := abs_sub _ _
      _ ≤ |(E * D).re| + |c * (Complex.I * E * S).re| + |a * c * Real.sin ϑ| := by grind
      _ ≤ ‖D‖ + |c| * ‖S‖ + |c| * (|a| * |Real.sin ϑ|) := by rw [h3]; linarith
      _ = ‖D‖ + |c| * (|a| * |Real.sin ϑ| + ‖S‖) := by ring
  set z0 := (E * (D0 + Complex.I * A * ((η 0 : ℝ) : ℂ))).re with hz0
  set z1 := (E * (D1 + Complex.I * A * ((η 1 : ℝ) : ℂ))).re with hz1
  have hv0 : v 0 = r⁻¹ * z1 := by rw [hv]; simp [Layer.perp, e]
  have hv1 : v 1 = -(r⁻¹ * z0) := by rw [hv]; simp [Layer.perp, e]
  have hη0 : |η 0| ≤ ‖η‖ := by have := PiLp.norm_apply_le η 0; rwa [Real.norm_eq_abs] at this
  have hη1 : |η 1| ≤ ‖η‖ := by have := PiLp.norm_apply_le η 1; rwa [Real.norm_eq_abs] at this
  have hM : 0 ≤ |a| * |Real.sin ϑ| + ‖S‖ := by positivity
  have hb0 := hzb D0 (η 0)
  have hb1 := hzb D1 (η 1)
  have hri : 0 < r⁻¹ := inv_pos.2 hr
  constructor
  · have hn : ‖v‖ ≤ |v 0| + |v 1| := (PiLp.norm_le_sum_norm v).trans_eq (Fin.sum_univ_two _)
    rw [hv0, hv1, abs_neg, abs_mul, abs_mul, abs_of_pos hri] at hn
    have e1 := mul_le_mul_of_nonneg_left hη0 hM
    have e2 := mul_le_mul_of_nonneg_left hη1 hM
    calc ‖v‖ ≤ r⁻¹ * |z1| + r⁻¹ * |z0| := hn
      _ ≤ r⁻¹ * (‖D1‖ + |η 1| * (|a| * |Real.sin ϑ| + ‖S‖)) +
          r⁻¹ * (‖D0‖ + |η 0| * (|a| * |Real.sin ϑ| + ‖S‖)) :=
          add_le_add (mul_le_mul_of_nonneg_left hb1 hri.le) (mul_le_mul_of_nonneg_left hb0 hri.le)
      _ ≤ r⁻¹ * (‖D0‖ + ‖D1‖ + 2 * ‖η‖ * (|a| * |Real.sin ϑ| + ‖S‖)) := by nlinarith
  · have hin : inner ℝ (s • w) v = s * (w 0 * v 0 + w 1 * v 1) := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]; ring
    have hcross : w 0 * (η 1 * (Complex.I * E * S).re - a * η 1 * Real.sin ϑ) -
        w 1 * (η 0 * (Complex.I * E * S).re - a * η 0 * Real.sin ϑ) = 0 := by cas
    have hval : w 0 * v 0 + w 1 * v 1 = r⁻¹ * (w 0 * (E * D1).re - w 1 * (E * D0).re) := by grind
    rw [hin, hval, abs_mul, abs_mul, abs_of_pos hri]
    have hw0 : |w 0| ≤ ‖w‖ := by have := PiLp.norm_apply_le w 0; rwa [Real.norm_eq_abs] at this
    have hw1 : |w 1| ≤ ‖w‖ := by have := PiLp.norm_apply_le w 1; rwa [Real.norm_eq_abs] at this
    have hd1 : |(E * D1).re| ≤ ‖D1‖ :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hE1, one_mul])
    have hd0 : |(E * D0).re| ≤ ‖D0‖ :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hE1, one_mul])
    have hin2 : |w 0 * (E * D1).re - w 1 * (E * D0).re| ≤ ‖w‖ * (‖D0‖ + ‖D1‖) := by
      calc |w 0 * (E * D1).re - w 1 * (E * D0).re| ≤ |w 0 * (E * D1).re| +
            |w 1 * (E * D0).re| := abs_sub _ _
        _ = |w 0| * |(E * D1).re| + |w 1| * |(E * D0).re| := by rw [abs_mul, abs_mul]
        _ ≤ ‖w‖ * ‖D1‖ + ‖w‖ * ‖D0‖ :=
            add_le_add (mul_le_mul hw0 hd1 (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hw1 hd0 (abs_nonneg _) (norm_nonneg _))
        _ = ‖w‖ * (‖D0‖ + ‖D1‖) := by ring
    calc |s| * (r⁻¹ * |w 0 * (E * D1).re - w 1 * (E * D0).re|) ≤
          |s| * (r⁻¹ * (‖w‖ * (‖D0‖ + ‖D1‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hin2 hri.le) (abs_nonneg s)
      _ = |s| * ‖w‖ * (r⁻¹ * (‖D0‖ + ‖D1‖)) := by ring

/-- Pointwise values at the node of a complex amplitude and of its first derivatives are at most
twice its `C^0` and `C^1` norms on the ball of radius `2 ℓ'`. -/
private theorem displacedSiteJets_ring_akpt_aux {ℓ' : ℝ} (hℓ : 0 < ℓ') {a : R2 → ℂ} {β0 β1 : ℝ}
    (hβ0 : 0 ≤ β0) (hβ1 : 0 ≤ β1)
    (ha : Differentiable ℝ a)
    (h0 : Layer.cnormOnC (Metric.ball (0 : R2) (2 * ℓ')) 0 a ≤ ENNReal.ofReal β0)
    (h1 : Layer.cnormOnC (Metric.ball (0 : R2) (2 * ℓ')) 1 a ≤ ENNReal.ofReal β1) :
    ‖a 0‖ ≤ 2 * β0 ∧ ∀ b : Fin 2, ‖Layer.pdC b a 0‖ ≤ 2 * β1 := by
  have hz : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') := Metric.mem_ball_self (by linarith)
  unfold Layer.cnormOnC at h0 h1
  have hre0 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hβ0 ((le_max_left _ _).trans h0)
      [] (by simp) 0 hz
  have him0 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hβ0 ((le_max_right _ _).trans h0)
      [] (by simp) 0 hz
  have hnc : ∀ z : ℂ, ‖z‖ ≤ |z.re| + |z.im| := fun z ↦ Complex.norm_le_abs_re_add_abs_im z
  refine ⟨(hnc _).trans ?_, fun b ↦ ?_⟩
  · have e0 : |(a 0).re| ≤ β0 := by simpa [iteratedPartialDeriv_word] using hre0
    have e0' : |(a 0).im| ≤ β0 := by simpa [iteratedPartialDeriv_word] using him0
    linarith
  have hre1 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hβ1 ((le_max_left _ _).trans h1)
      [b] (by simp) 0 hz
  have him1 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hβ1 ((le_max_right _ _).trans h1)
      [b] (by simp) 0 hz
  obtain ⟨hr, hi⟩ := Layer.re_im_pdC_eq_pd ha b 0
  have e1 : |(Layer.pdC b a 0).re| ≤ β1 := by rw [hr]; exact hre1
  have e2 : |(Layer.pdC b a 0).im| ≤ β1 := by rw [hi]; exact him1
  exact (hnc _).trans (by linarith)

/-- Bounds on the explicit packet velocity at the node: its norm is at most
`6 |sin ϑ| |g(0)| / (N l)` plus a curvature term of order `G0 λ / (r₀ (N l)²)`, and its normal
component is at most the curvature term. -/
private theorem displacedSiteJets_ring_nodebound_aux (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    (K : ℕ) (ϑ : ℝ)
    (imax : ℕ) (hKi : 2 * K + 1 ≤ imax) (C₁ : ℝ) (e₁ : ℕ) (hC₁ : 0 ≤ C₁) (G0 lam : ℝ) (hG0 : 0 ≤ G0)
    (hlam : 0 ≤ lam)
    (hlamle : lam ≤ N * l)
    (hak : ∀ j k, j + 2 * k ≤ imax →
      Layer.cnormOnC (Metric.ball (0 : R2) (2 * ℓ')) j (aRing rg xc N (Layer.phiL l X) g k) ≤
      ENNReal.ofReal (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j))) :
    ‖vKRing rg xc N (Layer.phiL l X) ϑ g K 0‖ ≤
        6 * (|Real.sin ϑ| * |g 0| / (N * l)) + 40 * (K + 1) * rg.r₀⁻¹ * C₁ * (γ + CX) ^ (e₁ + 1) *
          (G0 * lam / (N * l) ^ 2) ∧
      |inner ℝ (‖Layer.gradV X 0‖⁻¹ • Layer.gradV X 0) (vKRing rg xc N (Layer.phiL l X) ϑ g K 0)| ≤
        8 * (K + 1) * rg.r₀⁻¹ * C₁ * (γ + CX) ^ e₁ * (G0 * lam / (N * l) ^ 2) := by
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hℓ := h.ℓ'_pos
  have hb1 : 1 ≤ γ + CX := by linarith
  have hNl : 0 < N * l := by positivity
  have hq1 : lam / (N * l) ≤ 1 := (div_le_one hNl).2 hlamle
  have hq0 : 0 ≤ lam / (N * l) := by positivity
  have hr0 := rg.r₀_pos
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨-, hXb, -, hgs9⟩ := phaseRegimeRing_bounds rg X M γ CX ℓ' h
  have hz2 : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') := Metric.mem_ball_self (by linarith)
  have hr78 : 7 / 8 * rg.r₀ ≤ rg.radN xc 0 := by
    have h2 : |xc 1| ≤ ‖xc‖ := by
      have := PiLp.norm_apply_le xc 1; rwa [Real.norm_eq_abs] at this
    have h3 : ‖xc‖ ≤ rg.R₀ / 2 := hxc
    have e1 : rg.radN xc 0 = rg.r₀ + xc 1 := by
      simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply]; simp
    rw [e1]; have := abs_le.mp (h2.trans h3); linarith [rg.R₀_le]
  have hrpos : 0 < rg.radN xc 0 := by linarith
  have hrinv : (rg.radN xc 0)⁻¹ ≤ 2 * rg.r₀⁻¹ := by
    rw [inv_le_comm₀ hrpos (by positivity)]
    have : (2 * rg.r₀⁻¹)⁻¹ = rg.r₀ / 2 := by field_simp
    rw [this]; linarith
  set w : R2 := Layer.gradV X 0 with hw
  have hw0 : w 0 = pd 0 X 0 := by simp [hw, Layer.gradV, e]
  have hw1 : w 1 = pd 1 X 0 := by simp [hw, Layer.gradV, e]
  have hwn : ‖w‖ = Real.sqrt (Layer.gradSq X 0) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, hw0, hw1]; rfl
  have hw3 : 1 / 3 ≤ ‖w‖ := by
    rw [hwn]; refine Real.le_sqrt_of_sq_le ?_; have := hgs9 0 hz2; nlinarith
  have hwpos : 0 < ‖w‖ := by linarith
  have hpd0 : |pd 0 X 0| ≤ 2 * γ + CX := hXb [0] (by simp) 0 hz2
  have hpd1 : |pd 1 X 0| ≤ 2 * γ + CX := hXb [1] (by simp) 0 hz2
  have hwle : ‖w‖ ≤ 4 * (γ + CX) := by
    have hn : ‖w‖ ≤ |w 0| + |w 1| := (PiLp.norm_le_sum_norm w).trans_eq (Fin.sum_univ_two _)
    rw [hw0, hw1] at hn; linarith
  set η : R2 := (l : ℝ) • (N • w) with hη
  have hηt : η = ((l : ℝ) * N) • w := by rw [hη, smul_smul]
  have hηn : ‖η‖ = l * N * ‖w‖ := by
    rw [hηt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hwsq : ‖w‖ ^ 2 = Layer.gradSq X 0 := by grind
  have hGφ : Layer.gradSq (Layer.phiL l X) 0 = (l : ℝ) ^ 2 * Layer.gradSq X 0 := by
    unfold Layer.gradSq Layer.phiL
    rw [pd_const_mul (l : ℝ) _ 0 _, pd_const_mul (l : ℝ) _ 1 _]; ring
  have hAs := fun k ↦ contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp k
  have hAd : ∀ k, Differentiable ℝ (aRing rg xc N (Layer.phiL l X) g k) := fun k ↦
    (Layer.contDiff_of_re_im (hAs k).1 (hAs k).2.1).differentiable hinf
  set β : ℝ := C₁ * (γ + CX) ^ e₁ * (G0 * lam / (N * l) ^ 2) with hβ
  have hpt : ∀ k, k ≤ K → ‖aRing rg xc N (Layer.phiL l X) g k 0‖ ≤
      2 * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k)) ∧
      ∀ b : Fin 2, ‖Layer.pdC b (aRing rg xc N (Layer.phiL l X) g k) 0‖ ≤ 2 * β := by
    intro k hk
    have h0 := hak 0 k (by omega)
    have h1 := hak 1 k (by omega)
    rw [pow_zero, mul_one] at h0
    rw [pow_one] at h1
    obtain ⟨hv, hd⟩ := displacedSiteJets_ring_akpt_aux hℓ (by positivity)
        (by positivity) (hAd k) h0 h1
    refine ⟨hv, fun b ↦ (hd b).trans ?_⟩
    rw [hβ]
    have : C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam) ≤
        C₁ * (γ + CX) ^ e₁ * (G0 * lam / (N * l) ^ 2) := by
      have hp : (lam / (N * l)) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
      have h0' : 0 ≤ C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2) * lam := by positivity
      calc C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam)
          = C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2) * lam * (lam / (N * l)) ^ k := by ring
        _ ≤ C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2) * lam * 1 := mul_le_mul_of_nonneg_left hp h0'
        _ = C₁ * (γ + CX) ^ e₁ * (G0 * lam / (N * l) ^ 2) := by ring
    linarith
  have hD : ∀ b : Fin 2, ‖Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0‖ ≤
      (K + 1) * (2 * β) := by
    intro b
    have hsum : Layer.pdC b (ARing rg xc N (Layer.phiL l X) g K) 0 =
        ∑ k ∈ Finset.range (K + 1), Layer.pdC b (aRing rg xc N (Layer.phiL l X) g k) 0 := by
      unfold Layer.pdC
      have : ARing rg xc N (Layer.phiL l X) g K = fun x ↦ ∑ k ∈ Finset.range (K + 1),
          aRing rg xc N (Layer.phiL l X) g k x := by
        rfl
      rw [this, fderiv_fun_sum fun k _ ↦ (hAd k 0), sum_apply]
    rw [hsum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (K + 1), ‖Layer.pdC b (aRing rg xc N (Layer.phiL l X) g k) 0‖
        ≤ ∑ k ∈ Finset.range (K + 1), 2 * β :=
          Finset.sum_le_sum fun k hk ↦ ((hpt k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).2 b)
      _ = (K + 1) * (2 * β) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  set a : ℝ := rg.radN xc 0 * g 0 / (N ^ 2 * Layer.gradSq (Layer.phiL l X) 0) with ha
  have ha0 : aRing rg xc N (Layer.phiL l X) g 0 0 = (a : ℂ) := by
    rw [ha, Complex.ofReal_div]; rfl
  set S : ℂ := ∑ k ∈ Finset.range K, aRing rg xc N (Layer.phiL l X) g (k + 1) 0 with hS
  have hAeq : ARing rg xc N (Layer.phiL l X) g K 0 = (a : ℂ) + S := by
    rw [← ha0, hS]
    change (∑ k ∈ Finset.range (K + 1), aRing rg xc N (Layer.phiL l X) g k 0) = _
    rw [Finset.sum_range_succ']; ring
  have hSb : ‖S‖ ≤ K * (2 * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l))))) := by
    rw [hS]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range K, ‖aRing rg xc N (Layer.phiL l X) g (k + 1) 0‖
        ≤ ∑ k ∈ Finset.range K, 2 *
          (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)))) := by
          refine Finset.sum_le_sum fun k hk ↦
              ((hpt (k + 1) (by have := Finset.mem_range.1 hk; omega)).1).trans ?_
          have hp : (lam / (N * l)) ^ (k + 1) ≤ lam / (N * l) := by
            rw [pow_succ]
            exact mul_le_of_le_one_left hq0 (pow_le_one₀ hq0 hq1)
          have h0' : 0 ≤ 2 * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2)) := by positivity
          calc 2 * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * ↑l) ^ 2 * (lam / (N * ↑l)) ^ (k + 1)))
              = 2 * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2)) * (lam / (N * l)) ^ (k + 1) := by ring
            _ ≤ 2 * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2)) * (lam / (N * l)) :=
              mul_le_mul_of_nonneg_left hp h0'
            _ = 2 * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * ↑l) ^ 2 * (lam / (N * ↑l)))) := by ring
      _ = K * (2 * (C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l))))) := by norm_num
  have haη : |a| * ‖η‖ ≤ 3 * rg.radN xc 0 * |g 0| / (N * l) := by
    have hgs : 0 < Layer.gradSq X 0 := by have := hgs9 0 hz2; linarith
    have hwne : ‖w‖ ≠ 0 := hwpos.ne'
    have e1 : |a| * ‖η‖ = rg.radN xc 0 * |g 0| / (N * l * ‖w‖) := by
      have hden : 0 < N ^ 2 * ((l : ℝ) ^ 2 * Layer.gradSq X 0) := by positivity
      rw [ha, hηn, abs_div, abs_mul, abs_of_pos hrpos, hGφ, abs_of_pos hden, ← hwsq]
      field_simp
    rw [e1, div_le_div_iff₀ (by positivity) hNl]
    calc rg.radN xc 0 * |g 0| * (N * l) = rg.radN xc 0 * |g 0| * (N * l) * 1 := by ring
      _ ≤ rg.radN xc 0 * |g 0| * (N * l) * (3 * ‖w‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 3 * rg.radN xc 0 * |g 0| * (N * l * ‖w‖) := by ring
  have hval := vK_ring_apply_zero rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ
  rw [← hw] at hval
  obtain ⟨hn1, hn2⟩ := displacedSiteJets_ring_nodealg_aux (rg.radN xc 0) hrpos ϑ a
      ((l : ℝ) * N) (‖w‖⁻¹) S
    (Layer.pdC 0 (ARing rg xc N (Layer.phiL l X) g K) 0)
      (Layer.pdC 1 (ARing rg xc N (Layer.phiL l X) g K) 0)
    (ARing rg xc N (Layer.phiL l X) g K 0) hAeq w η
      (vKRing rg xc N (Layer.phiL l X) ϑ g K 0) hηt hval
  have hDD : ‖Layer.pdC 0 (ARing rg xc N (Layer.phiL l X) g K) 0‖ +
      ‖Layer.pdC 1 (ARing rg xc N (Layer.phiL l X) g K) 0‖ ≤
      4 * (K + 1) * β := by linarith [hD 0, hD 1]
  constructor
  · refine hn1.trans ?_
    have hηle : ‖η‖ ≤ l * N * (4 * (γ + CX)) := by
      rw [hηn]; exact mul_le_mul_of_nonneg_left hwle (by positivity)
    have t1 : (rg.radN xc 0)⁻¹ * (2 * ‖η‖ * (|a| * |Real.sin ϑ|)) ≤
        6 * (|Real.sin ϑ| * |g 0| / (N * l)) := by
      have : 2 * ‖η‖ * (|a| * |Real.sin ϑ|) = 2 * |Real.sin ϑ| * (|a| * ‖η‖) := by ring
      rw [this]
      calc (rg.radN xc 0)⁻¹ * (2 * |Real.sin ϑ| * (|a| * ‖η‖))
          ≤ (rg.radN xc 0)⁻¹ * (2 * |Real.sin ϑ| * (3 * rg.radN xc 0 * |g 0| / (N * l))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haη (by positivity))
              (inv_nonneg.2 hrpos.le)
        _ = 6 * (|Real.sin ϑ| * |g 0| / (N * l)) := by
            have hrr : (rg.radN xc 0)⁻¹ * rg.radN xc 0 = 1 := inv_mul_cancel₀ hrpos.ne'
            linear_combination (6 * (|Real.sin ϑ| * |g 0| / (N * l))) * hrr
    have t2 : (rg.radN xc 0)⁻¹ * (2 * ‖η‖ * ‖S‖) ≤ 32 * K * rg.r₀⁻¹ * C₁ * (γ + CX) ^ (e₁ + 1) *
        (G0 * lam / (N * l) ^ 2) := by
      have hS' : ‖S‖ ≤ 2 * K * C₁ * (γ + CX) ^ e₁ * (G0 * lam / (N * l) ^ 2) / (N * l) := by grind
      have hηS : 2 * ‖η‖ * ‖S‖ ≤
          2 * (l * N * (4 * (γ + CX))) *
          (2 * K * C₁ * (γ + CX) ^ e₁ * (G0 * lam / (N * l) ^ 2) / (N * l)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hηle (by norm_num)) hS' (norm_nonneg _)
          (by positivity)
      have e2 : 2 * (l * N * (4 * (γ + CX))) *
          (2 * K * C₁ * (γ + CX) ^ e₁ * (G0 * lam / (N * l) ^ 2) / (N * l)) =
          16 * K * C₁ * (γ + CX) ^ (e₁ + 1) * (G0 * lam / (N * l) ^ 2) := by
        have hLinv : (l : ℝ) * N * (N * l)⁻¹ = 1 := by
          rw [mul_comm (l : ℝ) N]; exact mul_inv_cancel₀ hNl.ne'
        rw [pow_succ, div_eq_mul_inv _ (N * (l : ℝ))]
        linear_combination (16 * (K : ℝ) * C₁ * (γ + CX) ^ e₁ * (γ + CX) *
            (G0 * lam / (N * l) ^ 2)) * hLinv
      rw [e2] at hηS
      calc (rg.radN xc 0)⁻¹ * (2 * ‖η‖ * ‖S‖) ≤
            (2 * rg.r₀⁻¹) * (16 * K * C₁ * (γ + CX) ^ (e₁ + 1) * (G0 * lam / (N * l) ^ 2)) :=
            mul_le_mul hrinv hηS (by positivity) (by positivity)
        _ = 32 * K * rg.r₀⁻¹ * C₁ * (γ + CX) ^ (e₁ + 1) * (G0 * lam / (N * l) ^ 2) := by ring
    have t3 : (rg.radN xc 0)⁻¹ * (4 * (K + 1) * β) ≤ 8 * (K + 1) * rg.r₀⁻¹ * C₁ * (γ + CX) ^
        (e₁ + 1) * (G0 * lam / (N * l) ^ 2) := by
      have hβ' : β ≤ C₁ * (γ + CX) ^ (e₁ + 1) * (G0 * lam / (N * l) ^ 2) := by
        rw [hβ, pow_succ]
        have h0' : 0 ≤ C₁ * (γ + CX) ^ e₁ * (G0 * lam / (N * l) ^ 2) := by positivity
        calc C₁ * (γ + CX) ^ e₁ * (G0 * lam / (N * ↑l) ^ 2) =
              C₁ * (γ + CX) ^ e₁ * (G0 * lam / (N * ↑l) ^ 2) * 1 := by ring
          _ ≤ C₁ * (γ + CX) ^ e₁ * (G0 * lam / (N * ↑l) ^ 2) * (γ + CX) :=
            mul_le_mul_of_nonneg_left hb1 h0'
          _ = C₁ * ((γ + CX) ^ e₁ * (γ + CX)) * (G0 * lam / (N * ↑l) ^ 2) := by ring
      calc (rg.radN xc 0)⁻¹ * (4 * (K + 1) * β) ≤
            (2 * rg.r₀⁻¹) * (4 * (K + 1) * (C₁ * (γ + CX) ^ (e₁ + 1) * (G0 * lam / (N * l) ^ 2))) :=
            mul_le_mul hrinv (mul_le_mul_of_nonneg_left hβ' (by positivity)) (by positivity)
              (by positivity)
        _ = 8 * (K + 1) * rg.r₀⁻¹ * C₁ * (γ + CX) ^ (e₁ + 1) * (G0 * lam / (N * l) ^ 2) := by ring
    have hpos : 0 ≤ rg.r₀⁻¹ * C₁ * (γ + CX) ^ (e₁ + 1) * (G0 * lam / (N * l) ^ 2) := by positivity
    calc (rg.radN xc 0)⁻¹ * (‖Layer.pdC 0 (ARing rg xc N (Layer.phiL l X) g K) 0‖ +
        ‖Layer.pdC 1 (ARing rg xc N (Layer.phiL l X) g K) 0‖ +
          2 * ‖η‖ * (|a| * |Real.sin ϑ| + ‖S‖))
        = (rg.radN xc 0)⁻¹ * (‖Layer.pdC 0 (ARing rg xc N (Layer.phiL l X) g K) 0‖ +
          ‖Layer.pdC 1 (ARing rg xc N (Layer.phiL l X) g K) 0‖) +
            (rg.radN xc 0)⁻¹ * (2 * ‖η‖ * (|a| * |Real.sin ϑ|)) +
              (rg.radN xc 0)⁻¹ * (2 * ‖η‖ * ‖S‖) := by ring
      _ ≤ (rg.radN xc 0)⁻¹ * (4 * (K + 1) * β) +
          (rg.radN xc 0)⁻¹ * (2 * ‖η‖ * (|a| * |Real.sin ϑ|)) +
            (rg.radN xc 0)⁻¹ * (2 * ‖η‖ * ‖S‖) := by
          have := mul_le_mul_of_nonneg_left hDD (inv_nonneg.2 hrpos.le)
          linarith [this]
      _ ≤ 8 * (K + 1) * rg.r₀⁻¹ * C₁ * (γ + CX) ^ (e₁ + 1) * (G0 * lam / (N * l) ^ 2) +
          6 * (|Real.sin ϑ| * |g 0| / (N * l)) +
            32 * K * rg.r₀⁻¹ * C₁ * (γ + CX) ^ (e₁ + 1) * (G0 * lam / (N * l) ^ 2) :=
              add_le_add (add_le_add t3 t1) t2
      _ ≤ 6 * (|Real.sin ϑ| * |g 0| / (N * l)) + 40 * (K + 1) * rg.r₀⁻¹ * C₁ * (γ + CX) ^ (e₁ + 1) *
          (G0 * lam / (N * l) ^ 2) := by
          linarith
  · refine hn2.trans ?_
    rw [abs_of_pos (inv_pos.2 hwpos), inv_mul_cancel₀ hwpos.ne', one_mul]
    calc (rg.radN xc 0)⁻¹ * (‖Layer.pdC 0 (ARing rg xc N (Layer.phiL l X) g K) 0‖ +
        ‖Layer.pdC 1 (ARing rg xc N (Layer.phiL l X) g K) 0‖)
        ≤ (2 * rg.r₀⁻¹) * (4 * (K + 1) * β) := mul_le_mul hrinv hDD (by positivity) (by positivity)
      _ = 8 * (K + 1) * rg.r₀⁻¹ * C₁ * (γ + CX) ^ e₁ * (G0 * lam / (N * l) ^ 2) := by rw [hβ]; ring

/-- Monotonicity of `c P ^ e S` in `c` and `e` for `P ≥ 1`. -/
private theorem displacedSiteJets_ring_mono_aux {c C P S : ℝ} {e E : ℕ} (hc : c ≤ C) (he : e ≤ E)
    (hP : 1 ≤ P) (hS : 0 ≤ S)
    (hc0 : 0 ≤ c) : c * P ^ e * S ≤ C * P ^ E * S :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul hc (pow_le_pow_right₀ hP he) (by positivity) (hc0.trans hc)) hS

/-- Every derivative of order `n ≤ imax` of the packet at any point is at most
`2 ^ imax (imax + 1) C45 (γ + CX) ^ e45 G0 (N l) ^ n`. -/
private theorem displacedSiteJets_ring_scal_aux (rg : RingGeom) (imax : ℕ) (C45 : ℝ) (e45 : ℕ)
    (hC45 : 0 ≤ C45)
    (h45 : ∀ j, j ≤ imax → ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (ϑ : ℝ) (g : R2 → ℝ),
      ContDiff ℝ ∞ g → tsupport g ⊆ Metric.ball (0 : R2) ℓ' →
      Analysis.cnorm j (fun x ↦ g x * Real.sin (Layer.phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C45 * (γ + CX) ^ e45 * ∑ i ∈ Finset.range (j + 1),
            Analysis.cn i g * (N * l) ^ (j - i)) ∧
        Analysis.cnorm j (fun x ↦ g x * Real.cos (Layer.phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C45 * (γ + CX) ^ e45 * ∑ i ∈ Finset.range (j + 1),
            Analysis.cn i g * (N * l) ^ (j - i)))
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (G0 lam : ℝ) (hE : EnvHypRing rg g ℓ' G0 lam (N * l) imax)
    (hlam0 : 0 ≤ lam) (ϑ : ℝ)
    (y : R2) (n : ℕ) (hn : n ≤ imax) :
    ‖iteratedFDeriv ℝ n (Layer.packet N l X ϑ g) y‖ ≤
      (2 ^ imax * (imax + 1) * C45) * (γ + CX) ^ e45 *
      (G0 * (N * l) ^ n) := by
  have hb0 : 0 ≤ γ + CX := by linarith [h.one_le_γ, h.CX_pos]
  have hG0 := hE.G0_nonneg
  have hXs : ContDiff ℝ ∞ X := contDiff_of_phaseHypRing X M γ CX ℓ' h.hx
  have hcn := displacedSiteJets_ring_scal_cn_aux rg imax C45 e45 hC45 h45 X M γ CX ℓ' h N hN l hl g
      G0 lam hE hlam0 ϑ n hn
  have hpk := (Layer.contDiff_packet hXs hE.smooth hE.supp N l ϑ).1
  have hB0 : 0 ≤ C45 * (γ + CX) ^ e45 * ((n + 1) * G0 * (N * l) ^ n) := by positivity
  have hbr := displacedSiteJets_ring_bridge_aux _ hpk y n _ fun w hw ↦
    Analysis.abs_iterPartial_le_of_cnorm_le hB0 hcn w (le_of_eq hw) y
  refine hbr.trans ?_
  have h2 : (2 : ℝ) ^ n ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) hn
  have hn1 : (n : ℝ) + 1 ≤ imax + 1 := by cas
  have hrest : 0 ≤ C45 * (γ + CX) ^ e45 * (G0 * (N * l) ^ n) := by positivity
  calc (2 : ℝ) ^ n * (C45 * (γ + CX) ^ e45 * ((n + 1) * G0 * (N * l) ^ n))
      = (2 ^ n * (n + 1)) * (C45 * (γ + CX) ^ e45 * (G0 * (N * l) ^ n)) := by ring
    _ ≤ (2 ^ imax * (imax + 1)) * (C45 * (γ + CX) ^ e45 * (G0 * (N * l) ^ n)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h2 hn1 (by positivity) (by positivity)) hrest
    _ = (2 ^ imax * (imax + 1) * C45) * (γ + CX) ^ e45 * (G0 * (N * l) ^ n) := by ring

/-- Derivatives of order `n` of the recentred velocity at offsets `|y| ≤ ℓ'` are at most the tail
term `G0 (2 N l) ^ n (λ / (N l)) ^ (K + 1)` plus `G0 (N l) ^ n / (N l)`, with constants polynomial
in `γ + CX`. -/
private theorem displacedSiteJets_ring_velpt_aux (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts rg.r₀ Kop)
    (xc : R2) (hxc : rg.NodeOK xc) (imax : ℕ) (C45 : ℝ) (e45 : ℕ) (hC45 : 0 ≤ C45)
    (h45 : ∀ j, j ≤ imax → ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (ϑ : ℝ) (g : R2 → ℝ),
      ContDiff ℝ ∞ g → tsupport g ⊆ Metric.ball (0 : R2) ℓ' →
      Analysis.cnorm j (fun x ↦ g x * Real.sin (Layer.phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C45 * (γ + CX) ^ e45 * ∑ i ∈ Finset.range (j + 1),
            Analysis.cn i g * (N * l) ^ (j - i)) ∧
        Analysis.cnorm j (fun x ↦ g x * Real.cos (Layer.phaseΦ N l X ϑ x)) ≤
          ENNReal.ofReal (C45 * (γ + CX) ^ e45 * ∑ i ∈ Finset.range (j + 1),
            Analysis.cn i g * (N * l) ^ (j - i)))
    (C₂ : ℝ) (e₂ : ℕ) (hC₂ : 0 ≤ C₂) (Cz : ℝ) (ez : ℕ) (hCz : 0 ≤ Cz)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (G0 lam : ℝ) (hE : EnvHypRing rg g ℓ' G0 lam (N * l) imax)
    (hlam0 : 0 ≤ lam) (K : ℕ)
    (hsb : ∀ j, j + 2 * K + 1 ≤ imax →
        Layer.cnormV j (vParSRing rg xc N l X g K) ≤
          ENNReal.ofReal (C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * lam ^ j)) ∧
        Layer.cnormV j (vParCRing rg xc N l X g K) ≤
          ENNReal.ofReal (C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * lam ^ j)) ∧
        Layer.cnormV j (vPerpSRing rg xc N l X g K) ≤
          ENNReal.ofReal (C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)) ∧
        Layer.cnormV j (vPerpCRing rg xc N l X g K) ≤
          ENNReal.ofReal (C₂ * (γ + CX) ^ e₂ * (G0 / (N * l) * (lam / (N * l)) * lam ^ j)))
    (ϑ : ℝ)
    (hz : ∀ j, j + 2 * K + 2 ≤ imax →
        cnormVOn (halfPlaneN rg xc) j (fun x ↦
          KN Kop xc (Layer.packet N l X ϑ g) x - vKRing rg xc N (Layer.phiL l X) ϑ g K x) ≤
          ENNReal.ofReal (Cz * (γ + CX) ^ ez * (G0 * (2 * N * l) ^ j * (lam / (N * l)) ^ (K + 1))))
    (y : R2) (hy : ‖y‖ ≤ ℓ') (n : ℕ) (hn : n + 2 * K + 2 ≤ imax) (i : Fin 2) :
    ‖iteratedFDeriv ℝ n (fun x ↦ KN Kop xc (Layer.packet N l X ϑ g) x i) y‖ ≤
      (2 ^ imax * Cz) * (γ + CX) ^ ez * (G0 * ((2 * N * l) ^ n * (lam / (N * l)) ^ (K + 1))) +
        (2 ^ imax * (imax + 1) * (4 * C45 * C₂)) * (γ + CX) ^ (e45 + e₂) *
          (G0 * (N * l) ^ n / (N * l)) := by
  have hb0 : 0 ≤ γ + CX := by linarith [h.one_le_γ, h.CX_pos]
  have hG0 := hE.G0_nonneg
  have hℓR : ℓ' ≤ rg.R₀ / 2 := h.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR := rg.R₀_pos
  obtain ⟨hUo, hball, hKNi⟩ :=
    displacedSiteJets_ring_KN_aux rg Kop hK xc hxc X M γ CX ℓ' h N l g hE.smooth hE.supp ϑ i
  have hyH : y ∈ halfPlaneN rg xc := hball (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  obtain ⟨hvKs, hvKb⟩ := displacedSiteJets_ring_vK_cn_aux rg xc hxc imax C45 e45 hC45 h45 C₂ e₂ hC₂
      X M γ CX ℓ' h N hN l hl
    g G0 lam hE hlam0 K hsb ϑ i n (by omega)
  have hsize := hz n hn
  set bz : ℝ := Cz * (γ + CX) ^ ez * (G0 * (2 * N * l) ^ n * (lam / (N * l)) ^ (K + 1)) with hbz
  have hbz0 : 0 ≤ bz := by positivity
  set bv : ℝ := 4 * C45 * C₂ * (n + 1) * (γ + CX) ^ (e45 + e₂) * G0 * (N * l) ^ n / (N * l) with hbv
  have hbv0 : 0 ≤ bv := by positivity
  have hDi : Analysis.cnormOn (halfPlaneN rg xc) n
      (fun x ↦ KN Kop xc (Layer.packet N l X ϑ g) x i -
        vKRing rg xc N (Layer.phiL l X) ϑ g K x i) ≤
        ENNReal.ofReal bz := by
    have hs' := hsize; unfold cnormVOn at hs'
    have hc :
        (fun x ↦ (KN Kop xc (Layer.packet N l X ϑ g) x -
          vKRing rg xc N (Layer.phiL l X) ϑ g K x) i) =
        fun x ↦ KN Kop xc (Layer.packet N l X ϑ g) x i -
          vKRing rg xc N (Layer.phiL l X) ϑ g K x i := by
      rfl
    rw [← hc]
    fin_cases i
    · exact (le_max_left _ _).trans hs'
    · exact (le_max_right _ _).trans hs'
  have hmain := displacedSiteJets_ring_vel_aux hUo hKNi hvKs hyH n hbz0 hbv0 hDi hvKb
  refine hmain.trans ?_
  have h2 : (2 : ℝ) ^ n ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) (by omega)
  have hn1 : (n : ℝ) + 1 ≤ imax + 1 := by cas
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [hbz, show (2 : ℝ) ^ n *
        (Cz * (γ + CX) ^ ez * (G0 * (2 * N * l) ^ n * (lam / (N * l)) ^ (K + 1))) =
      2 ^ n * (Cz * (γ + CX) ^ ez * (G0 * ((2 * N * l) ^ n * (lam / (N * l)) ^ (K + 1)))) by ring,
      show (2 : ℝ) ^ imax * Cz * (γ + CX) ^ ez *
        (G0 * ((2 * N * l) ^ n * (lam / (N * l)) ^ (K + 1))) =
        2 ^ imax * (Cz * (γ + CX) ^ ez *
          (G0 * ((2 * N * l) ^ n * (lam / (N * l)) ^ (K + 1)))) by ring]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  · rw [hbv, show (2 : ℝ) ^ n *
        (4 * C45 * C₂ * (n + 1) * (γ + CX) ^ (e45 + e₂) * G0 * (N * l) ^ n / (N * l)) =
      (2 ^ n * (n + 1)) * ((4 * C45 * C₂) * (γ + CX) ^ (e45 + e₂) *
        (G0 * (N * l) ^ n / (N * l))) by ring,
      show (2 : ℝ) ^ imax * (imax + 1) * (4 * C45 * C₂) * (γ + CX) ^ (e45 + e₂) *
        (G0 * (N * l) ^ n / (N * l)) =
        (2 ^ imax * (imax + 1)) *
          ((4 * C45 * C₂) * (γ + CX) ^ (e45 + e₂) * (G0 * (N * l) ^ n / (N * l))) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h2 hn1 (by positivity) (by positivity))
        (by positivity)

set_option maxHeartbeats 400000 in
-- 251002 heartbeats: 26 `positivity`, 13 `omega`, 11 `linarith`; 202-line proof, 10-line statement
/-- The displaced site jets of a ring packet. For an admissible node, a phase in the ring regime, an
envelope satisfying `EnvHypRing` and `2 K + 3 ≤ imax`, every displacement `d ≤ ℓ'` gives
`DisplacedSiteJets` with bounds `C (γ + CX) ^ e G0` and `C (γ + CX) ^ e`, tail
`2 N l (λ / (N l)) ^ (K + 1)` and orders `imax` and `imax - 2 K - 2`. -/
theorem displacedSiteJets_ring :
    ∀ (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2), Ring3D.KaxiFacts rg.r₀ Kop →
    ∀ (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHypRing rg g ℓ' G0 lam (N * l) imax →
    ∀ (K : ℕ), 2 * K + 3 ≤ imax → ∀ (ϑ d : ℝ), 0 ≤ d → d ≤ ℓ' →
      DisplacedSiteJets rg Kop xc X N l ϑ g lam (C * (γ + CX) ^ e * G0) (C * (γ + CX) ^ e)
        ((2 * N * l) * (lam / (N * l)) ^ (K + 1)) d imax (imax - 2 * K - 2) := by
  intro rg Kop hK imax
  obtain ⟨C45, hC45, e45, h45⟩ := displacedSiteJets_ring_l45_aux rg imax
  obtain ⟨C₁, hC₁, e₁, hak⟩ := exists_cnormOnC_aRing_le rg imax
  obtain ⟨Cz, hCz, ez, hz⟩ := exists_cnormVOn_KN_packet_sub_vK_ring_le rg Kop hK imax
  obtain ⟨C₂, hC₂, e₂, hsb⟩ := exists_cnormV_vParts_ring_le rg imax
  obtain ⟨Cs, hCs, es, hs⟩ := fderiv_KN_packet_approx rg Kop hK imax
  obtain ⟨Cv, hCv, ev, hv⟩ := norm_KN_packet_zero_le rg Kop hK imax
  have hr0 := rg.r₀_pos
  have hri : 0 ≤ rg.r₀⁻¹ := inv_nonneg.2 hr0.le
  have hA1 : 0 ≤ (2 : ℝ) ^ imax * (imax + 1) * C45 := by positivity
  have hA2 : 0 ≤ (2 : ℝ) ^ imax * Cz := by positivity
  have hA3 : 0 ≤ (2 : ℝ) ^ imax * (imax + 1) * (4 * C45 * C₂) := by positivity
  have hA8 : 0 ≤ 40 * (imax : ℝ) * rg.r₀⁻¹ * C₁ := by positivity
  refine ⟨2 ^ imax * (imax + 1) * C45 + 2 ^ imax * Cz + 2 ^ imax * (imax + 1) * (4 * C45 * C₂) +
      2 * Cz + Cs + Cv + 6 +
    40 * imax * rg.r₀⁻¹ * C₁, by positivity, e45 + e₁ + e₂ + ez + es + ev + 1, ?_⟩
  set CC : ℝ := 2 ^ imax * (imax + 1) * C45 + 2 ^ imax * Cz + 2 ^ imax * (imax + 1) *
      (4 * C45 * C₂) + 2 * Cz + Cs + Cv + 6 +
    40 * imax * rg.r₀⁻¹ * C₁ with hCC
  set EE : ℕ := e45 + e₁ + e₂ + ez + es + ev + 1
  intro xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE K hKi ϑ d _ hdℓ
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hℓ := h.ℓ'_pos
  have hℓ1 : ℓ' ≤ 1 := h.ℓ'_le.trans (min_le_left _ _)
  have hP1 : 1 ≤ γ + CX := by linarith
  have hG0 := hE.G0_nonneg
  have hlam1 : 1 ≤ lam := by
    have hlampos : 0 < lam := lt_of_lt_of_le (inv_pos.2 hr0) hE.r0inv_le_lam
    nlinarith only [hE.lam_ell, hℓ1, hlampos, hℓ]
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam1
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl : 0 < N * l := by positivity
  have hNl1 : 1 ≤ N * l := one_le_mul_of_one_le_of_one_le hN hl1
  have hQ0 : 0 ≤ hessSize X := by unfold hessSize; positivity
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hXs : ContDiff ℝ ∞ X := contDiff_of_phaseHypRing X M γ CX ℓ' h.hx
  have hXd : Differentiable ℝ X := hXs.differentiable hinf
  have hgd : Differentiable ℝ g := hE.smooth.differentiable hinf
  have hKI : (K : ℝ) + 1 ≤ imax := by exact_mod_cast (show K + 1 ≤ imax by omega)
  set εK : ℝ := (2 * N * l) * (lam / (N * l)) ^ (K + 1) with hεK
  have hqε : (lam / (N * l)) ^ (K + 1) ≤ εK := by
    rw [hεK]; exact le_mul_of_one_le_left (by positivity) (by nlinarith)
  have key : ∀ (c : ℝ) (e : ℕ) (S : ℝ), 0 ≤ c → c ≤ CC → e ≤ EE → 0 ≤ S →
      c * (γ + CX) ^ e * S ≤ CC * (γ + CX) ^ EE * S := fun c e S hc0 hc he hS ↦
    displacedSiteJets_ring_mono_aux hc he hP1 hS hc0
  have hscal : ∀ (y : R2) (n : ℕ), n ≤ imax →
      ‖iteratedFDeriv ℝ n (Layer.packet N l X ϑ g) y‖ ≤ CC * (γ + CX) ^ EE * G0 * (N * l) ^ n := by
    intro y n hn
    refine (displacedSiteJets_ring_scal_aux rg imax C45 e45 hC45 h45 X M γ CX ℓ' h N hN l hl g G0
        lam hE hlam0 ϑ y n hn).trans ?_
    rw [show CC * (γ + CX) ^ EE * G0 * (N * l) ^ n =
        CC * (γ + CX) ^ EE * (G0 * (N * l) ^ n) by ring]
    exact key _ _ _ hA1 (by rw [hCC]; linarith) (by omega) (by positivity)
  have hvel : ∀ (y : R2), ‖y‖ ≤ ℓ' → ∀ n : ℕ, n ≤ imax - 2 * K - 2 → ∀ i : Fin 2,
      ‖iteratedFDeriv ℝ n (fun x ↦ KN Kop xc (Layer.packet N l X ϑ g) x i) y‖ ≤
        CC * (γ + CX) ^ EE * G0 * ((N * l) ^ n / (N * l) + (2 * N * l) ^ n * εK) := by
    intro y hy n hn i
    have hn' : n + 2 * K + 2 ≤ imax := by omega
    have hpt := displacedSiteJets_ring_velpt_aux rg Kop hK xc hxc imax C45 e45 hC45 h45 C₂ e₂ hC₂ Cz
        ez hCz X M γ CX ℓ' h N hN
      l hl g G0 lam hE hlam0 K (fun j hj ↦ hsb xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE j K hj) ϑ
      (fun j hj ↦ hz xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE j K ϑ hj) y hy n hn' i
    refine hpt.trans ?_
    rw [show CC * (γ + CX) ^ EE * G0 * ((N * l) ^ n / (N * l) + (2 * N * l) ^ n * εK) =
      CC * (γ + CX) ^ EE * (G0 * ((2 * N * l) ^ n * εK)) + CC * (γ + CX) ^ EE *
        (G0 * (N * l) ^ n / (N * l)) by ring]
    refine add_le_add ((key _ _ _ hA2 (by rw [hCC]; linarith) (by omega) (by positivity)).trans ?_)
      (key _ _ _ hA3 (by rw [hCC]; linarith) (by omega) (by positivity))
    exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqε (by positivity)) hG0)
        (by positivity)
  have hsize0 := hz xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE 0 K ϑ (by omega)
  set bz0 : ℝ := Cz * (γ + CX) ^ ez * (G0 * (2 * N * l) ^ 0 * (lam / (N * l)) ^ (K + 1)) with hbz0d
  have hbz00 : 0 ≤ bz0 := by positivity
  have hD0 : ‖KN Kop xc (Layer.packet N l X ϑ g) 0 - vKRing rg xc N (Layer.phiL l X) ϑ g K 0‖ ≤
      2 * bz0 := by
    have := norm_apply_zero_le_of_cnormVOn rg xc hxc hbz00 hsize0
    exact this
  have hbzε : 2 * bz0 ≤ CC * (γ + CX) ^ EE * G0 * εK := by
    rw [hbz0d, pow_zero, mul_one, show 2 * (Cz * (γ + CX) ^ ez * (G0 * (lam / (N * l)) ^ (K + 1))) =
      (2 * Cz) * (γ + CX) ^ ez * (G0 * (lam / (N * l)) ^ (K + 1)) by ring,
      show CC * (γ + CX) ^ EE * G0 * εK = CC * (γ + CX) ^ EE * (G0 * εK) by ring]
    exact (key _ _ _ (by positivity) (by rw [hCC]; linarith) (by omega) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqε hG0) (by positivity))
  obtain ⟨hnb1, hnb2⟩ := displacedSiteJets_ring_nodebound_aux rg xc hxc X M γ CX ℓ' h N hN l hl g
      hE.smooth hE.supp K ϑ imax
    (by omega) C₁ e₁ hC₁ G0 lam hG0 hlam0 hE.lam_le (fun j k hjk ↦
      hak xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE j k hjk)
  have hsplit0 : KN Kop xc (Layer.packet N l X ϑ g) 0 =
      (KN Kop xc (Layer.packet N l X ϑ g) 0 - vKRing rg xc N (Layer.phiL l X) ϑ g K 0) +
        vKRing rg xc N (Layer.phiL l X) ϑ g K 0 := by abel
  have hlamQ : lam ≤ lam + hessSize X + rg.r₀⁻¹ := by linarith
  have hKC : ∀ a : ℝ, 0 ≤ a → a ≤ 40 → a * (K + 1) * C₁ * rg.r₀⁻¹ ≤ CC := by
    intro a _ ha'
    have h1 : a * (K + 1) * C₁ * rg.r₀⁻¹ ≤ 40 * imax * C₁ * rg.r₀⁻¹ := by
      have := mul_le_mul ha' hKI (by positivity) (by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hC₁) hri
    rw [hCC]; nlinarith
  have hrest : ∀ (a : ℝ) (e : ℕ), 0 ≤ a → a ≤ 40 → e ≤ EE →
      a * (K + 1) * rg.r₀⁻¹ * C₁ * (γ + CX) ^ e * (G0 * lam / (N * l) ^ 2) ≤
        CC * (γ + CX) ^ EE * G0 * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2) := by
    intro a e ha ha' he
    rw [show a * (K + 1) * rg.r₀⁻¹ * C₁ * (γ + CX) ^ e * (G0 * lam / (N * l) ^ 2) =
      (a * (K + 1) * C₁ * rg.r₀⁻¹) * (γ + CX) ^ e * (G0 * lam / (N * l) ^ 2) by ring,
      show CC * (γ + CX) ^ EE * G0 * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2) =
        CC * (γ + CX) ^ EE * (G0 * (lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2) by ring]
    refine (key _ _ _ (by positivity) (hKC a ha ha') he (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlamQ hG0) (by positivity))
        (by positivity)
  exact {
    scal := fun δ _ n hn ↦ hscal δ n hn
    scal_disp := fun δ _ n hn ↦ by
      have hpk := (Layer.contDiff_packet hXs hE.smooth hE.supp N l ϑ).1
      have hmv := displacedSiteJets_ring_mv_aux _ hpk n _ (fun y ↦ hscal y (n + 1) hn) δ
      refine hmv.trans (le_of_eq ?_); ring
    grad_node := displacedSiteJets_ring_grad_aux X g hXd hgd h.hx.zero N l ϑ
    vel := fun δ hδ n hn i ↦ hvel δ (hδ.trans hdℓ) n hn i
    vel_disp := fun δ hδ n hn i ↦ by
      have hconv : Convex ℝ (Metric.closedBall (0 : R2) ℓ') := convex_closedBall _ _
      have h0s : (0 : R2) ∈ Metric.closedBall (0 : R2) ℓ' := Metric.mem_closedBall_self hℓ.le
      have hδs : δ ∈ Metric.closedBall (0 : R2) ℓ' := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hδ.trans hdℓ
      obtain ⟨hUo, hball, hKNi⟩ :=
        displacedSiteJets_ring_KN_aux rg Kop hK xc hxc X M γ CX ℓ' h N l g hE.smooth hE.supp ϑ i
      have hℓR : ℓ' ≤ rg.R₀ / 2 := h.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hloc : ∀ y ∈ Metric.closedBall (0 : R2) ℓ', ∃ G : R2 → ℝ, ContDiff ℝ ∞ G ∧
          G =ᶠ[nhds y] (fun x ↦ KN Kop xc (Layer.packet N l X ϑ g) x i) := by
        intro y hy
        have hy' : ‖y‖ ≤ ℓ' := by rwa [Metric.mem_closedBall, dist_zero_right] at hy
        have hyH : y ∈ halfPlaneN rg xc :=
          hball (by rw [Metric.mem_ball, dist_zero_right]; linarith [rg.R₀_pos])
        obtain ⟨G, hG, V, hVo, hyV, -, hGV⟩ := displacedSiteJets_ring_loc_aux hUo hKNi hyH
        exact ⟨G, hG, Filter.eventually_of_mem (hVo.mem_nhds hyV) hGV⟩
      have hb : ∀ y ∈ Metric.closedBall (0 : R2) ℓ',
            ‖iteratedFDeriv ℝ (n + 1) (fun x ↦ KN Kop xc (Layer.packet N l X ϑ g) x i) y‖ ≤
          CC * (γ + CX) ^ EE * G0 * ((N * l) ^ (n + 1) / (N * l) + (2 * N * l) ^ (n + 1) * εK) := by
        intro y hy
        have hy' : ‖y‖ ≤ ℓ' := by rwa [Metric.mem_closedBall, dist_zero_right] at hy
        exact hvel y hy' (n + 1) hn i
      have := displacedSiteJets_ring_mvOn_aux hconv h0s hδs hloc n _ hb
      refine this.trans (le_of_eq ?_)
      rw [pow_succ (N * l) n, mul_div_assoc, div_self hNl.ne', mul_one]
    shear_node := by
      refine (hs xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE K hKi ϑ).trans ?_
      rw [show Cs * (γ + CX) ^ es * G0 * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) +
          2 * N * l * (lam / (N * l)) ^ (K + 1)) =
        Cs * (γ + CX) ^ es * (G0 * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) + εK)) by rw [hεK]; ring,
        show CC * (γ + CX) ^ EE * G0 * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) + εK) =
          CC * (γ + CX) ^ EE * (G0 * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) + εK)) by ring]
      exact key _ _ _ hCs (by rw [hCC]; linarith) (by omega) (by positivity)
    val_node := by
      rw [hsplit0]
      refine (norm_add_le _ _).trans ?_
      have h6 : 6 * (|Real.sin ϑ| * |g 0| / (N * l)) ≤
          CC * (γ + CX) ^ EE * (|Real.sin ϑ| * |g 0| / (N * l)) := by
        have := key 6 0 (|Real.sin ϑ| * |g 0| / (N * l)) (by norm_num) (by rw [hCC]; linarith)
            (Nat.zero_le _) (by positivity)
        simpa using this
      calc ‖KN Kop xc (Layer.packet N l X ϑ g) 0 - vKRing rg xc N (Layer.phiL l X) ϑ g K 0‖ +
            ‖vKRing rg xc N (Layer.phiL l X) ϑ g K 0‖
          ≤ 2 * bz0 + (6 * (|Real.sin ϑ| * |g 0| / (N * l)) +
              40 * (K + 1) * rg.r₀⁻¹ * C₁ * (γ + CX) ^ (e₁ + 1) *
                (G0 * lam / (N * l) ^ 2)) := add_le_add hD0 hnb1
        _ ≤ CC * (γ + CX) ^ EE * G0 * εK + (CC * (γ + CX) ^ EE * (|Real.sin ϑ| * |g 0| / (N * l)) +
              CC * (γ + CX) ^ EE * G0 * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2)) :=
            add_le_add hbzε (add_le_add h6 (hrest 40 (e₁ + 1) (by norm_num) le_rfl (by omega)))
        _ = CC * (γ + CX) ^ EE * (|Real.sin ϑ| * |g 0| / (N * l)) +
              CC * (γ + CX) ^ EE * G0 * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2 + εK) := by ring
    val_node_sup := by
      refine (hv xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hE K (by omega) ϑ).trans ?_
      rw [show Cv * (γ + CX) ^ ev * G0 * (1 / (N * l) + (lam / (N * l)) ^ (K + 1)) =
        Cv * (γ + CX) ^ ev * (G0 * (1 / (N * l) + (lam / (N * l)) ^ (K + 1))) by ring,
        show CC * (γ + CX) ^ EE * G0 * (1 / (N * l) + εK) =
          CC * (γ + CX) ^ EE * (G0 * (1 / (N * l) + εK)) by ring]
      refine (key _ _ _ hCv (by rw [hCC]; linarith) (by omega) (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hG0) (by positivity)
    val_node_normal := by
      have hξ1 : ‖(‖Layer.gradV X 0‖⁻¹ • Layer.gradV X 0 : R2)‖ ≤ 1 := by
        rw [norm_smul, norm_inv, norm_norm]
        by_cases h0 : ‖Layer.gradV X 0‖ = 0
        · rw [h0]; simp
        · rw [inv_mul_cancel₀ h0]
      rw [hsplit0, inner_add_right]
      refine (abs_add_le _ _).trans ?_
      have h1 : |inner ℝ (‖Layer.gradV X 0‖⁻¹ • Layer.gradV X 0)
          (KN Kop xc (Layer.packet N l X ϑ g) 0 - vKRing rg xc N (Layer.phiL l X) ϑ g K 0)| ≤
            2 * bz0 :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul hξ1 hD0 (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
      calc |inner ℝ (‖Layer.gradV X 0‖⁻¹ • Layer.gradV X 0) (KN Kop xc (Layer.packet N l X ϑ g) 0 -
            vKRing rg xc N (Layer.phiL l X) ϑ g K 0)| +
            |inner ℝ (‖Layer.gradV X 0‖⁻¹ • Layer.gradV X 0)
                (vKRing rg xc N (Layer.phiL l X) ϑ g K 0)|
          ≤ 2 * bz0 + 8 * (K + 1) * rg.r₀⁻¹ * C₁ * (γ + CX) ^ e₁ * (G0 * lam / (N * l) ^ 2) :=
              add_le_add h1 hnb2
        _ ≤ CC * (γ + CX) ^ EE * G0 * εK + CC * (γ + CX) ^ EE * G0 *
            ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2) :=
            add_le_add hbzε (hrest 8 e₁ (by norm_num) (by norm_num) (by omega))
        _ = CC * (γ + CX) ^ EE * G0 * ((lam + hessSize X + rg.r₀⁻¹) / (N * l) ^ 2 + εK) := by ring }

end Layer
end Ring
end EulerBlowup
