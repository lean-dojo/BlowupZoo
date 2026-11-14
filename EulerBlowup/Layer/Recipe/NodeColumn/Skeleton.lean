/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Layer.Recipe.Tables

/-!
# The skeleton of the node column bound

We read the parts of the packet velocity of the ring recipe at the node
(`node_column_ring_s_cyl_1_aux_N2`) and the Duhamel envelopes at the node, mode by mode
(`node_column_ring_s_unq_1_aux_nodeId`, `node_column_ring_s_for_2_aux_duhamelNode`). The first
piece and the insertion force are flat at the node (`node_column_ring_s_for_2_aux_flat`), so only
some rows of the forces survive there: G4 and G5 for the swirl, and O3, O4, O9, O10, O12, O13 and
O14 for the vorticity (`node_column_ring_s_for_2_aux_sumG0`, `node_column_ring_s_for_2_aux_sumO0`).
From these `node_column_ring_s_for_2_aux_skel` assembles the skeleton of the node column bound for
each piece.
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

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The parallel `sin` velocity part at the node, written out. -/
theorem node_column_ring_s_cyl_1_aux_parS0 (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ)
    (X : R2 → ℝ) (g : R2 → ℝ)
    (K : ℕ) : vParSRing rg xc N l X g K 0 =
      ((rg.radN xc 0)⁻¹ * (N * l * (ARing rg xc N (Layer.phiL l X) g K 0).re)) • perpGrad X 0 := by
  rfl

/-- The parallel `cos` velocity part at the node, written out. -/
theorem node_column_ring_s_cyl_1_aux_parC0 (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ)
    (X : R2 → ℝ) (g : R2 → ℝ)
    (K : ℕ) : vParCRing rg xc N l X g K 0 =
      ((rg.radN xc 0)⁻¹ * (N * l * (ARing rg xc N (Layer.phiL l X) g K 0).im)) • perpGrad X 0 := by
  rfl

/-- The perpendicular `sin` velocity part at the node, written out. -/
private theorem node_column_ring_s_cyl_1_aux_perpS0 (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ)
    (X : R2 → ℝ) (g : R2 → ℝ)
    (K : ℕ) : vPerpSRing rg xc N l X g K 0 =
      (rg.radN xc 0)⁻¹ • perpGrad (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) 0 := rfl

/-- The perpendicular `cos` velocity part at the node, written out. -/
private theorem node_column_ring_s_cyl_1_aux_perpC0 (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ)
    (X : R2 → ℝ) (g : R2 → ℝ)
    (K : ℕ) : vPerpCRing rg xc N l X g K 0 =
      -((rg.radN xc 0)⁻¹ • perpGrad (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) 0) := rfl

/-- The leading amplitude `a₀` is real, and its first derivatives at the node are at most
`(9 (|g(0)| + r |∂g(0)|) + 648 r (γ + CX) |g(0)| |Hess X|) / (N l)²`. -/
private theorem node_column_ring_s_cyl_1_aux_a0 (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (b : Fin 2) :
    (∀ y, (aRing rg xc N (Layer.phiL l X) g 0 y).im = 0) ∧
    |pd b (fun y ↦ (aRing rg xc N (Layer.phiL l X) g 0 y).re) 0| ≤
      (9 * (|g 0| + rg.radN xc 0 * |pd b g 0|) + 648 * rg.radN xc 0 *
        (γ + CX) * |g 0| * hessSize X) / (N * l) ^ 2 := by
  obtain ⟨hXs, hXb⟩ := abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' h
  have hℓ := h.ℓ'_pos
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have h0b : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') := Metric.mem_ball_self (by linarith)
  have hgs9 : 1 / 9 ≤ Layer.gradSq X 0 := one_ninth_le_gradSq_ring rg X M γ CX ℓ' h 0 h0b
  obtain ⟨hradC, hradf⟩ := contDiff_radN_affine rg xc
  have hrc : 5 * rg.r₀ / 8 ≤ rg.radN xc 0 :=
    five_mul_r0_div_eight_le_radN rg xc hxc 0 (Metric.mem_ball_self rg.R₀_pos)
  have hrc0 : 0 < rg.radN xc 0 := by linarith [rg.r₀_pos]
  have hre : ∀ y, aRing rg xc N (Layer.phiL l X) g 0 y =
      ((rg.radN xc y * g y / (N ^ 2 * Layer.gradSq (Layer.phiL l X) y) : ℝ) : ℂ) := by
    intro y
    change ((rg.radN xc y * g y : ℝ) : ℂ) / ((N ^ 2 * Layer.gradSq (Layer.phiL l X) y : ℝ) : ℂ) = _
    rw [Complex.ofReal_div]
  refine ⟨fun y ↦ by rw [hre y, Complex.ofReal_im], ?_⟩
  have hfun : (fun y ↦ (aRing rg xc N (Layer.phiL l X) g 0 y).re) =
      fun y ↦ rg.radN xc y * g y / (N ^ 2 * Layer.gradSq (Layer.phiL l X) y) := by
    funext y; rw [hre y, Complex.ofReal_re]
  rw [hfun]
  have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
  have hpdφ : ∀ a y, pd a (Layer.phiL l X) y = l * pd a X y := by
    intro a y
    unfold pd Layer.phiL
    rw [fderiv_const_mul (hXd y)]
    rfl
  have hgsφ : ∀ y, Layer.gradSq (Layer.phiL l X) y = (l : ℝ) ^ 2 * Layer.gradSq X y := by
    intro y; unfold Layer.gradSq; rw [hpdφ 0 y, hpdφ 1 y]; ring
  have hpdX : ∀ a, ContDiff ℝ ∞ (pd a X) := fun a ↦
    (hXs.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const
  have hline : HasDerivAt (fun t : ℝ ↦ t • (e b : R2)) (e b) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (e b : R2)
  have hcomp : ∀ f : R2 → ℝ, DifferentiableAt ℝ f 0 →
      HasDerivAt (fun t : ℝ ↦ f (t • (e b : R2))) (pd b f 0) 0 := by
    intro f hf
    have h1 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    exact h1
  have hg0 : HasDerivAt (fun t : ℝ ↦ g (t • (e b : R2))) (pd b g 0) 0 :=
    hcomp g ((hg.differentiable (by simp)).differentiableAt)
  have hr0' : HasDerivAt (fun t : ℝ ↦ rg.radN xc (t • (e b : R2))) ((e b : R2) 1) 0 := by
    have : (fun t : ℝ ↦ rg.radN xc (t • (e b : R2))) = fun t ↦
        (rg.r₀ + xc 1) + t * (e b : R2) 1 := by
      cas
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((e b : R2) 1)).const_add (rg.r₀ + xc 1)
  set d : ℝ := pd b (Layer.gradSq X) 0 with hd
  have hgsd : DifferentiableAt ℝ (Layer.gradSq X) 0 := by
    have : Layer.gradSq X = fun y ↦ pd 0 X y ^ 2 + pd 1 X y ^ 2 := rfl
    rw [this]
    exact (((hpdX 0).differentiable (by simp)).differentiableAt.pow 2).add
      (((hpdX 1).differentiable (by simp)).differentiableAt.pow 2)
  have hgs0' : HasDerivAt (fun t : ℝ ↦ Layer.gradSq X (t • (e b : R2))) d 0 := hcomp _ hgsd
  have hdval : d = 2 * (pd 0 X 0 * pd b (pd 0 X) 0) + 2 * (pd 1 X 0 * pd b (pd 1 X) 0) := by
    have hq : ∀ a, HasDerivAt (fun t : ℝ ↦ pd a X (t • (e b : R2)) ^ 2)
        (2 * (pd a X 0 * pd b (pd a X) 0)) 0 := by
      intro a
      have h1 := hcomp (pd a X) ((hpdX a).differentiable (by simp)).differentiableAt
      have h2 : HasDerivAt (fun t : ℝ ↦ pd a X (t • (e b : R2)) ^ 2)
          (((2 : ℕ) : ℝ) * pd a X ((0 : ℝ) • (e b : R2)) ^ (2 - 1) * pd b (pd a X) 0) 0 := h1.pow 2
      refine h2.congr_deriv ?_
      simp only [zero_smul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have hsum : HasDerivAt (fun t : ℝ ↦ pd 0 X (t • (e b : R2)) ^ 2 + pd 1 X (t • (e b : R2)) ^ 2)
        (2 * (pd 0 X 0 * pd b (pd 0 X) 0) + 2 * (pd 1 X 0 * pd b (pd 1 X) 0)) 0 := (hq 0).add (hq 1)
    have hgs0'' : HasDerivAt (fun t : ℝ ↦
        pd 0 X (t • (e b : R2)) ^ 2 + pd 1 X (t • (e b : R2)) ^ 2) d 0 := hgs0'
    exact hgs0''.unique hsum
  have hdb : |d| ≤ 8 * (γ + CX) * hessSize X := by
    have hp : ∀ a, |pd a X 0| ≤ 2 * γ + CX := fun a ↦ by
      have := hXb [a] (by simp) 0 h0b; exact this
    have hh : ∀ a, |pd b (pd a X) 0| ≤ hessSize X := by
      intro a
      unfold hessSize
      calc |pd b (pd a X) 0| ≤ ∑ b' : Fin 2, |pd b (pd b' X) 0| :=
            Finset.single_le_sum (f := fun b' ↦ |pd b (pd b' X) 0|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ a)
        _ ≤ ∑ a' : Fin 2, ∑ b' : Fin 2, |pd a' (pd b' X) 0| :=
            Finset.single_le_sum (f := fun a' ↦ ∑ b' : Fin 2, |pd a' (pd b' X) 0|)
              (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)) (Finset.mem_univ b)
    rw [hdval]
    have e0 := hp 0; have e1 := hp 1; have f0 := hh 0; have f1 := hh 1
    have hhs : 0 ≤ hessSize X := by unfold hessSize; positivity
    calc |2 * (pd 0 X 0 * pd b (pd 0 X) 0) + 2 * (pd 1 X 0 * pd b (pd 1 X) 0)|
        ≤ 2 * (|pd 0 X 0| * |pd b (pd 0 X) 0|) + 2 * (|pd 1 X 0| * |pd b (pd 1 X) 0|) := by
          have := abs_add_le (2 * (pd 0 X 0 * pd b (pd 0 X) 0)) (2 * (pd 1 X 0 * pd b (pd 1 X) 0))
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two] at this
          linarith
      _ ≤ 2 * ((2 * γ + CX) * hessSize X) + 2 * ((2 * γ + CX) * hessSize X) := by
          have m0 := mul_le_mul e0 f0 (abs_nonneg _) (by linarith)
          have m1 := mul_le_mul e1 f1 (abs_nonneg _) (by linarith)
          linarith
      _ ≤ 8 * (γ + CX) * hessSize X := by nlinarith
  set rc := rg.radN xc 0 with hrc_def
  set V : ℝ := N ^ 2 * ((l : ℝ) ^ 2 * Layer.gradSq X 0) with hV
  have hV0 : 0 < V := by positivity
  have hnum : HasDerivAt (fun t : ℝ ↦ rg.radN xc (t • (e b : R2)) * g (t • (e b : R2)))
      ((e b : R2) 1 * g 0 + rc * pd b g 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ rg.radN xc (t • (e b : R2)) * g (t • (e b : R2)))
        ((e b : R2) 1 * g ((0 : ℝ) • (e b : R2)) +
          rg.radN xc ((0 : ℝ) • (e b : R2)) * pd b g 0) 0 :=
          hr0'.mul hg0
    refine h1.congr_deriv ?_
    simp only [zero_smul, hrc_def]
  have hden : HasDerivAt (fun t : ℝ ↦ N ^ 2 * Layer.gradSq (Layer.phiL l X) (t • (e b : R2)))
      (N ^ 2 * ((l : ℝ) ^ 2 * d)) 0 := by
    have h1 := (hgs0'.const_mul ((l : ℝ) ^ 2)).const_mul (N ^ 2)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [hgsφ]
  have hden0 : N ^ 2 * Layer.gradSq (Layer.phiL l X) ((0 : ℝ) • (e b : R2)) = V := by cas
  have hquot := hnum.fun_div hden (by rw [hden0]; exact hV0.ne')
  have hpd : pd b (fun y ↦ rg.radN xc y * g y / (N ^ 2 * Layer.gradSq (Layer.phiL l X) y)) 0 =
      (((e b : R2) 1 * g 0 + rc * pd b g 0) * V - rc * g 0 * (N ^ 2 * ((l : ℝ) ^ 2 * d))) /
        V ^ 2 := by
    have hdiff : DifferentiableAt ℝ (fun y ↦
        rg.radN xc y * g y / (N ^ 2 * Layer.gradSq (Layer.phiL l X) y)) 0 := by
      have hprod : DifferentiableAt ℝ (fun y ↦ rg.radN xc y * g y) 0 :=
        ((hradC.differentiable (by simp)).differentiableAt.mul
          ((hg.differentiable (by simp)).differentiableAt) :)
      have hv : DifferentiableAt ℝ (fun y ↦ N ^ 2 * Layer.gradSq (Layer.phiL l X) y) 0 := by
        have : Layer.gradSq (Layer.phiL l X) = fun y ↦ (l : ℝ) ^ 2 * Layer.gradSq X y := funext hgsφ
        rw [this]; exact (hgsd.const_mul _).const_mul _
      have hne : N ^ 2 * Layer.gradSq (Layer.phiL l X) 0 ≠ 0 := by rw [hgsφ]; exact hV0.ne'
      exact (hprod.mul (hv.inv hne) :)
    have h1 := hcomp _ hdiff
    have h2 := h1.unique hquot
    rw [h2, hden0]
    simp [zero_smul, hrc_def]
  rw [hpd]
  have heb : |(e b : R2) 1| ≤ 1 := by fin_cases b <;> simp [e]
  have hV9 : (N * l) ^ 2 / 9 ≤ V := by
    have := mul_nonneg (sq_nonneg (N * l)) (sub_nonneg.mpr hgs9)
    rw [hV]; nlinarith [this]
  have hhs : 0 ≤ hessSize X := by unfold hessSize; positivity
  have key : |(((e b : R2) 1 * g 0 + rc * pd b g 0) * V -
      rc * g 0 * (N ^ 2 * ((l : ℝ) ^ 2 * d))) / V ^ 2|
      ≤ (|g 0| + rc * |pd b g 0|) / V +
        rc * |g 0| * (N ^ 2 * (l : ℝ) ^ 2 * (8 * (γ + CX) * hessSize X)) / V ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < V ^ 2)]
    have hA : |((e b : R2) 1 * g 0 + rc * pd b g 0) * V| ≤ (|g 0| + rc * |pd b g 0|) * V := by
      rw [abs_mul, abs_of_pos hV0]
      gcongr
      calc |(e b : R2) 1 * g 0 + rc * pd b g 0| ≤ |(e b : R2) 1 * g 0| +
            |rc * pd b g 0| := abs_add_le _ _
        _ = |(e b : R2) 1| * |g 0| + rc * |pd b g 0| := by rw [abs_mul, abs_mul, abs_of_pos hrc0]
        _ ≤ 1 * |g 0| + rc * |pd b g 0| := by gcongr
        _ = |g 0| + rc * |pd b g 0| := by ring
    have hB : |rc * g 0 * (N ^ 2 * ((l : ℝ) ^ 2 * d))| ≤
        rc * |g 0| * (N ^ 2 * (l : ℝ) ^ 2 * (8 * (γ + CX) * hessSize X)) := by
      rw [abs_mul, abs_mul, abs_of_pos hrc0, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ N ^ 2),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) ^ 2)]
      have : N ^ 2 * ((l : ℝ) ^ 2 * |d|) ≤ N ^ 2 * (l : ℝ) ^ 2 * (8 * (γ + CX) * hessSize X) := by
        rw [← mul_assoc]; gcongr
      gcongr
    calc |((e b : R2) 1 * g 0 + rc * pd b g 0) * V - rc * g 0 * (N ^ 2 * ((l : ℝ) ^ 2 * d))| / V ^ 2
        ≤ (|((e b : R2) 1 * g 0 + rc * pd b g 0) * V| + |rc * g 0 * (N ^ 2 * ((l : ℝ) ^ 2 * d))|) /
          V ^ 2 :=
          div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)
      _ ≤ ((|g 0| + rc * |pd b g 0|) * V +
          rc * |g 0| * (N ^ 2 * (l : ℝ) ^ 2 * (8 * (γ + CX) * hessSize X))) / V ^ 2 := by
          gcongr
      _ = (|g 0| + rc * |pd b g 0|) / V +
          rc * |g 0| * (N ^ 2 * (l : ℝ) ^ 2 * (8 * (γ + CX) * hessSize X)) / V ^ 2 := by
          field_simp
  refine key.trans ?_
  have h9pos : (0 : ℝ) < (N * l) ^ 2 / 9 := by positivity
  have hT1 : (|g 0| + rc * |pd b g 0|) / V ≤ 9 * (|g 0| + rc * |pd b g 0|) / (N * l) ^ 2 := by
    have hnn : 0 ≤ |g 0| + rc * |pd b g 0| := by positivity
    calc (|g 0| + rc * |pd b g 0|) / V ≤ (|g 0| + rc * |pd b g 0|) / ((N * l) ^ 2 / 9) :=
          div_le_div_of_nonneg_left hnn h9pos hV9
      _ = 9 * (|g 0| + rc * |pd b g 0|) / (N * l) ^ 2 := by field_simp
  have hT2 : rc * |g 0| * (N ^ 2 * (l : ℝ) ^ 2 * (8 * (γ + CX) * hessSize X)) / V ^ 2 ≤
      648 * rc * (γ + CX) * |g 0| * hessSize X / (N * l) ^ 2 := by
    have hnn : 0 ≤ rc * |g 0| * (N ^ 2 * (l : ℝ) ^ 2 * (8 * (γ + CX) * hessSize X)) := by positivity
    have hV2 : ((N * l) ^ 2 / 9) ^ 2 ≤ V ^ 2 := by gcongr
    calc rc * |g 0| * (N ^ 2 * (l : ℝ) ^ 2 * (8 * (γ + CX) * hessSize X)) / V ^ 2
        ≤ rc * |g 0| * (N ^ 2 * (l : ℝ) ^ 2 * (8 * (γ + CX) * hessSize X)) /
          ((N * l) ^ 2 / 9) ^ 2 :=
          div_le_div_of_nonneg_left hnn (by positivity) hV2
      _ = 648 * rc * (γ + CX) * |g 0| * hessSize X / (N * l) ^ 2 := by
          field_simp
          ring
  calc (|g 0| + rc * |pd b g 0|) / V +
        rc * |g 0| * (N ^ 2 * (l : ℝ) ^ 2 * (8 * (γ + CX) * hessSize X)) / V ^ 2
      ≤ 9 * (|g 0| + rc * |pd b g 0|) / (N * l) ^ 2 + 648 * rc * (γ + CX) * |g 0| *
        hessSize X / (N * l) ^ 2 :=
        add_le_add hT1 hT2
    _ = (9 * (|g 0| + rc * |pd b g 0|) + 648 * rc * (γ + CX) * |g 0| * hessSize X) /
        (N * l) ^ 2 := by ring

/-- A `C^1` bound `B` on a complex amplitude on the ball of radius `2 ℓ'` bounds its real and
imaginary parts and their first derivatives at the node by `B`. -/
private theorem node_column_ring_s_cyl_1_aux_pt (ℓ' B : ℝ) (hℓ : 0 < ℓ') (hB : 0 ≤ B) (a : R2 → ℂ)
    (h : Layer.cnormOnC (Metric.ball (0 : R2) (2 * ℓ')) 1 a ≤ ENNReal.ofReal B) (b : Fin 2) :
    |(a 0).re| ≤ B ∧ |(a 0).im| ≤ B ∧ |pd b (fun y ↦ (a y).re) 0| ≤ B ∧
        |pd b (fun y ↦ (a y).im) 0| ≤ B := by
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') := Metric.mem_ball_self (by linarith)
  have hre : Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) 1 (fun y ↦ (a y).re) ≤
      ENNReal.ofReal B :=
    (le_max_left _ _).trans h
  have him : Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) 1 (fun y ↦ (a y).im) ≤
      ENNReal.ofReal B :=
    (le_max_right _ _).trans h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [iteratedPartialDeriv_word] using Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hB hre
        [] (by simp) 0 h0
  · simpa [iteratedPartialDeriv_word] using Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hB him
        [] (by simp) 0 h0
  · exact Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hB hre [b] (by simp) 0 h0
  · exact Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hB him [b] (by simp) 0 h0

/-- A `C^j` bound `B` bounds the real and imaginary parts at the node by `B`. -/
theorem node_column_ring_s_cyl_1_aux_pt0 (ℓ' B : ℝ) (hℓ : 0 < ℓ') (hB : 0 ≤ B) (a : R2 → ℂ) (j : ℕ)
    (h : Layer.cnormOnC (Metric.ball (0 : R2) (2 * ℓ')) j a ≤ ENNReal.ofReal B) :
    |(a 0).re| ≤ B ∧ |(a 0).im| ≤ B := by
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') := Metric.mem_ball_self (by linarith)
  have hre : Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j (fun y ↦ (a y).re) ≤
      ENNReal.ofReal B :=
    (le_max_left _ _).trans h
  have him : Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) j (fun y ↦ (a y).im) ≤
      ENNReal.ofReal B :=
    (le_max_right _ _).trans h
  refine ⟨?_, ?_⟩
  · simpa [iteratedPartialDeriv_word] using Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hB hre
        [] (by simp) 0 h0
  · simpa [iteratedPartialDeriv_word] using Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hB him
        [] (by simp) 0 h0

/-- A component of the perpendicular gradient at the node is at most `|∂_0 ψ(0)| + |∂_1 ψ(0)|`. -/
theorem node_column_ring_s_cyl_1_aux_perp (ψ : R2 → ℝ) (m : Fin 2) :
    |perpGrad ψ 0 m| ≤ |pd 0 ψ 0| + |pd 1 ψ 0| := by
  fin_cases m <;> simp [perpGrad, e]

/-- A partial derivative at the node of a finite sum of functions differentiable there is the sum of
the partial derivatives. -/
private theorem node_column_ring_s_cyl_1_aux_pdsum (f : ℕ → R2 → ℝ) (n : ℕ) (b : Fin 2)
    (hf : ∀ k, DifferentiableAt ℝ (f k) 0) :
    pd b (fun y ↦ ∑ k ∈ Finset.range n, f k y) 0 = ∑ k ∈ Finset.range n, pd b (f k) 0 := by
  apply partialDeriv_sum; fun_prop

/-- The truncated amplitude of the zero envelope vanishes. -/
theorem node_column_ring_s_cyl_1_aux_ARing_zero (rg : RingGeom) (xc : R2) (N : ℝ)
    (φl : R2 → ℝ) (K : ℕ) :
    ARing rg xc N φl (fun _ ↦ 0) K = fun _ ↦ 0 := by
  funext x
  unfold ARing
  exact Finset.sum_eq_zero (fun k _ ↦ by rw [srcBound_of_rows_ring_s_unq_1_aux_aRingZero])

/-- Arithmetic merging two bounds into `(1 + ρ)(1323 + 8 (I + 1)(C₁ + 1)) x ^ (e + 1) (SP + Q)`. -/
private theorem node_column_ring_s_cyl_1_aux_arith1 (ρ C₁ x K I SP Q : ℝ) (e : ℕ) (hρ : 0 ≤ ρ)
    (hC : 0 ≤ C₁) (hx : 1 ≤ x)
    (hKI : K ≤ I + 1) (hI : 0 ≤ I) (hSP : 0 ≤ SP) (hQ : 0 ≤ Q) :
    (18 * ρ + 1305) * x * SP + ρ * (4 * K * (C₁ * x ^ e * Q)) ≤
      (1 + ρ) * (1323 + 8 * (I + 1) * (C₁ + 1)) * x ^ (e + 1) * (SP + Q) := by
  have hx0 : 0 ≤ x := by linarith
  have hxe : 0 ≤ x ^ e := pow_nonneg hx0 e
  have hxe1 : x ≤ x ^ (e + 1) := by
    have := pow_le_pow_right₀ hx (show 1 ≤ e + 1 by omega); rwa [pow_one] at this
  have hxe2 : x ^ e ≤ x ^ (e + 1) := pow_le_pow_right₀ hx (by omega)
  set Cb := (1 + ρ) * (1323 + 8 * (I + 1) * (C₁ + 1)) with hCb
  have h8 : 0 ≤ 8 * (I + 1) * (C₁ + 1) := by positivity
  have hc1 : (18 * ρ + 1305) ≤ Cb := by rw [hCb]; nlinarith
  have hc2 : ρ * (4 * K * C₁) ≤ Cb := by
    have h4 : 4 * K * C₁ ≤ 8 * (I + 1) * (C₁ + 1) := by nlinarith
    have h5 : ρ * (4 * K * C₁) ≤ ρ * (8 * (I + 1) * (C₁ + 1)) := mul_le_mul_of_nonneg_left h4 hρ
    rw [hCb]; nlinarith
  have hCb0 : 0 ≤ Cb := by rw [hCb]; positivity
  have t1 : (18 * ρ + 1305) * x * SP ≤ Cb * x ^ (e + 1) * SP :=
    mul_le_mul_of_nonneg_right (mul_le_mul hc1 hxe1 hx0 hCb0) hSP
  have t2 : ρ * (4 * K * (C₁ * x ^ e * Q)) ≤ Cb * x ^ (e + 1) * Q := by
    have : ρ * (4 * K * (C₁ * x ^ e * Q)) = (ρ * (4 * K * C₁)) * x ^ e * Q := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hc2 hxe2 hxe hCb0) hQ
  nlinarith [t1, t2]

/-- Arithmetic bounding `ri Nl A pg` by `(1 + ρ)(1323 + 8 (I + 1)(C₁ + 1)) x ^ (e + 1) G0 / Nl`. -/
private theorem node_column_ring_s_cyl_1_aux_arith2 (ρ C₁ x K I ri Nl A pg G0 : ℝ) (e : ℕ)
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C₁)
    (hx : 1 ≤ x) (hK : 0 ≤ K) (hKI : K ≤ I) (hNl : 0 < Nl) (hG0 : 0 ≤ G0) (hri : ri ≤ ρ)
    (hA0 : 0 ≤ A) (hA : A ≤ 2 * ((K + 1) * (C₁ * x ^ e * (G0 / Nl ^ 2)))) (hpg0 : 0 ≤ pg)
    (hpg : pg ≤ 4 * x) :
    ri * Nl * A * pg ≤ (1 + ρ) * (1323 + 8 * (I + 1) * (C₁ + 1)) * x ^ (e + 1) * G0 / Nl := by
  have step : ri * Nl * A * pg ≤
      ρ * Nl * (2 * ((K + 1) * (C₁ * x ^ e * (G0 / Nl ^ 2)))) * (4 * x) := by
    have h1 : ri * Nl ≤ ρ * Nl := mul_le_mul_of_nonneg_right hri hNl.le
    have h2 : ri * Nl * A ≤ ρ * Nl * (2 * ((K + 1) * (C₁ * x ^ e * (G0 / Nl ^ 2)))) :=
      mul_le_mul h1 hA hA0 (by positivity)
    exact mul_le_mul h2 hpg hpg0 (by positivity)
  refine step.trans ?_
  have heq : ρ * Nl * (2 * ((K + 1) * (C₁ * x ^ e * (G0 / Nl ^ 2)))) * (4 * x) =
      (8 * ρ * (K + 1) * C₁) * x ^ (e + 1) * G0 / Nl := by grind
  rw [heq]
  have hc : 8 * ρ * (K + 1) * C₁ ≤ (1 + ρ) * (1323 + 8 * (I + 1) * (C₁ + 1)) := by
    have h4 : (K + 1) * C₁ ≤ (I + 1) * (C₁ + 1) := by nlinarith
    have h5 : ρ * ((K + 1) * C₁) ≤ ρ * ((I + 1) * (C₁ + 1)) := mul_le_mul_of_nonneg_left h4 hρ
    have h6 : 0 ≤ (I + 1) * (C₁ + 1) := by nlinarith
    nlinarith
  have hrest : 0 ≤ x ^ (e + 1) * G0 / Nl := by positivity
  calc (8 * ρ * (K + 1) * C₁) * x ^ (e + 1) * G0 / Nl =
        (8 * ρ * (K + 1) * C₁) * (x ^ (e + 1) * G0 / Nl) := by ring
    _ ≤ ((1 + ρ) * (1323 + 8 * (I + 1) * (C₁ + 1))) * (x ^ (e + 1) * G0 / Nl) :=
      mul_le_mul_of_nonneg_right hc hrest
    _ = (1 + ρ) * (1323 + 8 * (I + 1) * (C₁ + 1)) * x ^ (e + 1) * G0 / Nl := by ring

/-- The packet velocity parts at the node: the perpendicular parts are at most `C (γ + CX) ^ e`
times `(|g(0)|(1 + |Hess X|) + |∇g(0)|) / (N l)² + G0 λ² / (N l)³`, and the parallel parts at most
`C (γ + CX) ^ e G0 / (N l)`. -/
theorem node_column_ring_s_cyl_1_aux_N2 : ∀ (rg : RingGeom) (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHypRing rg g ℓ' G0 lam (N * l) imax →
      ∀ (K : ℕ), 2 * K + 2 ≤ imax → ∀ m : Fin 2,
        |vPerpSRing rg xc N l X g K 0 m| + |vPerpCRing rg xc N l X g K 0 m| ≤
            C * (γ + CX) ^ e * ((|g 0| * (1 + hessSize X) + (|pd 0 g 0| + |pd 1 g 0|)) / (N * l) ^ 2
              + G0 * lam ^ 2 / (N * l) ^ 3) ∧
        |vParSRing rg xc N l X g K 0 m| + |vParCRing rg xc N l X g K 0 m| ≤
            C * (γ + CX) ^ e * G0 / (N * l) := by
  intro rg imax
  obtain ⟨C₁, hC₁, e₁, hak⟩ := exists_cnormOnC_aRing_le rg imax
  set ρ : ℝ := (5 * rg.r₀ / 8)⁻¹ with hρ
  have hr0 := rg.r₀_pos
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  refine ⟨(1 + ρ) * (1323 + 8 * ((imax : ℝ) + 1) * (C₁ + 1)), by positivity, e₁ + 1, ?_⟩
  intro xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hEnv K hK m
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hℓ := h.ℓ'_pos
  have hgc1 : 1 ≤ γ + CX := by linarith
  have hgc0 : 0 ≤ γ + CX := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl1 : 1 ≤ N * l := by nlinarith
  have hNl0 : 0 < N * l := by linarith
  have hG0 := hEnv.G0_nonneg
  have hlam0 : 0 < lam := lt_of_lt_of_le (inv_pos.mpr hr0) hEnv.r0inv_le_lam
  have hlamNl : lam ≤ N * l := hEnv.lam_le
  have hq01 : 0 ≤ lam / (N * l) ∧ lam / (N * l) ≤ 1 :=
    ⟨by positivity, by rw [div_le_one hNl0]; exact hlamNl⟩
  have hrc : 5 * rg.r₀ / 8 ≤ rg.radN xc 0 :=
    five_mul_r0_div_eight_le_radN rg xc hxc 0 (Metric.mem_ball_self rg.R₀_pos)
  have hrc0 : 0 < rg.radN xc 0 := by linarith
  have hrcinv : (rg.radN xc 0)⁻¹ ≤ ρ := by rw [hρ]; exact inv_anti₀ (by positivity) hrc
  have hrcinv0 : 0 ≤ (rg.radN xc 0)⁻¹ := by positivity
  have hKi : (K : ℝ) + 1 ≤ (imax : ℝ) + 1 := by cas
  have hsm := fun k ↦ contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g
      hEnv.smooth hEnv.supp k
  set F : ℕ → R2 → ℝ := fun k y ↦ (aRing rg xc N (Layer.phiL l X) g k y).re with hF
  set G : ℕ → R2 → ℝ := fun k y ↦ (aRing rg xc N (Layer.phiL l X) g k y).im with hG
  have hAre : (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) = fun y ↦
      ∑ k ∈ Finset.range (K + 1), F k y := by
    funext y; simp only [ARing, Complex.re_sum, hF]
  have hAim : (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) = fun y ↦
      ∑ k ∈ Finset.range (K + 1), G k y := by
    funext y; simp only [ARing, Complex.im_sum, hG]
  have hFd : ∀ k, DifferentiableAt ℝ (F k) 0 :=
    fun k ↦ ((hsm k).1.differentiable (by simp)).differentiableAt
  have hGd : ∀ k, DifferentiableAt ℝ (G k) 0 :=
    fun k ↦ ((hsm k).2.1.differentiable (by simp)).differentiableAt
  set Q : ℝ := G0 * lam ^ 2 / (N * l) ^ 3 with hQ
  set T : ℝ := C₁ * (γ + CX) ^ e₁ * Q with hT
  set T0 : ℝ := C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2) with hT0
  have hk0 : ∀ k, k ≤ K → |F k 0| ≤ T0 ∧ |G k 0| ≤ T0 := by
    intro k hk
    have hb := hak xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hEnv 0 k (by omega)
    have hnn : 0 ≤ C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ 0) := by
      positivity
    obtain ⟨h1, h2⟩ := node_column_ring_s_cyl_1_aux_pt0 ℓ' _ hℓ hnn _ 0 hb
    have hle : C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ 0) ≤ T0 := by
      rw [hT0, pow_zero, mul_one]
      have : (lam / (N * l)) ^ k ≤ 1 := pow_le_one₀ hq01.1 hq01.2
      have : G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k ≤ G0 / (N * l) ^ 2 := by
        have hG' : 0 ≤ G0 / (N * l) ^ 2 := by positivity
        nlinarith
      gcongr
    exact ⟨h1.trans hle, h2.trans hle⟩
  have hk1 : ∀ k, 1 ≤ k → k ≤ K → ∀ b, |pd b (F k) 0| ≤ T ∧ |pd b (G k) 0| ≤ T := by
    intro k hk1 hk b
    have hb := hak xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hEnv 1 k (by omega)
    have hnn : 0 ≤ C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ 1) := by
      positivity
    obtain ⟨-, -, h3, h4⟩ := node_column_ring_s_cyl_1_aux_pt ℓ' _ hℓ hnn _ hb b
    have hle : C₁ * (γ + CX) ^ e₁ * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ 1) ≤ T := by
      rw [hT, hQ, pow_one]
      have hpk : (lam / (N * l)) ^ k ≤ lam / (N * l) := pow_le_of_le_one hq01.1 hq01.2 (by omega)
      have : G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ≤
          G0 / (N * l) ^ 2 * (lam / (N * l)) * lam := by
        gcongr
      have heq : G0 / (N * l) ^ 2 * (lam / (N * l)) * lam = G0 * lam ^ 2 / (N * l) ^ 3 := by ring
      rw [heq] at this
      gcongr
    exact ⟨h3.trans hle, h4.trans hle⟩
  have ha0 := fun b ↦ node_column_ring_s_cyl_1_aux_a0 rg xc hxc X M γ CX ℓ' h N hN l hl
      g hEnv.smooth b
  have hG0fun : G 0 = fun _ ↦ 0 := by funext y; exact (ha0 0).1 y
  have hpdG0 : ∀ b, pd b (G 0) 0 = 0 := by intro b; rw [hG0fun]; simp [pd]
  have hsumF : ∀ b, |pd b (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) 0| ≤
      |pd b (F 0) 0| + K * T := by
    intro b
    rw [hAre, node_column_ring_s_cyl_1_aux_pdsum F (K + 1) b hFd, Finset.sum_range_succ']
    calc |∑ k ∈ Finset.range K, pd b (F (k + 1)) 0 + pd b (F 0) 0|
        ≤ |∑ k ∈ Finset.range K, pd b (F (k + 1)) 0| + |pd b (F 0) 0| := abs_add_le _ _
      _ ≤ ∑ k ∈ Finset.range K, |pd b (F (k + 1)) 0| + |pd b (F 0) 0| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range K, T + |pd b (F 0) 0| := by
          gcongr with k hk
          exact (hk1 (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega) b).1
      _ = |pd b (F 0) 0| + K * T := by rw [Finset.sum_const, Finset.card_range]; simp; ring
  have hsumG : ∀ b, |pd b (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) 0| ≤ K * T := by
    intro b
    rw [hAim, node_column_ring_s_cyl_1_aux_pdsum G (K + 1) b hGd,
        Finset.sum_range_succ', hpdG0 b, add_zero]
    calc |∑ k ∈ Finset.range K, pd b (G (k + 1)) 0|
        ≤ ∑ k ∈ Finset.range K, |pd b (G (k + 1)) 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range K, T := by
          gcongr with k hk
          exact (hk1 (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega) b).2
      _ = K * T := by rw [Finset.sum_const, Finset.card_range]; simp
  have hsumA : |(ARing rg xc N (Layer.phiL l X) g K 0).re| +
      |(ARing rg xc N (Layer.phiL l X) g K 0).im| ≤
      2 * ((K + 1) * T0) := by
    have h1 : |(ARing rg xc N (Layer.phiL l X) g K 0).re| ≤ (K + 1) * T0 := by
      have h1' : (ARing rg xc N (Layer.phiL l X) g K 0).re = ∑ k ∈ Finset.range (K + 1), F k 0 :=
        congrFun hAre 0
      rw [h1']
      calc |∑ k ∈ Finset.range (K + 1), F k 0| ≤ ∑ k ∈ Finset.range (K + 1),
            |F k 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range (K + 1), T0 := by
            gcongr with k hk; exact (hk0 k (by have := Finset.mem_range.mp hk; omega)).1
        _ = (K + 1) * T0 := by rw [Finset.sum_const, Finset.card_range]; simp
    have h2 : |(ARing rg xc N (Layer.phiL l X) g K 0).im| ≤ (K + 1) * T0 := by
      have h2' : (ARing rg xc N (Layer.phiL l X) g K 0).im = ∑ k ∈ Finset.range (K + 1), G k 0 :=
        congrFun hAim 0
      rw [h2']
      calc |∑ k ∈ Finset.range (K + 1), G k 0| ≤ ∑ k ∈ Finset.range (K + 1),
            |G k 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range (K + 1), T0 := by
            gcongr with k hk; exact (hk0 k (by have := Finset.mem_range.mp hk; omega)).2
        _ = (K + 1) * T0 := by rw [Finset.sum_const, Finset.card_range]; simp
    linarith
  set S : ℝ := |g 0| * (1 + hessSize X) + (|pd 0 g 0| + |pd 1 g 0|) with hS
  have hhs : 0 ≤ hessSize X := by unfold hessSize; positivity
  have hS0 : 0 ≤ S := by positivity
  have hE : (rg.radN xc 0)⁻¹ * (|pd 0 (F 0) 0| + |pd 1 (F 0) 0|) ≤
      (18 * ρ + 1305) * (γ + CX) * S / (N * l) ^ 2 := by
    have e0 := (ha0 0).2
    have e1 := (ha0 1).2
    set rc := rg.radN xc 0
    have hsum : |pd 0 (F 0) 0| + |pd 1 (F 0) 0| ≤
        (9 * (2 * |g 0| + rc * (|pd 0 g 0| + |pd 1 g 0|)) +
          1296 * rc * (γ + CX) * |g 0| * hessSize X) / (N * l) ^ 2 := by
      grind
    calc rc⁻¹ * (|pd 0 (F 0) 0| + |pd 1 (F 0) 0|)
        ≤ rc⁻¹ * ((9 * (2 * |g 0| + rc * (|pd 0 g 0| + |pd 1 g 0|)) +
          1296 * rc * (γ + CX) * |g 0| * hessSize X) / (N * l) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum hrcinv0
      _ = (18 * rc⁻¹ * |g 0| + 9 * (|pd 0 g 0| + |pd 1 g 0|) +
          1296 * (γ + CX) * |g 0| * hessSize X) / (N * l) ^ 2 := by
          grind
      _ ≤ (18 * ρ + 1305) * (γ + CX) * S / (N * l) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hg0 : 0 ≤ |g 0| := abs_nonneg _
          have hgh : 0 ≤ |g 0| * hessSize X := mul_nonneg hg0 hhs
          have hdd : 0 ≤ |pd 0 g 0| + |pd 1 g 0| := by positivity
          have hgS : |g 0| ≤ S := by rw [hS]; linarith
          have hdS : |pd 0 g 0| + |pd 1 g 0| ≤ S := by rw [hS]; linarith
          have hghS : |g 0| * hessSize X ≤ S := by rw [hS]; linarith
          have hSS : S ≤ (γ + CX) * S := by
            have := mul_le_mul_of_nonneg_right hgc1 hS0; linarith
          have b1 : rc⁻¹ * |g 0| ≤ ρ * S := mul_le_mul hrcinv hgS hg0 hρ0
          have b1' : ρ * S ≤ ρ * ((γ + CX) * S) := mul_le_mul_of_nonneg_left hSS hρ0
          have b3 : (γ + CX) * |g 0| * hessSize X ≤ (γ + CX) * S := by
            have := mul_le_mul_of_nonneg_left hghS hgc0; linarith [this]
          linarith [b1, b1', hdS, hSS, b3]
  refine ⟨?_, ?_⟩
  · have hS' : |vPerpSRing rg xc N l X g K 0 m| ≤
        (rg.radN xc 0)⁻¹ * (|pd 0 (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) 0| +
          |pd 1 (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) 0|) := by
      rw [node_column_ring_s_cyl_1_aux_perpS0, PiLp.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg hrcinv0]
      exact mul_le_mul_of_nonneg_left (node_column_ring_s_cyl_1_aux_perp _ m) hrcinv0
    have hC' : |vPerpCRing rg xc N l X g K 0 m| ≤
        (rg.radN xc 0)⁻¹ * (|pd 0 (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) 0| +
          |pd 1 (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) 0|) := by
      rw [node_column_ring_s_cyl_1_aux_perpC0, PiLp.neg_apply, abs_neg, PiLp.smul_apply,
          smul_eq_mul, abs_mul,
        abs_of_nonneg hrcinv0]
      exact mul_le_mul_of_nonneg_left (node_column_ring_s_cyl_1_aux_perp _ m) hrcinv0
    have hD : |vPerpSRing rg xc N l X g K 0 m| + |vPerpCRing rg xc N l X g K 0 m| ≤
        (18 * ρ + 1305) * (γ + CX) * S / (N * l) ^ 2 + ρ * (4 * K * T) := by
      have h1 := hsumG 0; have h2 := hsumG 1; have h3 := hsumF 0; have h4 := hsumF 1
      calc |vPerpSRing rg xc N l X g K 0 m| + |vPerpCRing rg xc N l X g K 0 m|
          ≤ (rg.radN xc 0)⁻¹ * (K * T + K * T) +
            (rg.radN xc 0)⁻¹ * ((|pd 0 (F 0) 0| + K * T) + (|pd 1 (F 0) 0| + K * T)) := by
            refine add_le_add (hS'.trans ?_) (hC'.trans ?_)
            · exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hrcinv0
            · exact mul_le_mul_of_nonneg_left (add_le_add h3 h4) hrcinv0
        _ = (rg.radN xc 0)⁻¹ * (|pd 0 (F 0) 0| + |pd 1 (F 0) 0|) +
            (rg.radN xc 0)⁻¹ * (4 * K * T) := by ring
        _ ≤ (18 * ρ + 1305) * (γ + CX) * S / (N * l) ^ 2 + ρ * (4 * K * T) := by
            refine add_le_add hE ?_
            exact mul_le_mul_of_nonneg_right hrcinv (by positivity)
    refine hD.trans ?_
    rw [hT, mul_div_assoc]
    exact node_column_ring_s_cyl_1_aux_arith1 ρ C₁ (γ + CX) K imax (S / (N * l) ^ 2) Q
        e₁ hρ0 hC₁ hgc1
      (by linarith) (by positivity) (by positivity) (by positivity)
  · obtain ⟨-, hXb⟩ := abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' h
    have h0b : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') := Metric.mem_ball_self (by linarith)
    have hpX : |pd 0 X 0| + |pd 1 X 0| ≤ 2 * (2 * γ + CX) := by
      have a0 : |pd 0 X 0| ≤ 2 * γ + CX := hXb [0] (by simp) 0 h0b
      have a1 : |pd 1 X 0| ≤ 2 * γ + CX := hXb [1] (by simp) 0 h0b
      linarith
    have hpg := node_column_ring_s_cyl_1_aux_perp X m
    have hre0 : |vParSRing rg xc N l X g K 0 m| =
        (rg.radN xc 0)⁻¹ * (N * l) * |(ARing rg xc N (Layer.phiL l X) g K 0).re| *
          |perpGrad X 0 m| := by
      rw [node_column_ring_s_cyl_1_aux_parS0, PiLp.smul_apply, smul_eq_mul, abs_mul,
          abs_mul, abs_mul,
        abs_of_nonneg hrcinv0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N * l)]
      ring
    have him0 : |vParCRing rg xc N l X g K 0 m| =
        (rg.radN xc 0)⁻¹ * (N * l) * |(ARing rg xc N (Layer.phiL l X) g K 0).im| *
          |perpGrad X 0 m| := by
      rw [node_column_ring_s_cyl_1_aux_parC0, PiLp.smul_apply, smul_eq_mul, abs_mul,
          abs_mul, abs_mul,
        abs_of_nonneg hrcinv0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N * l)]
      ring
    rw [hre0, him0]
    have hpg' : |perpGrad X 0 m| ≤ 4 * (γ + CX) := by linarith
    have hW : (rg.radN xc 0)⁻¹ * (N * l) * |(ARing rg xc N (Layer.phiL l X) g K 0).re| *
        |perpGrad X 0 m| +
        (rg.radN xc 0)⁻¹ * (N * l) * |(ARing rg xc N (Layer.phiL l X) g K 0).im| * |perpGrad X 0 m|
        = (rg.radN xc 0)⁻¹ * (N * l) * (|(ARing rg xc N (Layer.phiL l X) g K 0).re| +
          |(ARing rg xc N (Layer.phiL l X) g K 0).im|)
          * |perpGrad X 0 m| := by ring
    rw [hW]
    have hKr : (0 : ℝ) ≤ K := by positivity
    have hKI : (K : ℝ) ≤ imax := by exact_mod_cast (by omega : K ≤ imax)
    exact node_column_ring_s_cyl_1_aux_arith2 ρ C₁ (γ + CX) K imax (rg.radN xc 0)⁻¹ (N * l) _ _ G0
        e₁ hρ0 hC₁ hgc1
      hKr hKI hNl0 hG0 hrcinv (by positivity) hsumA (abs_nonneg _) hpg'

/-- The Duhamel integral at the node, mode by mode: the time integral of the propagator applied to
the source coefficients at the node. -/
private theorem node_column_ring_s_unq_1_aux_nodeId {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (H : Layer.Pres2) (l : ℕ) (q : Fin 2) (t : ℝ) :
    (duhamel R N H).th.g l q t 0 =
        ∫ s in B.tIn..t, R.Rhat t s ((H.th.coef l q s 0) • e 0 +
          (H.om.coef l q s 0 / (B.nu κ N * l)) • e 1) 0 ∧
      (duhamel R N H).om.g l q t 0 =
        ∫ s in B.tIn..t, (B.nu κ N * l) *
          R.Rhat t s ((H.th.coef l q s 0) • e 0 +
            (H.om.coef l q s 0 / (B.nu κ N * l)) • e 1) 1 := by
  have hb : ∀ s, R.backLabel t s 0 = 0 := fun s ↦ by
    unfold NodeRecipeKin.backLabel; exact map_zero _
  constructor
  · change (∫ s in B.tIn..t, (solOp R N s H).th.g l q t 0) = _
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [solOp, solOpPair, hb]
  · change (∫ s in B.tIn..t, (solOp R N s H).om.g l q t 0) = _
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [solOp, solOpPair, hb]

/-- If the propagator times the source coefficients at the node stays below `Abar`, the Duhamel
envelopes at the node are at most `Abar (t - tIn)`, times `ν l` for the vorticity. -/
private theorem node_column_ring_s_unq_1_aux_nodeBound {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (H : Layer.Pres2) (l : ℕ) (q : Fin 2) (t : ℝ) (ht : B.tIn ≤ t)
    (Abar : ℝ)
    (hA : ∀ s ∈ Icc B.tIn t,
      ‖R.Rhat t s‖ * (|H.th.coef l q s 0| + |H.om.coef l q s 0 / (B.nu κ N * l)|) ≤ Abar) :
    |(duhamel R N H).th.g l q t 0| ≤ Abar * (t - B.tIn) ∧
      |(duhamel R N H).om.g l q t 0| ≤ |B.nu κ N * l| * (Abar * (t - B.tIn)) := by
  obtain ⟨h1, h2⟩ := node_column_ring_s_unq_1_aux_nodeId R N H l q t
  have hv : ∀ s, ‖(H.th.coef l q s 0) • e 0 + (H.om.coef l q s 0 / (B.nu κ N * l)) • e 1‖ ≤
      |H.th.coef l q s 0| + |H.om.coef l q s 0 / (B.nu κ N * l)| := by
    intro s
    have he : ∀ i : Fin 2, ‖(e i : R2)‖ = 1 := fun i ↦ by
      simp [e]
    calc ‖(H.th.coef l q s 0) • e 0 + (H.om.coef l q s 0 / (B.nu κ N * l)) • e 1‖
        ≤ ‖(H.th.coef l q s 0) • e 0‖ + ‖(H.om.coef l q s 0 / (B.nu κ N * l)) • e 1‖ :=
          norm_add_le _ _
      _ = |H.th.coef l q s 0| + |H.om.coef l q s 0 / (B.nu κ N * l)| := by
          rw [norm_smul, norm_smul, he 0, he 1, mul_one, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
  have hcomp : ∀ s ∈ Icc B.tIn t, ∀ i : Fin 2,
      |R.Rhat t s ((H.th.coef l q s 0) • e 0 + (H.om.coef l q s 0 / (B.nu κ N * l)) • e 1) i| ≤
          Abar := by
    intro s hs i
    have h := hA s hs
    calc |R.Rhat t s ((H.th.coef l q s 0) • e 0 + (H.om.coef l q s 0 / (B.nu κ N * l)) • e 1) i|
        ≤ ‖R.Rhat t s ((H.th.coef l q s 0) • e 0 +
          (H.om.coef l q s 0 / (B.nu κ N * l)) • e 1)‖ := by
          have := PiLp.norm_apply_le
            (R.Rhat t s ((H.th.coef l q s 0) • e 0 + (H.om.coef l q s 0 / (B.nu κ N * l)) • e 1)) i
          simpa [Real.norm_eq_abs] using this
      _ ≤ ‖R.Rhat t s‖ * ‖(H.th.coef l q s 0) • e 0 + (H.om.coef l q s 0 / (B.nu κ N * l)) • e 1‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖R.Rhat t s‖ * (|H.th.coef l q s 0| + |H.om.coef l q s 0 / (B.nu κ N * l)|) :=
          mul_le_mul_of_nonneg_left (hv s) (norm_nonneg _)
      _ ≤ Abar := h
  have hI : ∀ s ∈ Set.uIoc B.tIn t, s ∈ Icc B.tIn t := fun s hs ↦ by grind
  constructor
  · rw [h1]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := B.tIn) (b := t) (C := Abar)
      (f := fun s ↦ R.Rhat t s ((H.th.coef l q s 0) • e 0 +
        (H.om.coef l q s 0 / (B.nu κ N * l)) • e 1) 0)
      (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hcomp s (hI s hs) 0)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht)] at this
    exact this
  · rw [h2]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := B.tIn) (b := t)
        (C := |B.nu κ N * l| * Abar)
      (f := fun s ↦ (B.nu κ N * l) *
        R.Rhat t s ((H.th.coef l q s 0) • e 0 + (H.om.coef l q s 0 / (B.nu κ N * l)) • e 1) 1)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hcomp s (hI s hs) 1) (abs_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht)] at this
    linarith [this]

/-- Source coefficients at the node at most `A growth` give Duhamel envelopes at the node at most
`2 CR' T A growth t`. -/
private theorem node_column_ring_s_for_2_aux_duhamelNode {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N CR' T A : ℝ) (hA : 0 ≤ A) (hν : 0 ≤ B.nu κ N)
    (hprop : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, s ≤ t →
      ‖R.Rhat t s‖ * R.growth s ≤ CR' * R.growth t)
    (hgr : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ R.growth t) (hera : B.τ - B.tIn ≤ T)
    (H : Layer.Pres2) (l : ℕ) (q : Fin 2) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ)
    (hθ : ∀ s ∈ Icc B.tIn t, |H.th.coef l q s 0| ≤ A * R.growth s)
    (hω : ∀ s ∈ Icc B.tIn t, |H.om.coef l q s 0| ≤ (B.nu κ N * l) * (A * R.growth s)) :
    |(duhamel R N H).th.g l q t 0| ≤ 2 * CR' * T * A * R.growth t ∧
      |(duhamel R N H).om.g l q t 0| ≤ (B.nu κ N * l) * (2 * CR' * T * A * R.growth t) := by
  have hνl : 0 ≤ B.nu κ N * l := mul_nonneg hν (Nat.cast_nonneg l)
  have hCRg : 0 ≤ CR' * R.growth t := by
    have h := hprop t ht t ht le_rfl
    have h0 : 0 ≤ ‖R.Rhat t t‖ * R.growth t := mul_nonneg (norm_nonneg _) (hgr t ht)
    linarith
  have hAbar : ∀ s ∈ Icc B.tIn t,
      ‖R.Rhat t s‖ * (|H.th.coef l q s 0| + |H.om.coef l q s 0 / (B.nu κ N * l)|) ≤
        2 * A * (CR' * R.growth t) := by
    intro s hs
    have hsI : s ∈ Icc B.tIn B.τ := ⟨hs.1, hs.2.trans ht.2⟩
    have hω' : |H.om.coef l q s 0 / (B.nu κ N * l)| ≤ A * R.growth s := by
      rcases eq_or_lt_of_le hνl with h0 | hpos
      · rw [← h0, div_zero, abs_zero]; exact mul_nonneg hA (hgr s hsI)
      · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
        calc |H.om.coef l q s 0| ≤ (B.nu κ N * l) * (A * R.growth s) := hω s hs
          _ = A * R.growth s * (B.nu κ N * l) := by ring
    have hsum : |H.th.coef l q s 0| + |H.om.coef l q s 0 / (B.nu κ N * l)| ≤
        2 * A * R.growth s := by
      grind
    calc ‖R.Rhat t s‖ * (|H.th.coef l q s 0| + |H.om.coef l q s 0 / (B.nu κ N * l)|)
        ≤ ‖R.Rhat t s‖ * (2 * A * R.growth s) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ = 2 * A * (‖R.Rhat t s‖ * R.growth s) := by ring
      _ ≤ 2 * A * (CR' * R.growth t) :=
        mul_le_mul_of_nonneg_left (hprop s hsI t ht hs.2) (by positivity)
  obtain ⟨h1, h2⟩ := node_column_ring_s_unq_1_aux_nodeBound R N H l q t ht.1 _ hAbar
  have hlen : t - B.tIn ≤ T := by linarith [ht.2]
  have hmain : 2 * A * (CR' * R.growth t) * (t - B.tIn) ≤ 2 * CR' * T * A * R.growth t := by
    calc 2 * A * (CR' * R.growth t) * (t - B.tIn) ≤ 2 * A * (CR' * R.growth t) * T :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 2 * CR' * T * A * R.growth t := by ring
  refine ⟨h1.trans hmain, h2.trans ?_⟩
  rw [abs_of_nonneg hνl]
  exact mul_le_mul_of_nonneg_left hmain hνl

/-- The same bound for piece `j + 1` from the force of piece `j` at the node. -/
private theorem node_column_ring_s_for_2_aux_pieceNode (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) {Nprev Cg : ℝ}
    (hH : RecipeHyp p R K Nprev Cg) (hAmp : AmpBound p R) {A : ℝ} (hA : 0 ≤ A)
    (j : ℕ) (hj : 1 ≤ j) (l : ℕ) (q : Fin 2) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ)
    (hθ : ∀ s ∈ Icc B.tIn t, |(Ftilde Pr p R Nprev j).th.g l q s 0| ≤ A * R.growth s)
    (hω : ∀ s ∈ Icc B.tIn t, |(Ftilde Pr p R Nprev j).om.g l q s 0| ≤
      (B.nu κ p.N * l) * (A * R.growth s)) :
    |(piece Pr p R Nprev (j + 1)).th.g l q t 0| ≤ 2 * K.CR' * K.Tera * A * R.growth t ∧
      |(piece Pr p R Nprev (j + 1)).om.g l q t 0| ≤
          (B.nu κ p.N * l) * (2 * K.CR' * K.Tera * A * R.growth t) := by
  have hG := hH.gauge
  have hν : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hpiece : piece Pr p R Nprev (j + 1) =
      duhamel R p.N (Layer.Pres2.neg (Ftilde Pr p R Nprev j)) := by
    have h := recipe_duh Pr p R Nprev j hj
    exact h
  have hθ' : ∀ s ∈ Icc B.tIn t, |(Layer.Pres2.neg (Ftilde Pr p R Nprev j)).th.coef l q s 0| ≤
      A * R.growth s := by
    intro s hs
    by_cases hl : l ≤ (Ftilde Pr p R Nprev j).th.L
    · have e1 : (Layer.Pres2.neg (Ftilde Pr p R Nprev j)).th.coef l q s 0 =
          -((Ftilde Pr p R Nprev j).th.g l q s 0) := by
        simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
      rw [e1, abs_neg]; exact hθ s hs
    · have e1 : (Layer.Pres2.neg (Ftilde Pr p R Nprev j)).th.coef l q s 0 = 0 := by
        simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
      rw [e1, abs_zero]; exact mul_nonneg hA (hAmp s ⟨hs.1, hs.2.trans ht.2⟩).1
  have hω' : ∀ s ∈ Icc B.tIn t, |(Layer.Pres2.neg (Ftilde Pr p R Nprev j)).om.coef l q s 0| ≤
      (B.nu κ p.N * l) * (A * R.growth s) := by
    intro s hs
    by_cases hl : l ≤ (Ftilde Pr p R Nprev j).om.L
    · have e1 : (Layer.Pres2.neg (Ftilde Pr p R Nprev j)).om.coef l q s 0 =
          -((Ftilde Pr p R Nprev j).om.g l q s 0) := by
        simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
      rw [e1, abs_neg]; exact hω s hs
    · have e1 : (Layer.Pres2.neg (Ftilde Pr p R Nprev j)).om.coef l q s 0 = 0 := by
        simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
      rw [e1, abs_zero]
      exact mul_nonneg (mul_nonneg hν (Nat.cast_nonneg l))
          (mul_nonneg hA (hAmp s ⟨hs.1, hs.2.trans ht.2⟩).1)
  rw [hpiece]
  exact node_column_ring_s_for_2_aux_duhamelNode R p.N K.CR' K.Tera A hA hν hH.propagator
      (fun s hs ↦ (hAmp s hs).1)
    hH.eraLength _ l q t ht hθ' hω'

/-- A function locally constant near `x` has zero derivatives of positive order there. -/
private theorem node_column_ring_s_for_2_aux_iterConst {F : R2 → ℝ} {x : R2} {c : ℝ}
    (h : F =ᶠ[𝓝 x] fun _ ↦ c)
    (w : List (Fin 2)) (hw : 1 ≤ w.length) : iteratedPartialDeriv w F x = 0 := by
  have hw' : w ≠ [] := by intro h0; rw [h0] at hw; simp at hw
  have h1 := (Filter.EventuallyEq.iteratedPartialDeriv h w).self_of_nhds
  rw [h1, Analysis.iterPartial_const c w hw']

/-- The main piece and the insertion force are constant near the node at each time. -/
private theorem node_column_ring_s_for_2_aux_flatNear (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (t : ℝ) (l : ℕ) (q : Fin 2) :
    (∀ᶠ x in 𝓝 (0 : R2), Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) = 1) ∧
    ((mainPiece Pr p R Nprev).th.g l q t =ᶠ[𝓝 0] fun _ ↦ (mainPiece Pr p R Nprev).th.g l q t 0) ∧
    ((mainPiece Pr p R Nprev).om.g l q t =ᶠ[𝓝 0] fun _ ↦ (mainPiece Pr p R Nprev).om.g l q t 0) ∧
    ((insertionForce Pr p R Nprev).th.g l q t =ᶠ[𝓝 0] fun _ ↦
      (insertionForce Pr p R Nprev).th.g l q t 0) ∧
    ((insertionForce Pr p R Nprev).om.g l q t =ᶠ[𝓝 0] fun _ ↦
      (insertionForce Pr p R Nprev).om.g l q t 0) := by
  have hcont : Continuous fun x : R2 ↦ p.ell⁻¹ • R.backLabel t B.tIn x := by
    unfold NodeRecipeKin.backLabel; exact ((R.Phi B.tIn t).continuous).const_smul (p.ell⁻¹ : ℝ)
  have h0 : p.ell⁻¹ • R.backLabel t B.tIn 0 = 0 := by
    unfold NodeRecipeKin.backLabel; rw [map_zero, smul_zero]
  have hnear : ∀ᶠ x in 𝓝 (0 : R2), Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) = 1 := by
    have hopen : IsOpen {x : R2 | ‖p.ell⁻¹ • R.backLabel t B.tIn x‖ < 1 / 2} :=
      isOpen_lt (continuous_norm.comp hcont) continuous_const
    have hmem : (0 : R2) ∈ {x : R2 | ‖p.ell⁻¹ • R.backLabel t B.tIn x‖ < 1 / 2} := by
      change ‖p.ell⁻¹ • R.backLabel t B.tIn 0‖ < 1 / 2
      rw [h0, norm_zero]; norm_num
    filter_upwards [hopen.mem_nhds hmem] with x hx
    exact Pr.hf.eq_one _ (le_of_lt hx)
  have hf0 : Pr.f (p.ell⁻¹ • R.backLabel t B.tIn 0) = 1 := hnear.self_of_nhds
  refine ⟨hnear, ?_, ?_, ?_, ?_⟩ <;>
  · filter_upwards [hnear] with x hx
    simp only [mainPiece, insertionForce, Layer.Pres2.smulTime, Analysis.Pres.smulFun,
        solOp, solOpPair,
        BoussinesqBlowup.Layer.seedMode,
      Analysis.Pres.coef, Analysis.Pres.zero, hx, hf0]

/-- The first piece and the insertion force have all derivatives of positive order zero at the node.
-/
theorem node_column_ring_s_for_2_aux_flat (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (t : ℝ) (l : ℕ) (q : Fin 2)
    (w : List (Fin 2)) (hw : 1 ≤ w.length) :
    iteratedPartialDeriv w ((mainPiece Pr p R Nprev).th.g l q t) 0 = 0 ∧
    iteratedPartialDeriv w ((mainPiece Pr p R Nprev).om.g l q t) 0 = 0 ∧
    iteratedPartialDeriv w ((piece Pr p R Nprev 1).th.g l q t) 0 = 0 ∧
    iteratedPartialDeriv w ((piece Pr p R Nprev 1).om.g l q t) 0 = 0 ∧
    iteratedPartialDeriv w ((insertionForce Pr p R Nprev).th.g l q t) 0 = 0 ∧
    iteratedPartialDeriv w ((insertionForce Pr p R Nprev).om.g l q t) 0 = 0 := by
  obtain ⟨-, h1, h2, h3, h4⟩ := node_column_ring_s_for_2_aux_flatNear Pr p R Nprev t l q
  have hp1 : piece Pr p R Nprev 1 = mainPiece Pr p R Nprev := by simp [piece, pieceFam]
  refine ⟨node_column_ring_s_for_2_aux_iterConst h1 w hw,
      node_column_ring_s_for_2_aux_iterConst h2 w hw, ?_, ?_,
    node_column_ring_s_for_2_aux_iterConst h3 w hw, node_column_ring_s_for_2_aux_iterConst h4 w hw⟩
  · rw [hp1]; exact node_column_ring_s_for_2_aux_iterConst h1 w hw
  · rw [hp1]; exact node_column_ring_s_for_2_aux_iterConst h2 w hw

/-- The first piece and the main piece have zero first derivatives at the node. -/
theorem node_column_ring_s_for_2_aux_flat1 (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (t : ℝ) (l : ℕ)
    (q : Fin 2) (m : Fin 2) :
    pd m ((piece Pr p R Nprev 1).th.g l q t) 0 = 0 ∧
    pd m ((piece Pr p R Nprev 1).om.g l q t) 0 = 0 ∧
    pd m ((mainPiece Pr p R Nprev).th.g l q t) 0 = 0 ∧
    pd m ((mainPiece Pr p R Nprev).om.g l q t) 0 = 0 := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ :=
    node_column_ring_s_for_2_aux_flat Pr p R Nprev t l q [m] (by simp)
  exact ⟨h3, h4, h1, h2⟩

/-- Triangle inequality for the swirl force of piece `j` over its four rows. -/
private theorem node_column_ring_s_for_2_aux_sumG {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ) (q : Fin 2) (s : ℝ) (x : R2) :
    |(Def46r.FtG B R N Z j).g l q s x| ≤
      |(Def46r.FtG_quad B R N Z j).g l q s x| + |(Def46r.FtG_taylor B R N Z j).g l q s x| +
        |(Def46r.FtG_frozen B R N Z j).g l q s x| +
            |(Def46r.FtG_transport B R N Z j).g l q s x| := by
  unfold Def46r.FtG
  refine (node_column_ring_s_cyl_2_aux_add_abs _ _ l q s x).trans ?_
  refine add_le_add ((node_column_ring_s_cyl_2_aux_add_abs _ _ l q s x).trans ?_) le_rfl
  exact add_le_add (node_column_ring_s_cyl_2_aux_add_abs _ _ l q s x) le_rfl

/-- Converting from trigonometric form at most adds the two slot sizes. -/
private theorem node_column_ring_s_for_2_aux_trigAbs (Q : Analysis.Pres) (l : ℕ) (q : Fin 2)
    (s : ℝ) (x : R2) :
    |(Layer.trigToOm Q).g l q s x| ≤ |Q.g l 0 s x| + |Q.g l 1 s x| := by
  unfold Layer.trigToOm
  dsimp only
  split_ifs
  · exact le_add_of_nonneg_left (abs_nonneg _)
  · rw [abs_neg]; exact le_add_of_nonneg_right (abs_nonneg _)

/-- Triangle inequality for the vorticity force of piece `j` over its twelve rows. -/
private theorem node_column_ring_s_for_2_aux_sumOtrig {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ) (q : Fin 2) (s : ℝ) (x : R2) :
    |(Def46r.FtOTrig B R N Z j).g l q s x| ≤
      |(Def46r.FtO_quad B R N Z j).g l q s x| + |(Def46r.FtO_stretchQuad B R N Z j).g l q s x| +
      |(Def46r.FtO_Hline B R N Z j).g l q s x| + |(Def46r.FtO_advTaylor B R N Z j).g l q s x| +
      |(Def46r.FtO_transport B R N Z j).g l q s x| + |(Def46r.FtO_stretchV B R N Z j).g l q s x| +
      |(Def46r.FtO_torqueJet B R N Z j).g l q s x| + |(Def46r.FtO_torqueCurv B R N Z j).g l q s x| +
      |(Def46r.FtO_torqueEnv B R N Z j).g l q s x| + |(Def46r.FtO_gzNodal B R N Z j).g l q s x| +
      |(Def46r.FtO_gzTaylor B R N Z j).g l q s x| +
          |(Def46r.FtO_bilinear B R N Z j).g l q s x| := by
  unfold Def46r.FtOTrig
  have A := fun (P Q : Analysis.Pres) ↦ node_column_ring_s_cyl_2_aux_add_abs P Q l q s x
  refine (A _ _).trans (add_le_add ?_ le_rfl)
  refine (A _ _).trans (add_le_add ?_ le_rfl)
  refine (A _ _).trans (add_le_add ?_ le_rfl)
  refine (A _ _).trans (add_le_add ?_ le_rfl)
  refine (A _ _).trans (add_le_add ?_ le_rfl)
  refine (A _ _).trans (add_le_add ?_ le_rfl)
  refine (A _ _).trans (add_le_add ?_ le_rfl)
  refine (A _ _).trans (add_le_add ?_ le_rfl)
  refine (A _ _).trans (add_le_add ?_ le_rfl)
  refine (A _ _).trans (add_le_add ?_ le_rfl)
  exact A _ _

/-- The swirl part of `Ftilde` is the swirl force, and its vorticity part is at most the two
trigonometric slots. -/
theorem node_column_ring_s_for_2_aux_FtildeAbs (Pr : Layer.Profiles) (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (j l : ℕ) (q : Fin 2)
    (s : ℝ) (x : R2) :
    (Ftilde Pr p R Nprev j).th.g l q s x =
      (Def46r.FtG B R p.N (pieceFam Pr p R Nprev j) j).g l q s x ∧
    |(Ftilde Pr p R Nprev j).om.g l q s x| ≤
      |(Def46r.FtOTrig B R p.N (pieceFam Pr p R Nprev j) j).g l 0 s x| +
        |(Def46r.FtOTrig B R p.N (pieceFam Pr p R Nprev j) j).g l 1 s x| := by
  refine ⟨rfl, ?_⟩
  change |(Layer.trigToOm (Def46r.FtOTrig B R p.N (pieceFam Pr p R Nprev j) j)).g l q s x| ≤ _
  exact node_column_ring_s_for_2_aux_trigAbs _ l q s x

/-- At the node rows G1 and G3 vanish, so the swirl force there is at most rows G5 and G4. -/
theorem node_column_ring_s_for_2_aux_sumG0 {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ) (q : Fin 2) (s : ℝ)
    (hG1 : (Def46r.FtG_transport B R N Z j).g l q s 0 = 0)
    (hG3 : (Def46r.FtG_taylor B R N Z j).g l q s 0 = 0) :
    |(Def46r.FtG B R N Z j).g l q s 0| ≤
      |(Def46r.FtG_quad B R N Z j).g l q s 0| + |(Def46r.FtG_frozen B R N Z j).g l q s 0| := by
  have h := node_column_ring_s_for_2_aux_sumG R N Z j l q s 0
  rw [hG1, hG3, abs_zero, add_zero, add_zero] at h
  exact h

/-- At the node the vorticity force is at most the rows that survive there: O12, O13, O3, O4, O9,
O10 and O14. -/
theorem node_column_ring_s_for_2_aux_sumO0 {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ) (q : Fin 2) (s : ℝ)
    (hO1 : (Def46r.FtO_transport B R N Z j).g l q s 0 = 0)
    (hO5 : (Def46r.FtO_stretchV B R N Z j).g l q s 0 = 0)
    (hO7 : (Def46r.FtO_torqueJet B R N Z j).g l q s 0 = 0)
    (hO8 : (Def46r.FtO_torqueCurv B R N Z j).g l q s 0 = 0)
    (hO11 : (Def46r.FtO_gzTaylor B R N Z j).g l q s 0 = 0) :
    |(Def46r.FtOTrig B R N Z j).g l q s 0| ≤
      |(Def46r.FtO_quad B R N Z j).g l q s 0| + |(Def46r.FtO_stretchQuad B R N Z j).g l q s 0| +
      |(Def46r.FtO_Hline B R N Z j).g l q s 0| + |(Def46r.FtO_advTaylor B R N Z j).g l q s 0| +
      |(Def46r.FtO_torqueEnv B R N Z j).g l q s 0| + |(Def46r.FtO_gzNodal B R N Z j).g l q s 0| +
      |(Def46r.FtO_bilinear B R N Z j).g l q s 0| := by
  have h := node_column_ring_s_for_2_aux_sumOtrig R N Z j l q s 0
  rw [hO1, hO5, hO7, hO8, hO11, abs_zero] at h
  linarith

/-- Skeleton of the node column bound: each piece at the node is at most
`(2 Crow + 2 Cg + 2)(log N) ^ (...) envScale 1 N ^ (-1 + β)`, given row bounds of that size. -/
theorem node_column_ring_s_for_2_aux_skel (g : RingGeom) (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg)
    (Crow : ℝ) (hCrow : 0 ≤ Crow) :
    ∀ (p : Layer.LayerParams), p.β = β →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 2 ≤ j → ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        (∀ s ∈ Icc B.tIn t, |(Ftilde Pr p R Nprev (j - 1)).th.g l q s 0| ≤
            Crow * Real.log p.N ^ Crow * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) →
        (∀ s ∈ Icc B.tIn t, |(Ftilde Pr p R Nprev (j - 1)).om.g l q s 0| ≤
            (B.nu κ p.N * l) * (Crow * Real.log p.N ^ Crow * p.thetaSeed *
              R.growth s * p.N ^ (-1 + p.β))) →
        |(piece Pr p R Nprev j).th.g l q t 0| ≤
          (2 * Crow + 2 * Cg + 2) * Real.log p.N ^ (2 * Crow + 2 * Cg + 2) * envScale p R 1 t *
            p.N ^ (-1 + p.β) ∧
        |(piece Pr p R Nprev j).om.g l q t 0| ≤
          B.nu κ p.N * l *
            ((2 * Crow + 2 * Cg + 2) * Real.log p.N ^ (2 * Crow + 2 * Cg + 2) *
              envScale p R 1 t * p.N ^ (-1 + p.β)) := by
  intro p _ κ B R K Nprev hH hA j hj t ht l q hθ hω
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  have hν : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = Crow * Real.log p.N ^ Crow * p.thetaSeed * p.N ^ (-1 + p.β) :=
    ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by cas
  have hθ' : ∀ s ∈ Icc B.tIn t, |(Ftilde Pr p R Nprev (j - 1)).th.g l q s 0| ≤ A * R.growth s := by
    grind
  have hω' : ∀ s ∈ Icc B.tIn t, |(Ftilde Pr p R Nprev (j - 1)).om.g l q s 0| ≤
      (B.nu κ p.N * l) * (A * R.growth s) := by
    intro s hs; rw [hAdef]; exact (hω s hs).trans (le_of_eq (by ring))
  have hj1 : 1 ≤ j - 1 := by omega
  obtain ⟨h1, h2⟩ := node_column_ring_s_for_2_aux_pieceNode Pr p R K hH hA hA0 (j - 1) hj1
      l q t ht hθ' hω'
  have hjj : j - 1 + 1 = j := by omega
  rw [hjj] at h1 h2
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  have hCR : K.CR' ≤ Real.log p.N ^ Cg := hG.CR'
  have hTe : K.Tera ≤ Real.log p.N ^ Cg := hG.Tera
  have hCR0 : 0 ≤ K.CR' := by
    have hp := hH.propagator t ht t ht le_rfl
    have hpos := hH.growth_pos t ht
    rw [R.prop.init t ht, ContinuousLinearMap.norm_id, one_mul] at hp
    nlinarith
  have hTe0 : 0 ≤ K.Tera := K.Tera_pos.le
  have hes1 : envScale p R 1 t = R.growth t * p.thetaSeed := by
    unfold envScale; norm_num
  have hLL : Real.log p.N ^ Cg * Real.log p.N ^ Cg * Real.log p.N ^ Crow ≤
      Real.log p.N ^ (2 * Crow + 2 * Cg + 2) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
  have hmain : 2 * K.CR' * K.Tera * A * R.growth t ≤
      (2 * Crow + 2 * Cg + 2) * Real.log p.N ^ (2 * Crow + 2 * Cg + 2) * envScale p R 1 t * p.N ^
        (-1 + p.β) := by
    rw [hAdef, hes1]
    calc 2 * K.CR' * K.Tera * (Crow * Real.log p.N ^ Crow * p.thetaSeed * p.N ^ (-1 + p.β)) *
          R.growth t
        = (2 * Crow) * (K.CR' * K.Tera * Real.log p.N ^ Crow) * (R.growth t * p.thetaSeed) * p.N ^
          (-1 + p.β) := by ring
      _ ≤ (2 * Crow + 2 * Cg + 2) * (Real.log p.N ^ Cg * Real.log p.N ^ Cg * Real.log p.N ^ Crow) *
            (R.growth t * p.thetaSeed) * p.N ^ (-1 + p.β) := by
          gcongr
          · linarith
      _ ≤ (2 * Crow + 2 * Cg + 2) * Real.log p.N ^ (2 * Crow + 2 * Cg + 2) *
            (R.growth t * p.thetaSeed) * p.N ^ (-1 + p.β) := by
          gcongr
  exact ⟨h1.trans hmain, h2.trans
      (mul_le_mul_of_nonneg_left hmain (mul_nonneg hν (Nat.cast_nonneg l)))⟩

end Layer
end Ring
end EulerBlowup
