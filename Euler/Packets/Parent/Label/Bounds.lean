/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Sobolev.Embedding.DerivativeNorm

public import Euler.Mean.Classical.WordBounds

/-!
# Coefficient bounds from label Sobolev blocks

The particle-map bounds (3.15) control ordered physical-label derivatives of `X - id`, `X_t`,
`X_tt` in a fixed Sobolev norm. These `L²` blocks are converted here into uniform spatial bounds
on the coefficients. The embedding constant does not depend on the derivative order. Only the one
derivative from displacement to deformation enlarges the coefficient radius, by a factor four.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketParentLabelBounds

open Set MeasureTheory Finset ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  Euler.MeanSmoothRepresentative Euler.MeanClassicalWordBounds Euler.ParameterWordGevrey
  Euler.CylinderSobolevSpace Euler.Gevrey Euler.OperatorGevreyCalculus
open scoped ContDiff

/-- The Sobolev embedding constant `H³ → L^∞` in dimension three. -/
def embeddingCost : ℝ := sobolevEmbeddingConstant 1 3

/-- The embedding constant is nonnegative. -/
theorem embeddingCost_nonneg : 0 ≤ embeddingCost :=
  sobolevEmbeddingConstant_nonneg 1 3

/-- The iterated derivative is bounded by the word sum of directional derivatives. -/
theorem tensor_le_wordSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ^3 → V) (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ wordSum basisVector f n x :=
  Euler.SobolevDerivativeNorm.multilinear_norm_le_coordinate_sum 3 n _

/-- The continuous representative is bounded by the `H^q` block, `q ≥ 3`. -/
private theorem representative_norm_le_base (u : L2) (hu : SmoothOrbit u) (q : ℕ)
    (hq : 3 ≤ q) (x : ℝ^3) :
    ‖representative u hu x‖ ≤
      embeddingCost*baseSize basisVector q (fun a : ℝ^3 ↦ translation a u) 0 := by
  apply (Euler.MeanSmoothRepresentative.representative_bound u hu x).trans
  apply mul_le_mul_of_nonneg_left _ embeddingCost_nonneg
  apply le_trans _ (baseSize_mono basisVector _ 0 hq)
  exact sum_le_sum (fun k _ ↦ tensor_le_wordSum (fun a : ℝ^3 ↦ translation a u) k 0)

/-- The `n`-th derivative of the continuous representative is bounded by `embeddingCost` times
the order-`n` block. The fixed `H³` embedding is applied after each word, so no norm equivalence
depending on the word length enters. -/
private theorem representative_tensor_le_block (u : L2) (hu : SmoothOrbit u)
    (q : ℕ) (hq : 3 ≤ q) (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (representative u hu) x‖ ≤
      embeddingCost*block basisVector q (fun a : ℝ^3 ↦ translation a u) n 0 := by
  apply (tensor_le_wordSum (representative u hu) n x).trans
  unfold wordSum block
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  rw [representative_word basisVector u hu w x]
  have h := representative_norm_le_base (ordinaryWord basisVector u w)
    (ordinaryWord_smooth basisVector u hu w) q hq x
  have he : (fun a : ℝ^3 ↦ translation a (ordinaryWord basisVector u w)) =
      wordDerivative basisVector (fun a : ℝ^3 ↦ translation a u) w :=
    funext (ordinaryWord_translation basisVector u hu w)
  rw [he] at h
  exact h

/-- The block bound of `representative_tensor_le_block` for any continuous field `f` a.e. equal to
`u`, not only for the representative chosen by the Sobolev reconstruction. -/
private theorem field_tensor_le_block (u : L2) (hu : SmoothOrbit u)
    (f : ℝ^3 → ℝ^3) (hf : Continuous f) (hrep : (u : ℝ^3 → ℝ^3) =ᵐ[volume] f)
    (q : ℕ) (hq : 3 ≤ q) (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n f x‖ ≤
      embeddingCost*block basisVector q (fun a : ℝ^3 ↦ translation a u) n 0 := by
  have he := representative_unique u hu f hf hrep
  rw [← he]
  exact representative_tensor_le_block u hu q hq n x

/-- Factorial block bounds give a Gevrey bound on the representative. -/
theorem field_tensor_gevrey (u : L2) (hu : SmoothOrbit u)
    (f : ℝ^3 → ℝ^3) (hf : Continuous f) (hrep : (u : ℝ^3 → ℝ^3) =ᵐ[volume] f)
    (q : ℕ) (hq : 3 ≤ q) (R A : ℝ)
    (hb : ∀ n, block basisVector q (fun a : ℝ^3 ↦ translation a u) n 0 ≤ A*majorant R 0 n)
    (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ (embeddingCost*A)*majorant R 0 n :=
  (field_tensor_le_block u hu f hf hrep q hq n x).trans
    ((mul_le_mul_of_nonneg_left (hb n) embeddingCost_nonneg).trans_eq (by ring))

/-- A Gevrey bound on the blocks of `u` with radius `R` and amplitude `A` gives a Gevrey bound on
the gradient `∇f` with radius `4R` and amplitude `c_S A R`. -/
private theorem gradient_gevrey (u : L2) (hu : SmoothOrbit u)
    (f : ℝ^3 → ℝ^3) (hf : Continuous f) (hrep : (u : ℝ^3 → ℝ^3) =ᵐ[volume] f)
    (q : ℕ) (hq : 3 ≤ q) (R A : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hb : ∀ n, block basisVector q (fun a : ℝ^3 ↦ translation a u) n 0 ≤ A*majorant R 0 n)
    (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (fderiv ℝ f) x‖ ≤ (embeddingCost*A*R)*majorant (4*R) 0 n := by
  rw [norm_iteratedFDeriv_fderiv]
  have h := field_tensor_gevrey u hu f hf hrep q hq R A hb (n+1) x
  have hs := majorant_one_le_radius_four R hR n
  change majorant R 0 (n+1) ≤ R*majorant (4*R) 0 n at hs
  exact h.trans
      ((mul_le_mul_of_nonneg_left hs (mul_nonneg embeddingCost_nonneg hA)).trans_eq (by ring))

/-- The gradient bound of `gradient_gevrey` survives composition with a contraction `L`, such as
the source scaling `a = ℓ y`. -/
theorem gradient_scaled_gevrey (u : L2) (hu : SmoothOrbit u)
    (f : ℝ^3 → ℝ^3) (hf : ContDiff ℝ ∞ f) (hrep : (u : ℝ^3 → ℝ^3) =ᵐ[volume] f)
    (q : ℕ) (hq : 3 ≤ q) (R A : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hb : ∀ n, block basisVector q (fun a : ℝ^3 ↦ translation a u) n 0 ≤ A*majorant R 0 n)
    (L : ℝ^3 →L[ℝ] ℝ^3) (hL : ‖L‖ ≤ 1) (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ f (L y)) x‖ ≤
      (embeddingCost*A*R)*majorant (4*R) 0 n := by
  change ‖iteratedFDeriv ℝ n (fderiv ℝ f ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (hf.fderiv_right (m := ∞) (by simp)) x (by simp)]
  have hc := (iteratedFDeriv ℝ n (fderiv ℝ f) (L x)).norm_compContinuousLinearMap_le
    (fun _ : Fin n ↦ L)
  simp only [prod_const, card_univ, Fintype.card_fin] at hc
  apply hc.trans
  apply le_trans _ (gradient_gevrey u hu f hf.continuous hrep q hq R A hR hA hb n (L x))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg L) hL)
    (norm_nonneg (iteratedFDeriv ℝ n (fderiv ℝ f) (L x)))

/-- The deformation `id + ∇f ∘ L` satisfies the Gevrey bound with amplitude `1 + c_S A R`. The
identity is kept out of the `L²` datum `u`, which is the displacement. -/
theorem deformation_scaled_gevrey (u : L2) (hu : SmoothOrbit u)
    (f : ℝ^3 → ℝ^3) (hf : ContDiff ℝ ∞ f) (hrep : (u : ℝ^3 → ℝ^3) =ᵐ[volume] f)
    (q : ℕ) (hq : 3 ≤ q) (R A : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hb : ∀ n, block basisVector q (fun a : ℝ^3 ↦ translation a u) n 0 ≤ A*majorant R 0 n)
    (L : ℝ^3 →L[ℝ] ℝ^3) (hL : ‖L‖ ≤ 1) (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (fun y ↦ ContinuousLinearMap.id ℝ ℝ^3+fderiv ℝ f (L y)) x‖ ≤
      (1+embeddingCost*A*R)*majorant (4*R) 0 n :=
  add_bound (fun _ : ℝ^3 ↦ ContinuousLinearMap.id ℝ ℝ^3) (fun y ↦ fderiv ℝ f (L y))
    contDiff_const ((hf.fderiv_right (m := ∞) (by simp)).comp L.contDiff)
    (4*R) 1 (embeddingCost*A*R) 0
    (const_bound (ContinuousLinearMap.id ℝ ℝ^3) (4*R) 1 (by positivity) norm_id_le)
    (gradient_scaled_gevrey u hu f hf hrep q hq R A hR hA hb L hL) n x

end Euler.PacketParentLabelBounds
