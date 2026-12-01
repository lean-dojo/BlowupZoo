/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Variational.GevreyInverse
public import Euler.Transverse.Fixed.Evolution.Regularity
public import Euler.Analysis.Parameters.Sobolev.Inversion.TensorInverse
import Euler.Analysis.Parameters.Sobolev.Product.Gevrey
import Euler.Analysis.Parameters.Sobolev.Algebra.Linear

/-!
# Fixed Sobolev estimates for the transverse history

The Sobolev part of Lemma 3.2 (b) on the history interval. The base order stays inside each
external word, and only the coefficient tensor bounds are converted to word sums. Forcing and
solution use the same external radius and base order. The recurrence is applied to the coercive
inverse with its polynomial norm bound.

## Main definitions

* `forcingBlockAmplitude`: the amplitude of the forcing term in the block recurrence.
* `blockCost`: the cost of one step of the recurrence.

## Main results

* `solver_block_gevrey`: the zero-trace solver gains one factorial shift.
* `velocityLp_block_gevrey`: the same estimate for the coordinate velocity.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4, 8.3 and 8.4.
-/

public section

noncomputable section

namespace Euler.TransverseFixedSobolev

open Set ContinuousLinearMap InnerProductSpace Euler.TimeLp Euler.VolterraConvolution
  Euler.TimeH1FrameTransport Euler.TransverseFixedSpaceInverse Euler.TransverseParameterRegularity
  Euler.TransverseCoefficientGevrey Euler.TransverseGevreyInverse Euler.CoerciveProjection
  Euler.OperatorGevreyCalculus Euler.ParameterWordGevrey Euler.Gevrey
open scoped ContDiff

/-- The amplitude of the forcing term in the block recurrence. -/
@[expose] def forcingBlockAmplitude (ι : Type*) [Fintype ι] (q : ℕ) (T Rc C₀ C₁ Cf : ℝ) : ℝ :=
  3*sobolevCoefficientAmplitude ι q Rc (T*derivativeCost T C₀ C₁)*Cf

/-- The cost of one step of the block recurrence for the fixed inverse. -/
@[expose] def blockCost (ι : Type*) [Fintype ι] (q : ℕ) (T Rc C₀ C₁ c Cf : ℝ) : ℝ :=
  inverseBlockCost ι q (inverseCost T C₀ C₁ c) Rc (formCost T C₀ C₁)
    (forcingBlockAmplitude ι q T Rc C₀ C₁ Cf)

/-- The forcing block amplitude is nonnegative. -/
theorem forcingBlockAmplitude_nonneg (ι : Type*) [Fintype ι] (q : ℕ) (T Rc C₀ C₁ Cf : ℝ)
    (hT : 0 ≤ T) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCf : 0 ≤ Cf) :
    0 ≤ forcingBlockAmplitude ι q T Rc C₀ C₁ Cf := by
  have hb := sobolevCoefficientAmplitude_nonneg (ι := ι) q Rc (T*derivativeCost T C₀ C₁)
    hRc (by unfold derivativeCost; positivity)
  unfold forcingBlockAmplitude
  positivity

/-- The block cost is at least one. -/
theorem blockCost_one_le (ι : Type*) [Fintype ι] (q : ℕ) (T Rc C₀ C₁ c Cf : ℝ)
    (hT : 0 ≤ T) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hCf : 0 ≤ Cf) : 1 ≤ blockCost ι q T Rc C₀ C₁ c Cf := by
  have hI : 0 ≤ inverseCost T C₀ C₁ c := by unfold inverseCost; positivity
  have hC : 0 ≤ formCost T C₀ C₁ := by unfold formCost; positivity
  have hA := sobolevCoefficientAmplitude_nonneg (ι := ι) q Rc _ hRc hC
  have hB := forcingBlockAmplitude_nonneg ι q T Rc C₀ C₁ Cf hT hRc hC₀ hC₁ hCf
  have hS := sobolevInverseCost_nonneg (inverseCost T C₀ C₁ c)
    (sobolevCoefficientAmplitude ι q Rc (formCost T C₀ C₁)) hI hA q
  unfold blockCost inverseBlockCost
  linarith [mul_nonneg hS (add_nonneg hA hB)]

variable {X U E ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]

/-- The forcing pullback `-Pᵀ`, `P = fixedFramePrimitive`, has derivative bounds that depend only
on the coefficient bounds. -/
private theorem forcingOperator_bound (T : ℝ) (hT : 0 ≤ T)
    (Q Q₁ : X → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
    (Rc C₀ C₁ : ℝ) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀ * majorant Rc 0 n)
    (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁ * majorant Rc 0 n)
    (n : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ n (fun y ↦ -(fixedFramePrimitive T hT (Q y) (Q₁ y)).adjoint) x‖ ≤
      (T * derivativeCost T C₀ C₁) * majorant Rc 0 n :=
  neg_bound (fun y ↦ (fixedFramePrimitive T hT (Q y) (Q₁ y)).adjoint)
    Rc (T*derivativeCost T C₀ C₁) 0
    (adjoint_bound (fun y ↦ fixedFramePrimitive T hT (Q y) (Q₁ y))
      (contDiff_fixedFramePrimitive T hT Q Q₁ hQ hQ₁)
      Rc (T*derivativeCost T C₀ C₁) hRc (by unfold derivativeCost; positivity) 0
      (fixedFramePrimitive_bound T hT Q Q₁ hQ hQ₁ Rc C₀ C₁ hRc hC₀ hC₁ hbQ hbQ₁)) n x

variable (directions : ι → X) (hdir : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : X → C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (H : X → C(Icc (0 : ℝ) T, E →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hLower : ∀ x t v, c * ‖v‖ ^ 2 ≤ ‖Q x t v‖ ^ 2)
  (hd : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (Q x)) (Q₁ x t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hPotential : ∀ x t v, ⟪H x t v, v⟫_ℝ ≤ K * ‖v‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)
  (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
  (Q₂ : X → C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (hd₁ : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (Q₁ x)) (Q₂ x t) (Icc (0 : ℝ) T) t)
  (hframe : ∀ x t, Q₂ x t = -((H x t).comp (Q x t)))
  (Rc C₀ C₁ Cf R : ℝ) (hRc : 0 ≤ Rc)
  (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCf : 0 ≤ Cf)
  (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀ * majorant Rc 0 n)
  (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁ * majorant Rc 0 n)
  (hR : 2 * blockCost ι q T Rc C₀ C₁ c Cf * (sobolevCoefficientRadius ι Rc + 1) ≤ R)

include hdir hQ hQ₁ hd₁ hframe hRc hC₀ hC₁ hCf hbQ hbQ₁ hR

/-- The zero-trace coordinate solver gains one factorial shift, at the same external radius and
base Sobolev order as the forcing. -/
private theorem solver_block_gevrey (f : X → TimeLp T E) (hf : ContDiff ℝ ∞ f) (d : ℕ)
    (hfb : ∀ n x, block directions q f n x ≤ Cf * majorant R d n) (n : ℕ) (x : X) :
    block directions q (fun y ↦ fixedFrameSolver T hT (Q y) (Q₁ y) (H y)
      c hc (hLower y) (hd y) K hK (hPotential y) hsmall (f y)) n x ≤ majorant R (d + 1) n := by
  let A := fun y ↦ fixedFrameOperator T hT (Q y) (Q₁ y) (H y)
  let δ := fun y ↦ fixedCoercivity T (Q y) (Q₁ y) c
  let J := fun y ↦ -(fixedFramePrimitive T hT (Q y) (Q₁ y)).adjoint
  let v := fun y ↦ fixedFrameSolver T hT (Q y) (Q₁ y) (H y)
    c hc (hLower y) (hd y) K hK (hPotential y) hsmall (f y)
  let rhs := fun y ↦ J y (f y)
  have hδ (y : X) : 0 < δ y := fixedCoercivity_pos T hT (Q y) (Q₁ y) c hc
  have hco (y : X) (u : zeroTraceDerivatives (U := U) T hT) :
      δ y*‖u‖^2 ≤ ⟪A y u,u⟫_ℝ :=
    fixedFrameOperator_coercive T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
      K hK (hPotential y) hsmall u
  let inv := fun y ↦ coerciveInverse (A y) (δ y) (hδ y) (hco y)
  have hA : ContDiff ℝ ∞ A := contDiff_fixedFrameOperator T hT Q Q₁ H hQ hQ₁ Q₂ hd hd₁ hframe
  have hJ : ContDiff ℝ ∞ J :=
    (contDiff_adjoint (contDiff_fixedFramePrimitive T hT Q Q₁ hQ hQ₁)).neg
  have hv : ContDiff ℝ ∞ v := contDiff_fixedFrameSolution T hT Q Q₁ H c hc hLower hd
    K hK hPotential hsmall hQ hQ₁ Q₂ hd₁ hframe f hf
  have hrhs : ContDiff ℝ ∞ rhs := hJ.clm_apply hf
  have heq (y : X) : A y (v y) = rhs y :=
    operator_inverse_apply (A y) (δ y) (hδ y) (hco y) (rhs y)
  have hinv (y : X) : ‖inv y‖ ≤ inverseCost T C₀ C₁ c := by
    apply (coerciveInverse_norm_le (A y) (δ y) (hδ y) (hco y)).trans
    apply fixedCoercivity_inv_le T hT (Q y) (Q₁ y) c hc C₀ C₁
    · simpa only [norm_iteratedFDeriv_zero,majorant,Nat.add_zero,pow_zero,
        Nat.factorial_zero,Nat.cast_one,one_pow,mul_one] using hbQ 0 y
    · simpa only [norm_iteratedFDeriv_zero,majorant,Nat.add_zero,pow_zero,
        Nat.factorial_zero,Nat.cast_one,one_pow,mul_one] using hbQ₁ 0 y
  have hCA : 0 ≤ formCost T C₀ C₁ := by unfold formCost; positivity
  have hCJ : 0 ≤ T*derivativeCost T C₀ C₁ := by unfold derivativeCost; positivity
  have hM := blockCost_one_le ι q T Rc C₀ C₁ c Cf hT hRc hC₀ hC₁ hCf
  have hrR : sobolevCoefficientRadius ι Rc ≤ R := by
    nlinarith [sobolevCoefficientRadius_nonneg (ι := ι) Rc hRc]
  have hAb (k y) : ‖iteratedFDeriv ℝ k A y‖ ≤ formCost T C₀ C₁*majorant Rc 0 k :=
    fixedFrameOperator_bound T hT Q Q₁ H hQ hQ₁ Q₂ hd hd₁ hframe Rc C₀ C₁ hRc hC₀ hC₁ hbQ hbQ₁ k y
  have hJb (k y) : ‖iteratedFDeriv ℝ k J y‖ ≤ (T*derivativeCost T C₀ C₁)*majorant Rc 0 k :=
    forcingOperator_bound T hT Q Q₁ hQ hQ₁ Rc C₀ C₁ hRc hC₀ hC₁ hbQ hbQ₁ k y
  have hrhsb (k y) : block directions q rhs k y ≤
      forcingBlockAmplitude ι q T Rc C₀ C₁ Cf*majorant R d k :=
    block_clm_apply_gevrey_of_tensor_bound directions hdir q J f hJ hf Rc R
      (T*derivativeCost T C₀ C₁) Cf hRc hrR hCJ hCf hJb d hfb k y
  exact inverse_block_gevrey_of_tensor directions hdir q A v rhs hA hv hrhs heq inv
    (fun y u ↦ inverse_operator_apply (A y) (δ y) (hδ y) (hco y) u)
    (inverseCost T C₀ C₁ c) Rc (formCost T C₀ C₁) (forcingBlockAmplitude ι q T Rc C₀ C₁ Cf) R
    hRc hCA (forcingBlockAmplitude_nonneg ι q T Rc C₀ C₁ Cf hT hRc hC₀ hC₁ hCf)
    hinv hAb hR d hrhsb n x

/-- Forgetting the zero-trace subtype is a contraction, so the coordinate L² velocity has the same
word estimate. -/
theorem velocityLp_block_gevrey (f : X → TimeLp T E) (hf : ContDiff ℝ ∞ f) (d : ℕ)
    (hfb : ∀ n x, block directions q f n x ≤ Cf * majorant R d n) (n : ℕ) (x : X) :
    block directions q (fun y ↦ Euler.TransverseFixedEvolution.velocityLp T hT (Q y) (Q₁ y) (H y)
      c hc (hLower y) (hd y) K hK (hPotential y) hsmall (f y)) n x ≤ majorant R (d + 1) n := by
  let v := fun y ↦ fixedFrameSolver T hT (Q y) (Q₁ y) (H y)
    c hc (hLower y) (hd y) K hK (hPotential y) hsmall (f y)
  have hv : ContDiff ℝ ∞ v := contDiff_fixedFrameSolution T hT Q Q₁ H c hc hLower hd
    K hK hPotential hsmall hQ hQ₁ Q₂ hd₁ hframe f hf
  have hb := solver_block_gevrey directions hdir q T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall
    hQ hQ₁ Q₂ hd₁ hframe Rc C₀ C₁ Cf R hRc hC₀ hC₁ hCf hbQ hbQ₁ hR f hf d hfb n x
  exact (block_comp_clm_le_of_norm_le_one directions q
    (zeroTraceDerivatives (U := U) T hT).subtypeL
    (zeroTraceDerivatives (U := U) T hT).norm_subtypeL_le v hv n x).trans hb

end Euler.TransverseFixedSobolev
