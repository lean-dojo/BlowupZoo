/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Mean.Coercivity
import Euler.Analysis.Parameters.Sobolev.Summation.CostMonotone
public import Euler.Transverse.Packets.Budgets.Basic

/-!
# Polynomial envelopes for the transverse costs

Every inverse radius guard of the transverse packet budget is bounded here by an explicit
polynomial in the time length, the Gevrey radius, and the bounds `C`, `C₁`, `C_p` on the
deformation, its first time derivative and the propagator. The inverse bound is derived from
determinant one. No inverse solver norm or forcing-dependent constant enters `radius`, and no
bound on the second time derivative of the deformation or on the pressure Hessian.

## Main definitions

* `historyCost`, `inverseRadius`, `forwardCost`: the polynomial envelopes of the history inverse,
  the radius of the Gram inverse and the forward solve. The envelope of the Gram inverse is
  `Euler.PacketParentMeanCoercivity.accelerationCost`.
* `radius`: the radius of the transverse budget.

## Main results

* `historyCost_bound`, `accelerationCost_bound`, `inverseRadius_bound`, `forwardCost_bound`: each
  inverse cost is at most its envelope.
* `radius_guards`: the radius dominates every guard of the transverse budget.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketParentTransverseCosts

open Euler.ParameterWordGevrey Euler.TransverseGevreyInverse Euler.TransverseCoefficientGevrey
  Euler.TransverseFixedSobolev Euler.TimeLpGramSobolev Euler.FixedEvolutionSobolev
  Euler.SourceCylinderForwardSobolev Euler.LinearDuhamel Euler.PacketParentMeanCoercivity

/-- The cost of the history inverse. -/
@[expose] def historyCost (q : ℕ) (T R C C₁ : ℝ) : ℝ :=
  inverseBlockCost (Fin 4) q (inverseEnvelope C C₁) R (formCost T C C₁)
    (forcingBlockAmplitude (Fin 4) q T R C C₁ 1)

/-- The radius of the Gram inverse. -/
@[expose] def inverseRadius (R C : ℝ) : ℝ :=
  2*(1+gramInverseEnvelope C*(3*C^2+2))*(R+1)

/-- The cost of the forward Sobolev solve. -/
@[expose] def forwardCost (q : ℕ) (S Ti R C C₁ Cp : ℝ) : ℝ :=
  forwardSobolevCost (Fin 4) q S Cp (Ti+2)
    (Euler.SourceCylinderForwardSobolev.forcingCost (Fin 4) q (inverseRadius R C) C)
    (18*inverseRadius R C*C*C₁) (4*inverseRadius R C)

/-- The final radius of the transverse budget. -/
@[expose] def radius (q : ℕ) (T S Ti R C C₁ Cp : ℝ) : ℝ :=
  1+2*(historyCost q T R C C₁+accelerationCost q R C C₁ 1+
    accelerationCost q R C C₁ (Ti+2))*(sobolevCoefficientRadius (Fin 4) R+1)+
    sobolevCoefficientRadius (Fin 4) (4*inverseRadius R C)+
    2*forwardCost q S Ti R C C₁ Cp*(sobolevCoefficientRadius (Fin 4) (4*inverseRadius R C)+1)

/-- The inverse cost of the time form is at most the inverse envelope. -/
private theorem inverseCost_le (T C C₁ c : ℝ) (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hc : 0 < c)
    (hi : c⁻¹ ≤ gramInverseEnvelope C) : inverseCost T C C₁ c ≤ inverseEnvelope C C₁ := by
  have hi0 : 0 ≤ gramInverseEnvelope C := by unfold gramInverseEnvelope; positivity
  have ht0 : 0 ≤ transportCeiling T C C₁ c := by unfold transportCeiling; positivity
  have ht : transportCeiling T C C₁ c ≤ transportEnvelope C C₁ := by
    unfold transportCeiling transportEnvelope
    calc
      _ ≤ 1+((2*(gramInverseEnvelope C)^2*C^2*C₁+gramInverseEnvelope C*C₁)*1+
        gramInverseEnvelope C*C) := by gcongr
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht 2) (by norm_num)

/-- The history cost is nonnegative. -/
private theorem historyCost_nonneg (q : ℕ) (T R C C₁ : ℝ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) :
    0 ≤ historyCost q T R C C₁ := by
  have hf : 0 ≤ formCost T C C₁ := by unfold formCost derivativeCost; positivity
  have hb := forcingBlockAmplitude_nonneg (Fin 4) q T R C C₁ 1 hT hR hC hC₁ zero_le_one
  have ha := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q R _ hR hf
  have hs := sobolevInverseCost_nonneg (inverseEnvelope C C₁) _ (inverseEnvelope_nonneg C C₁) ha q
  unfold historyCost inverseBlockCost
  positivity

/-- The inverse radius is nonnegative. -/
theorem inverseRadius_nonneg (R C : ℝ) (hR : 0 ≤ R) : 0 ≤ inverseRadius R C := by
  unfold inverseRadius gramInverseEnvelope
  positivity

/-- The forward cost is nonnegative. -/
theorem forwardCost_nonneg (q : ℕ) (S Ti R C C₁ Cp : ℝ)
    (hS : 0 ≤ S) (hTi : 0 ≤ Ti) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hCp : 0 ≤ Cp) :
    0 ≤ forwardCost q S Ti R C C₁ Cp := by
  have hi := inverseRadius_nonneg R C hR
  have ha : 0 ≤
      forwardSobolevAmplitude (Fin 4) q S Cp (18*inverseRadius R C*C*C₁) (4*inverseRadius R C) := by
    apply sobolevCoefficientAmplitude_nonneg _ _ _ (by positivity)
    unfold frozenAmplitude; positivity
  have hs := sobolevInverseCost_nonneg 1 _ zero_le_one ha q
  have hf : 0 ≤ Euler.SourceCylinderForwardSobolev.forcingCost (Fin 4) q (inverseRadius R C) C := by
    unfold Euler.SourceCylinderForwardSobolev.forcingCost
    exact mul_nonneg (by norm_num)
        (sobolevCoefficientAmplitude_nonneg _ _ _ (by positivity) (by positivity))
  unfold forwardCost forwardSobolevCost
  positivity

/-- The history inverse cost for coercivity `c` is at most `historyCost`. -/
theorem historyCost_bound (q : ℕ) (T R C C₁ c : ℝ)
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (hc : 0 < c) (hi : c⁻¹ ≤ gramInverseEnvelope C) :
    blockCost (Fin 4) q T R C C₁ c 1 ≤ historyCost q T R C C₁ := by
  have hI : 0 ≤ inverseCost T C C₁ c := by unfold inverseCost; positivity
  have hf : 0 ≤ formCost T C C₁ := by unfold formCost derivativeCost; positivity
  exact inverseBlockCost_mono q hI hR hf
    (forcingBlockAmplitude_nonneg (Fin 4) q T R C C₁ 1 hT hR hC hC₁ zero_le_one)
    (inverseCost_le T C C₁ c hT hT1 hC hC₁ hc hi) le_rfl le_rfl

/-- The acceleration inverse cost is at most `accelerationCost`. -/
theorem accelerationCost_bound (q : ℕ) (R C C₁ c V W : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hc : 0 < c)
    (hi : c⁻¹ ≤ gramInverseEnvelope C) (hV : 0 ≤ V) (hVW : V ≤ W) :
    gramBlockCost (Fin 4) q c R C (accelerationBlockAmplitude (Fin 4) q R C C₁ 1 V) ≤
      accelerationCost q R C C₁ W := by
  have ha := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q R C hR hC
  have hb := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q R C₁ hR hC₁
  have hd := accelerationBlockAmplitude_nonneg (ι := Fin 4) q R C C₁ 1 V hR hC hC₁ zero_le_one hV
  apply inverseBlockCost_mono q (inv_nonneg.mpr hc.le) hR (by positivity) hd hi le_rfl
  unfold accelerationBlockAmplitude
  gcongr

/-- The Gram inverse radius for lower bound `c` is at most `inverseRadius`. -/
theorem inverseRadius_bound (R C c : ℝ) (hR : 0 ≤ R)
    (hi : c⁻¹ ≤ gramInverseEnvelope C) :
    2*Euler.TimeLpGramGevrey.gramCost c C 1*(R+1) ≤ inverseRadius R C := by
  unfold Euler.TimeLpGramGevrey.gramCost inverseRadius
  rw [show 3*C^2+(1 : ℝ)+1=3*C^2+2 by ring]
  gcongr

/-- The trace cost on `[0,T]` is at most `T_i + 2` when `T⁻¹ ≤ T_i`. -/
theorem traceCost_le (T Ti : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hi : T⁻¹ ≤ Ti) :
    traceCost T ≤ Ti+2 := by
  have hTi : 0 ≤ Ti := (inv_nonneg.mpr hT.le).trans hi
  have hs : Real.sqrt T ≤ 1 := by nlinarith [Real.sqrt_nonneg T, Real.sq_sqrt hT.le]
  have hm := mul_le_mul hi hs (Real.sqrt_nonneg T) hTi
  unfold traceCost
  nlinarith

/-- The forward Sobolev cost is at most `forwardCost`. -/
theorem forwardCost_bound (q : ℕ) (S Ti R C C₁ Cp V : ℝ)
    (hS : 0 ≤ S) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hCp : 0 ≤ Cp)
    (hV : V ≤ Ti + 2) :
    forwardSobolevCost (Fin 4) q S Cp V
      (Euler.SourceCylinderForwardSobolev.forcingCost (Fin 4) q (inverseRadius R C) C)
      (18*inverseRadius R C*C*C₁) (4*inverseRadius R C) ≤ forwardCost q S Ti R C C₁ Cp := by
  have hi := inverseRadius_nonneg R C hR
  have ha : 0 ≤
      forwardSobolevAmplitude (Fin 4) q S Cp (18*inverseRadius R C*C*C₁) (4*inverseRadius R C) := by
    apply sobolevCoefficientAmplitude_nonneg _ _ _ (by positivity)
    unfold frozenAmplitude; positivity
  have hs := sobolevInverseCost_nonneg 1 _ zero_le_one ha q
  unfold forwardCost forwardSobolevCost
  gcongr

/-- The radius dominates every guard of the transverse budget. -/
theorem radius_guards (q : ℕ) (T S Ti R C C₁ Cp : ℝ)
    (hT : 0 ≤ T) (hS : 0 ≤ S) (hTi : 0 ≤ Ti) (hR : 0 ≤ R)
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hCp : 0 ≤ Cp) :
    2*historyCost q T R C C₁*(sobolevCoefficientRadius (Fin 4) R+1) ≤
        radius q T S Ti R C C₁ Cp ∧
    2*accelerationCost q R C C₁ 1*(sobolevCoefficientRadius (Fin 4) R+1) ≤
        radius q T S Ti R C C₁ Cp ∧
    2*accelerationCost q R C C₁ (Ti+2)*(sobolevCoefficientRadius (Fin 4) R+1) ≤
        radius q T S Ti R C C₁ Cp ∧
    sobolevCoefficientRadius (Fin 4) (4*inverseRadius R C) ≤ radius q T S Ti R C C₁ Cp ∧
    2*forwardCost q S Ti R C C₁ Cp*(sobolevCoefficientRadius (Fin 4) (4*inverseRadius R C)+1) ≤
        radius q T S Ti R C C₁ Cp := by
  have hw := historyCost_nonneg q T R C C₁ hT hR hC hC₁
  have hg := accelerationCost_nonneg q R C C₁ 1 hR hC hC₁ zero_le_one
  have hc := accelerationCost_nonneg q R C C₁ (Ti+2) hR hC hC₁ (by positivity)
  have hf := forwardCost_nonneg q S Ti R C C₁ Cp hS hTi hR hC hC₁ hCp
  have hr := sobolevCoefficientRadius_nonneg (ι := Fin 4) R hR
  have hi := sobolevCoefficientRadius_nonneg (ι := Fin 4) (4*inverseRadius R C)
    (mul_nonneg (by norm_num) (inverseRadius_nonneg R C hR))
  have hwr := mul_nonneg hw (add_nonneg hr zero_le_one)
  have hgr := mul_nonneg hg (add_nonneg hr zero_le_one)
  have hcr := mul_nonneg hc (add_nonneg hr zero_le_one)
  have hfr := mul_nonneg hf (add_nonneg hi zero_le_one)
  unfold radius
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

end Euler.PacketParentTransverseCosts
