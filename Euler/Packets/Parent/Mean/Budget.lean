/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Mean.Coercivity
import Euler.Analysis.Parameters.Sobolev.Summation.CostMonotone
public import Euler.Mean

/-!
# The mean-solver budget from parent jets

The mean equation (3.37) is solved by the variational inverse of §3.3. Its budget needs the
operator, forcing and weak costs and the cost `Euler.PacketParentMeanCoercivity.accelerationCost`
of the Gram inverse. Each is an explicit polynomial in the bounds `C`, `C₁` of the deformation
and of its first time derivative, the boundary size `L` and an upper bound `T_i` for the inverse
time length. `sourceMeanBudget` assembles them with the radius `radius`. No bound on the second
time derivative of the deformation, on the pressure Hessian or on `M(0)` enters.

## Main definitions

* `operatorCost`, `forcingCost`, `weakCost`: the costs of the mean inverse.
* `radius`: the radius of the mean budget.
* `sourceMeanBudget`: the mean budget from the parent jets.

## Main results

* `radius_guards`: the radius dominates every guard of the mean budget.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.PacketParentMeanBudget

open Set Real Euler.MeanCoefficients Euler.PacketPiola Euler.PacketCofactor Euler.Gevrey
  Euler.ParameterWordGevrey EulerMeanBoundary Euler.MeanFixedSobolevGevrey
  Euler.MeanTranslatedGevrey Euler.MeanSourceFixedInverse Euler.MeanStrongContinuousGevrey
  Euler.PacketParentMeanCoercivity

/-- The operator block cost of the mean inverse. -/
@[expose] def operatorCost (q : ℕ) (T R C C₁ L : ℝ) : ℝ :=
  operatorBlockAmplitude (Fin 4) q T R C C₁ scaledBoundaryOperatorAmplitude L

/-- The forcing block cost of the mean inverse. -/
@[expose] def forcingCost (q : ℕ) (T R C C₁ : ℝ) : ℝ :=
  forcingBlockAmplitude (Fin 4) q T R C C₁ 1

/-- The cost of the weak mean solve. -/
@[expose] def weakCost (q : ℕ) (T R C C₁ L : ℝ) : ℝ :=
  1+sobolevInverseCost (inverseEnvelope C C₁) (operatorCost q T R C C₁ L) q*
    (operatorCost q T R C C₁ L+forcingCost q T R C C₁)

/-- The final radius of the mean budget. -/
@[expose] def radius (q : ℕ) (T Ti R C C₁ L : ℝ) : ℝ :=
  1+2*(weakCost q T R C C₁ L+accelerationCost q R C C₁ 1+accelerationCost q R C C₁ (Ti+2))*
    (sobolevCoefficientRadius (Fin 4) R+1)

/-- The operator cost is nonnegative. -/
private theorem operatorCost_nonneg (q : ℕ) (T R C C₁ L : ℝ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) : 0 ≤ operatorCost q T R C C₁ L :=
  sobolevCoefficientAmplitude_nonneg q R _ hR
    (operatorAmplitude_nonneg T C C₁ scaledBoundaryOperatorAmplitude L hT
      scaledBoundaryOperatorAmplitude_nonneg)

/-- The forcing cost is nonnegative. -/
private theorem forcingCost_nonneg (q : ℕ) (T R C C₁ : ℝ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) :
    0 ≤ forcingCost q T R C C₁ := by
  have ha := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q R (T*(T*C₁+C)) hR (by positivity)
  unfold forcingCost forcingBlockAmplitude
  positivity

/-- The weak cost is at least one. -/
private theorem weakCost_one_le (q : ℕ) (T R C C₁ L : ℝ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) :
    1 ≤ weakCost q T R C C₁ L := by
  have ho := operatorCost_nonneg q T R C C₁ L hT hR
  have hf := forcingCost_nonneg q T R C C₁ hT hR hC hC₁
  have hi := sobolevInverseCost_nonneg (inverseEnvelope C C₁) _
    (inverseEnvelope_nonneg C C₁) ho q
  unfold weakCost
  exact le_add_of_nonneg_right (mul_nonneg hi (add_nonneg ho hf))

/-- The radius dominates every guard of the mean budget. -/
private theorem radius_guards (q : ℕ) (T Ti R C C₁ L : ℝ)
    (hT : 0 ≤ T) (hTi : 0 ≤ Ti) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) :
    2*weakCost q T R C C₁ L*(sobolevCoefficientRadius (Fin 4) R+1) ≤ radius q T Ti R C C₁ L ∧
    2*accelerationCost q R C C₁ 1*(sobolevCoefficientRadius (Fin 4) R+1) ≤
      radius q T Ti R C C₁ L ∧
    2*accelerationCost q R C C₁ (Ti+2)*(sobolevCoefficientRadius (Fin 4) R+1) ≤
      radius q T Ti R C C₁ L := by
  have hw := zero_le_one.trans (weakCost_one_le q T R C C₁ L hT hR hC hC₁)
  have hg := accelerationCost_nonneg q R C C₁ 1 hR hC hC₁ zero_le_one
  have hgc := accelerationCost_nonneg q R C C₁ (Ti+2) hR hC hC₁ (by positivity)
  have hr := add_nonneg (sobolevCoefficientRadius_nonneg (ι := Fin 4) R hR) zero_le_one
  have hw' := mul_nonneg hw hr
  have hg' := mul_nonneg hg hr
  have hgc' := mul_nonneg hgc hr
  unfold radius
  constructor
  · nlinarith
  constructor <;> nlinarith

variable (D : Euler.MeanPacketProvider.Data) (q : ℕ) (Ti R C C₁ : ℝ)
  (hT : D.T ≤ 1) (hTi : D.T⁻¹ ≤ Ti) (hR : 1024 ≤ R)
  (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
  (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
  (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → EndSpace) x‖ ≤ C * majorant R 0 n)
  (hF₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F₁.field t : ℝ^3 → EndSpace) x‖ ≤ C₁ * majorant R 0 n)

/-- The mean budget from the Gevrey bounds of the parent deformation `F` and of `F_t`. No bound on
`F_tt`, on the pressure Hessian or on `M(0)` is used. -/
@[expose]
def sourceMeanBudget : Euler.MeanPacketProvider.Budget D q (radius q D.T Ti R C C₁ D.L) := by
  have hR0 : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1024).trans hR
  have hTi0 : 0 ≤ Ti := (inv_nonneg.mpr D.T_pos.le).trans hTi
  have hzero : ∀ t x, ‖D.F.field t x‖ ≤ C := by
    intro t x
    simpa only [norm_iteratedFDeriv_zero, majorant, Nat.zero_add, Nat.factorial_zero,
      Nat.cast_one, pow_zero, mul_one, one_pow] using hF 0 t x
  have hone : ∀ t x, ‖D.F₁.field t x‖ ≤ C₁ := by
    intro t x
    simpa only [norm_iteratedFDeriv_zero, majorant, Nat.zero_add, Nat.factorial_zero,
      Nat.cast_one, pow_zero, mul_one, one_pow] using hF₁ 0 t x
  have hInv := sourceInverse_bound D C C₁ hC hC₁ hdet hzero hone hT
  have hGram := gramInverse_bound D C hdet hzero
  have hi0 : 0 ≤ (sourceFixedCoercivity D.T D.F D.F₁ D.opInv)⁻¹ :=
    inv_nonneg.mpr (sourceFixedCoercivity_pos D.T D.T_pos.le D.F D.F₁ D.opInv).le
  have ho : 0 ≤ operatorCost q D.T R C C₁ D.L :=
    (by exact operatorCost_nonneg q D.T R C C₁ D.L D.T_pos.le hR0)
  have hf : 0 ≤ forcingCost q D.T R C C₁ :=
    (by exact forcingCost_nonneg q D.T R C C₁ D.T_pos.le hR0 hC hC₁)
  have hs0 := sobolevInverseCost_nonneg (inverseEnvelope C C₁) _ (inverseEnvelope_nonneg C C₁) ho q
  have hs :
      sobolevInverseCost (sourceFixedCoercivity D.T D.F D.F₁ D.opInv)⁻¹
        (operatorCost q D.T R C C₁ D.L) q ≤
      sobolevInverseCost (inverseEnvelope C C₁) (operatorCost q D.T R C C₁ D.L) q :=
    (by exact sobolevInverseCost_mono hi0 ho hInv le_rfl q)
  have hop : sobolevInverseCost (sourceFixedCoercivity D.T D.F D.F₁ D.opInv)⁻¹
      (operatorCost q D.T R C C₁ D.L) q*operatorCost q D.T R C C₁ D.L ≤
      weakCost q D.T R C C₁ D.L := by
    apply (mul_le_mul_of_nonneg_right hs ho).trans
    unfold weakCost
    nlinarith [mul_nonneg hs0 hf]
  have hfp : sobolevInverseCost (sourceFixedCoercivity D.T D.F D.F₁ D.opInv)⁻¹
      (operatorCost q D.T R C C₁ D.L) q*forcingCost q D.T R C C₁ ≤
      weakCost q D.T R C C₁ D.L := by
    apply (mul_le_mul_of_nonneg_right hs hf).trans
    unfold weakCost
    nlinarith [mul_nonneg hs0 ho]
  have hsqrt : sqrt D.T ≤ 1 := by nlinarith [sqrt_nonneg D.T, sq_sqrt D.T_pos.le]
  have htrace : coordinateTraceCost D.T ≤ Ti+2 := by
    unfold coordinateTraceCost
    have hmul := mul_le_mul hTi hsqrt (sqrt_nonneg D.T) hTi0
    nlinarith
  have ht0 := coordinateTraceCost_nonneg D.T D.T_pos.le
  have hg0 : 0 ≤ D.frameLower⁻¹ := inv_nonneg.mpr D.frameLower_pos.le
  have hd0 :=
      accelerationBlockAmplitude_nonneg (ι := Fin 4) q R C C₁ 1 1 hR0 hC hC₁ zero_le_one zero_le_one
  have hdt := accelerationBlockAmplitude_nonneg (ι := Fin 4) q R C C₁ 1 (coordinateTraceCost D.T)
    hR0 hC hC₁ zero_le_one ht0
  have hacc : accelerationBlockAmplitude (Fin 4) q R C C₁ 1 (coordinateTraceCost D.T) ≤
      accelerationBlockAmplitude (Fin 4) q R C C₁ 1 (Ti+2) := by
    have ha := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q R C hR0 hC
    have hb := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q R C₁ hR0 hC₁
    unfold accelerationBlockAmplitude
    gcongr
  have hg :
      inverseBlockCost (Fin 4) q D.frameLower⁻¹ R (3*C^2)
        (accelerationBlockAmplitude (Fin 4) q R C C₁ 1 1) ≤
      inverseBlockCost (Fin 4) q (gramInverseEnvelope C) R (3*C^2)
        (accelerationBlockAmplitude (Fin 4) q R C C₁ 1 1) :=
    (by
      exact inverseBlockCost_mono (ι := Fin 4) q hg0 hR0
        (by positivity : 0 ≤ 3*C^2) hd0 hGram le_rfl le_rfl)
  have hgc :
      inverseBlockCost (Fin 4) q D.frameLower⁻¹ R (3*C^2)
        (accelerationBlockAmplitude (Fin 4) q R C C₁ 1 (coordinateTraceCost D.T)) ≤
      inverseBlockCost (Fin 4) q (gramInverseEnvelope C) R (3*C^2)
        (accelerationBlockAmplitude (Fin 4) q R C C₁ 1 (Ti+2)) :=
    (by
      exact inverseBlockCost_mono (ι := Fin 4) q hg0 hR0
        (by positivity : 0 ≤ 3*C^2) hdt hGram le_rfl hacc)
  have hr :
      2*weakCost q D.T R C C₁ D.L*(sobolevCoefficientRadius (Fin 4) R+1) ≤
        radius q D.T Ti R C C₁ D.L ∧
      2*accelerationCost q R C C₁ 1*(sobolevCoefficientRadius (Fin 4) R+1) ≤
        radius q D.T Ti R C C₁ D.L ∧
      2*accelerationCost q R C C₁ (Ti+2)*(sobolevCoefficientRadius (Fin 4) R+1) ≤
        radius q D.T Ti R C C₁ D.L :=
    (by exact radius_guards q D.T Ti R C C₁ D.L D.T_pos.le hTi0 hR0 hC hC₁)
  have hr0 := add_nonneg (sobolevCoefficientRadius_nonneg (ι := Fin 4) R hR0) zero_le_one
  refine {
    Rc := R
    M := weakCost q D.T R C C₁ D.L
    CF := C
    CF₁ := C₁
    Cf := 1
    radius_lower := hR
    inverse_cost_lower := by
      exact weakCost_one_le q D.T R C C₁ D.L D.T_pos.le hR0 hC hC₁
    CF_nonneg := hC
    CF₁_nonneg := hC₁
    Cf_nonneg := zero_le_one
    operator_budget := hop
    forcing_budget := hfp
    radius_budget := hr.1
    acceleration_budget := ?_
    continuous_acceleration_budget := ?_
    frame_bound := hF
    frame_derivative_bound := hF₁
    forcing_one := le_rfl
    forcing_time := hsqrt }
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 2))
      hr0).trans hr.2.1
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgc (by norm_num : (0 : ℝ) ≤ 2))
      hr0).trans hr.2.2

end Euler.PacketParentMeanBudget
