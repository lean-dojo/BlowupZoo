/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.CoefficientBounds
public import Euler.Transverse.Packets.Budgets.Normal

/-!
# The normal, pressure and corrector budget

The transported normal `m = F^{-T}m₀`, the pressure `π₁` and the curl corrector need bounds on
`F`, `F_t` and on the inverse Gram constant of `D_m = |m|²`. The budget `sourceNormalBudget`
takes only a bound `C` on the deformation and `C₁` on its time derivative. Its amplitude
`9C² + 27C²C₁` and radius are explicit polynomials in these and the Gevrey radius. No inverse or
strain jet bound is an input.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketParentNormalBudget

open Set Euler.PacketCofactor Euler.PacketPiola Euler.Gevrey Euler.TimeLpGramGevrey
  Euler.ParameterWordGevrey

/-- The amplitude `9C² + 27C²C₁` of the normal budget. -/
@[expose] def amplitude (C C₁ : ℝ) : ℝ := 9*C^2+27*C^2*C₁

/-- The radius of the Gram inverse. -/
@[expose] def inverseRadius (R C C₁ : ℝ) : ℝ :=
  2*(1+(1+C)^2*(3*(amplitude C C₁)^2+2))*(R+1)

/-- The radius of the normal budget. -/
@[expose] def radius (R C C₁ : ℝ) : ℝ := 16*(R+4*inverseRadius R C C₁+1)

/-- The amplitude is nonnegative. -/
theorem amplitude_nonneg (C C₁ : ℝ) (hC₁ : 0 ≤ C₁) : 0 ≤ amplitude C C₁ := by cas

/-- The inverse radius is nonnegative. -/
theorem inverseRadius_nonneg (R C C₁ : ℝ) (hR : 0 ≤ R) : 0 ≤ inverseRadius R C C₁ := by cas

/-- The radius is nonnegative. -/
theorem radius_nonneg (R C C₁ : ℝ) (hR : 0 ≤ R) : 0 ≤ radius R C C₁ := by cas

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U)
  (R C C₁ : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
  (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
  (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → EndSpace) x‖ ≤ C * majorant R 0 n)
  (hF₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F₁.field t : ℝ^3 → EndSpace) x‖ ≤ C₁ * majorant R 0 n)

include hR hC hF in
/-- The Gram inverse cost is dominated by the inverse radius. -/
theorem inverse_guard :
    2*gramCost D.normalLower (amplitude C C₁) 1*(R+1) ≤ inverseRadius R C C₁ := by
  have hzero : ∀ t x, ‖D.F.field t x‖ ≤ C := by
    intro t x
    simpa only [norm_iteratedFDeriv_zero, majorant, Nat.zero_add, Nat.factorial_zero,
      Nat.cast_one, pow_zero, mul_one, one_pow] using hF 0 t x
  have hi := D.normalLower_inv_le_of_frame C hC hzero
  calc
    _ = 2*(1+D.normalLower⁻¹*(3*(amplitude C C₁)^2+2))*(R+1) := by
      unfold gramCost
      ring
    _ ≤ 2*(1+(1+C)^2*(3*(amplitude C C₁)^2+2))*(R+1) := by gcongr

/-- The normal budget from the deformation and its time derivative. -/
@[expose]
def sourceNormalBudget (q : ℕ) : Euler.TransversePacketJoin.NormalBudget D q (radius R C C₁) where
  Rc := R
  C := amplitude C C₁
  Ri := inverseRadius R C C₁
  Rc_nonneg := hR
  C_nonneg := amplitude_nonneg C C₁ hC₁
  inverse_radius := inverse_guard D R C C₁ hR hC hF
  inverse_bound n t x := (coefficientInverse_bound D.F D.FInv.field hdet D.inverse_left
    R C hR hC hF n t x).trans
      (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity : 0 ≤ 27*C^2*C₁))
        (majorant_nonneg R hR 0 n))
  strain_bound n t x := (coefficientStrain_bound D.F D.F₁ D.M hdet D.strain_equation
    R C C₁ hR hC hC₁ hF hF₁ n t x).trans
      (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity : 0 ≤ 9*C^2))
        (majorant_nonneg R hR 0 n))
  radius := by
    norm_num [sobolevCoefficientRadius,
        Euler.TransversePacketProvider.Data.correctorCoefficientRadius, radius]
    ring_nf
    exact le_rfl

end Euler.PacketParentNormalBudget
