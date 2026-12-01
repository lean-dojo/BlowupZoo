/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.TransverseCosts
public import Euler.Transverse.Packets.Forward.Budget

/-!
# The zero-history forward budget

When `t₀ = 0` there is no history interval, and the transverse budget only needs forward bounds on
`[0,S]`. Its radius is an explicit polynomial in the Gevrey radius and the bounds `C`, `C₁`, `C_p`
for the deformation, its time derivative and the propagator. Cofactor bounds discharge the Gram
inverse cost. The only growth estimate used is the weighted homogeneous propagator bound of
hypothesis (iii) of §3.2.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketParentForwardBudget

open Set ContinuousLinearMap Euler.TransversePacketProvider Euler.PacketPiola Euler.PacketCofactor
  Euler.PacketParentTransverseCosts Euler.PacketParentMeanCoercivity Euler.Gevrey
  Euler.ParameterWordGevrey Euler.SourceForwardCoefficient Euler.LinearFundamentalExistence
open scoped ContDiff BoundedContinuousFunction

/-- The explicit radius of the zero-history forward budget. -/
@[expose] def radius (q : ℕ) (T R C C₁ Cp : ℝ) : ℝ :=
  1+sobolevCoefficientRadius (Fin 4) R+
    sobolevCoefficientRadius (Fin 4) (4*inverseRadius R C)+
    2*forwardCost q T 0 R C C₁ Cp*(sobolevCoefficientRadius (Fin 4) (4*inverseRadius R C)+1)

/-- The radius dominates every cost guard of the forward budget. -/
private theorem radius_guards (q : ℕ) (T R C C₁ Cp : ℝ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hCp : 0 ≤ Cp) :
    1 ≤ radius q T R C C₁ Cp ∧
    sobolevCoefficientRadius (Fin 4) R ≤ radius q T R C C₁ Cp ∧
    sobolevCoefficientRadius (Fin 4) (4*inverseRadius R C) ≤ radius q T R C C₁ Cp ∧
    2*forwardCost q T 0 R C C₁ Cp*(sobolevCoefficientRadius (Fin 4) (4*inverseRadius R C)+1) ≤
      radius q T R C C₁ Cp := by
  have hr := sobolevCoefficientRadius_nonneg (ι := Fin 4) R hR
  have hi := sobolevCoefficientRadius_nonneg (ι := Fin 4) (4*inverseRadius R C)
    (mul_nonneg (by norm_num) (inverseRadius_nonneg R C hR))
  have hf := forwardCost_nonneg q T 0 R C C₁ Cp hT le_rfl hR hC hC₁ hCp
  have hfr := mul_nonneg hf (add_nonneg hi zero_le_one)
  unfold radius
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private local instance : NormedRing (U →L[ℝ] U) := inferInstance
private local instance : NormedRing (ℝ^3 →ᵇ U →L[ℝ] U) := inferInstance

/-- The forward budget built from determinant-one deformation bounds and the propagator bound. -/
@[expose] def sourceForwardBudget (D : Data U) (q : ℕ) (R C C₁ Cp : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hCp : 0 ≤ Cp)
    (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
    (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → EndSpace) x‖ ≤ C * majorant R 0 n)
    (hF₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F₁.field t : ℝ^3 → EndSpace) x‖ ≤ C₁ * majorant R 0 n)
    (g : C(Icc (0 : ℝ) D.T, ℝ)) (hg : ∀ t, 0 < g t)
    (hg0 : g ⟨0, le_rfl, D.T_pos.le⟩ = 1)
    (Ω : Set ℝ^3) (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω)
    (hsub : D.support ⊆ Ω) (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1 / 2 : ℝ))
    (hprop : ∀ t s : Icc (0 : ℝ) D.T, s ≤ t → ∀ x : ℝ^3, ‖x‖ ≤ (1/2 : ℝ) →
      ‖((fundamentalPath (A := ℝ^3 →ᵇ U →L[ℝ] U) D.T D.T_pos.le
          (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos
            D.frame_lower)).forward t x).comp
        ((fundamentalPath (A := ℝ^3 →ᵇ U →L[ℝ] U) D.T D.T_pos.le
          (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos
            D.frame_lower)).backward s x)‖ ≤ Cp*g t/g s) :
    Euler.TransversePacketForward.Budget D (Fin 4) q := by
  have hzero : ∀ t x, ‖D.F.field t x‖ ≤ C := by
    intro t x
    simpa only [norm_iteratedFDeriv_zero, majorant, Nat.zero_add, Nat.factorial_zero,
      Nat.cast_one, pow_zero, mul_one, one_pow] using hF 0 t x
  have hi : D.frameLower⁻¹ ≤ gramInverseEnvelope C := by
    simpa only [gramInverseEnvelope, add_comm] using D.frameLower_inv_le_of_frame C hdet hzero
  have hr : 1 ≤ radius q D.T R C C₁ Cp ∧
      sobolevCoefficientRadius (Fin 4) R ≤ radius q D.T R C C₁ Cp ∧
      sobolevCoefficientRadius (Fin 4) (4*inverseRadius R C) ≤ radius q D.T R C C₁ Cp ∧
      2*forwardCost q D.T 0 R C C₁ Cp*(sobolevCoefficientRadius (Fin 4)
        (4*inverseRadius R C)+1) ≤ radius q D.T R C C₁ Cp :=
    (by exact radius_guards q D.T R C C₁ Cp D.T_pos.le hR hC hC₁ hCp)
  have hf := forwardCost_bound q D.T 0 R C C₁ Cp 1 D.T_pos.le hR hC hC₁ hCp (by norm_num)
  have hri : 0 ≤ sobolevCoefficientRadius (Fin 4) (4*inverseRadius R C)+1 :=
    add_nonneg (sobolevCoefficientRadius_nonneg (ι := Fin 4) _
      (mul_nonneg (by norm_num) (inverseRadius_nonneg R C hR))) zero_le_one
  refine {
    g := g
    positive := hg
    initial_one := hg0
    neighborhood := Ω
    neighborhood_measurable := hΩ
    neighborhood_open := hΩo
    support_subset := hsub
    neighborhood_halfball := hΩball
    Rc := R
    C₀ := C
    C₁ := C₁
    C := Cp
    Ri := inverseRadius R C
    R := radius q D.T R C C₁ Cp
    Rc_nonneg := hR
    C₀_nonneg := hC
    C₁_nonneg := hC₁
    C_nonneg := hCp
    frame_bound := hF
    frameDerivative_bound := hF₁
    forward_inverse := inverseRadius_bound R C _ hR hi
    radius_one := hr.1
    frame_radius := hr.2.1
    forcing_radius := hr.2.2.1
    forward_radius := ?_
    propagator := hprop }
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) hri).trans hr.2.2.2

end Euler.PacketParentForwardBudget
