/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.OperatorGevreyCalculus

import Euler.Analysis.Gevrey.Basic
public import Euler.Packets.Physical.Bounds.FrequencyBounds

/-!
# Gevrey bounds for the physical pressure force

The pressure part of the correction is transported by the inverse transpose `F⁻ᵀ` of the parent
deformation, so the physical force is `κF⁻ᵀp` composed with the inverse flow (§3.7). Since the
deformation has determinant one, `F⁻ᵀ` is the transposed cofactor matrix and inherits the Gevrey
bounds of `F` (`inverseTranspose_gevrey`). The force then has the same polynomial frequency
losses as the velocity correction in `physicalReconstruction_gevrey`, stated as a power bound in
`k` by `physicalPressureForce_power_bound`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 10.7 and 10.8.
-/

public section

noncomputable section

namespace Euler.PacketPhysicalGevrey

open Set Euler.LiftedGradientSpace Euler.MetricTransport Euler.CylinderSobolev
  Euler.CylinderPhysicalTensor Euler.PacketInverseFlowGevrey Euler.PacketPiola
  Euler.OperatorGevreyCalculus Euler.Gevrey Euler.TransverseGramInverse Euler.PacketCofactor
open scoped ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) (P κ k : ℝ)
  (e : Icc (0 : ℝ) D.T → LiftDomain P → ℝ^3)
  (he : ∀ t x, ContDiff ℝ ∞ (localFieldLift P (e t) x))

/-- The pressure force `κ F⁻ᵀ(t,x) p(t)` on the phase graph. -/
@[expose] def graphPressureForce (t : Icc (0 : ℝ) D.T) (x : ℝ^3) : ℝ^3 :=
  κ • (D.FInv.field t x).adjoint (physicalField P k D.m₀ (e t) x)

include he in
/-- The graph pressure force is smooth in space. -/
private theorem graphPressureForce_contDiff (t : Icc (0 : ℝ) D.T) :
    ContDiff ℝ ∞ (graphPressureForce D P κ k e t) :=
  ((((realAdjoint (U := ℝ^3) (E := ℝ^3)).contDiff.comp (D.FInv.smooth t))).clm_apply
    (physicalField_contDiff P k D.m₀ (e t) (he t))).const_smul κ

variable (R C A S : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hA : 0 ≤ A) (hS : 0 ≤ S)
  (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
  (hF : ∀ n t x,
    ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → (ℝ^3 →L[ℝ] ℝ^3)) x‖ ≤ C * majorant R 0 n)
  (hb : ∀ n t x, (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (e t) x‖) ≤
    A * S ^ n * (n.factorial : ℝ) ^ 2)

include hR hC hdet hF in
/-- Gevrey bound for the inverse transpose of the parent deformation, with amplitude `9C²`. -/
private theorem inverseTranspose_gevrey (n : ℕ) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (fun y ↦ (D.FInv.field t y).adjoint) x‖ ≤
      (9*C^2)*majorant R 0 n :=
  adjoint_bound (D.FInv.field t) (D.FInv.smooth t) R (9*C^2) hR (by positivity) 0
    (fun j y ↦ coefficientInverse_bound D.F D.FInv.field hdet D.inverse_left R C hR hC hF j t y) n
        x

include he hR hC hA hS hdet hF hb in
/-- Gevrey bound for the graph pressure force with amplitude `27|κ|C²A`. -/
private theorem graphPressureForce_gevrey (n : ℕ) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (graphPressureForce D P κ k e t) x‖ ≤
      (|κ| *27*C^2*A)*majorant (R+frequencyFactor k D.m₀*S) 0 n := by
  let Rg := R+frequencyFactor k D.m₀*S
  have hRg : 0 ≤ Rg := add_nonneg hR (mul_nonneg (frequencyFactor_nonneg k D.m₀) hS)
  have hFR : ∀ n x, ‖iteratedFDeriv ℝ n (fun y ↦ (D.FInv.field t y).adjoint) x‖ ≤
      (9*C^2)*majorant Rg 0 n :=
          fun n x ↦ (inverseTranspose_gevrey D R C hR hC hdet hF n t x).trans
    (mul_le_mul_of_nonneg_left (majorant_radius_mono R Rg hR
      (le_add_of_nonneg_right (mul_nonneg (frequencyFactor_nonneg k D.m₀) hS)) 0 n) (by positivity))
  have heR : ∀ n x, ‖iteratedFDeriv ℝ n (physicalField P k D.m₀ (e t)) x‖ ≤
      A*majorant Rg 0 n := fun n x ↦
    (physicalField_gevrey P k D.m₀ (e t) (he t) A S (fun n x ↦ hb n t x) n x).trans
      (mul_le_mul_of_nonneg_left (majorant_radius_mono (frequencyFactor k D.m₀*S) Rg
        (mul_nonneg (frequencyFactor_nonneg k D.m₀) hS) (le_add_of_nonneg_left hR) 0 n) hA)
  have hI : ContDiff ℝ ∞ (fun y ↦ (D.FInv.field t y).adjoint) :=
    (realAdjoint (U := ℝ^3) (E := ℝ^3)).contDiff.comp (D.FInv.smooth t)
  have hprod := clm_apply_bound (fun y ↦ (D.FInv.field t y).adjoint) (physicalField P k D.m₀ (e t))
    hI (physicalField_contDiff P k D.m₀ (e t) (he t)) Rg (9*C^2) A hRg
        (by positivity) hA 0 0 hFR heR n x
  change ‖iteratedFDeriv ℝ n (fun y ↦ κ • ((D.FInv.field t y).adjoint
    (physicalField P k D.m₀ (e t) y))) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply'
    ((hI.clm_apply (physicalField_contDiff P k D.m₀ (e t) (he t))).contDiffAt.of_le
      (by simp : (n : ℕ∞ω) ≤ ∞)), norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hprod (abs_nonneg κ)).trans_eq
      (by simp only [Nat.zero_add]; ring)

variable (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
  (hY : ∀ t, Differentiable ℝ (Y t))
  (hXY : ∀ t x, X t (Y t x) = x)

/-- The physical pressure force: the graph pressure force composed with the inverse flow `Y`. -/
@[expose] def physicalPressureForce (t : Icc (0 : ℝ) D.T) (x : ℝ^3) : ℝ^3 :=
  graphPressureForce D P κ k e t (Y t x)

include he hR hC hA hS hF hb hX hY hXY hdet in
/-- Gevrey bound for the physical pressure force, with radius `physicalRadius`. -/
private theorem physicalPressureForce_gevrey (n : ℕ) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (physicalPressureForce D P κ k e Y t) x‖ ≤
      (|κ| *27*C^2*A)*(physicalRadius D k R C S)^n*(n.factorial : ℝ)^2 := by
  apply pullback_gevrey D X Y hX hY hXY R C hR hdet hF
    (graphPressureForce D P κ k e) (graphPressureForce_contDiff D P κ k e he)
    (|κ| *27*C^2*A) (R+frequencyFactor k D.m₀*S) (by positivity)
    (add_nonneg hR (mul_nonneg (frequencyFactor_nonneg k D.m₀) hS)) _ n t x
  intro j s y
  simpa only [majorant, Nat.add_zero, mul_assoc] using
    graphPressureForce_gevrey D P κ k e he R C A S hR hC hA hS hdet hF hb j s y

include he hR hC hA hS hF hb hX hY hXY hdet in
/-- For `k ≥ 1` and `|κ| ≤ 1`, the `n`th derivative of the physical pressure force is at most
`9C·physicalFixedCost·A·kⁿ`. -/
theorem physicalPressureForce_power_bound (hk : 1 ≤ k) (hκ : |κ| ≤ 1)
    (n : ℕ) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (physicalPressureForce D P κ k e Y t) x‖ ≤
      (9*C*physicalFixedCost D R C S n)*A*k^n := by
  have h := physicalPressureForce_gevrey D P κ k e he R C A S hR hC hA hS hdet hF hb
    X Y hX hY hXY n t x
  have hL := (sourceInverseRadius_pos C R hR).le
  have hr : 0 ≤ physicalRadius D k R C S := by
    unfold physicalRadius
    have hf := frequencyFactor_nonneg k D.m₀
    positivity
  have ha : |κ| *27*C^2*A ≤ 27*C^2*A := by
    simpa only [one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hκ (by positivity : 0 ≤ 27*C^2*A)
  have hbnd := mul_le_mul ha
    (pow_le_pow_left₀ hr (physicalRadius_le_linear D k R C S hk hR hS) n)
    (pow_nonneg hr n) (by positivity)
  exact h.trans ((mul_le_mul_of_nonneg_right hbnd (sq_nonneg (n.factorial : ℝ))).trans_eq
    (by unfold physicalFixedCost; rw [mul_pow]; ring))

end Euler.PacketPhysicalGevrey
