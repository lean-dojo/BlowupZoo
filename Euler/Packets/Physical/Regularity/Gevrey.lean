/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.OperatorGevreyCalculus

import Euler.Analysis.Gevrey.Basic
public import Euler.Packets.Flow.Inverse.Gevrey
public import Euler.Analysis.Cylinder.Jets.PhysicalTensor.Basic

/-!
# Gevrey bounds for the physical reconstruction

A lifted correction `e` on the phase domain becomes a physical velocity by multiplying with the
parent deformation `F` on the phase graph and composing with the inverse parent flow (§3.7). Each
derivative on the physical graph can cost a factor of the frequency `k`, which is recorded by the
factor `frequencyFactor k m`. `physicalField_gevrey` bounds the graph field,
`graphReconstruction_gevrey` adds the deformation, and `physicalReconstruction_gevrey` composes
with the inverse flow, whose Gevrey radius enters through `physicalRadius`. The amplitude `κ`
passes through each step unchanged.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 10.7 and 10.8.
-/

public section

noncomputable section

namespace Euler.CylinderPhysicalTensor

open Euler.LiftedGradientSpace Euler.MetricTransport Euler.CylinderSobolev Euler.Gevrey
open scoped ContDiff

/-- If the lifted field `e` has lifted derivatives bounded by `A Sⁿ (n!)²`, its restriction to the
phase graph `θ = k m·x` has Gevrey bound `A` with radius `frequencyFactor k m · S`. -/
theorem physicalField_gevrey (P k : ℝ) (m : ℝ^3) (e : LiftDomain P → ℝ^3)
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift P e x)) (A S : ℝ)
    (hb : ∀ n x, (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w e x‖) ≤
      A * S ^ n * (n.factorial : ℝ) ^ 2) (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (physicalField P k m e) x‖ ≤
      A*majorant (frequencyFactor k m*S) 0 n := by
  exact ((physicalTensor_norm_le P k m e he n x).trans
    (mul_le_mul_of_nonneg_left (hb n _) (pow_nonneg (frequencyFactor_nonneg k m) n))).trans_eq
    (by simp only [majorant, Nat.add_zero, mul_pow]; ring)

end Euler.CylinderPhysicalTensor

namespace Euler.PacketPhysicalGevrey

open Set Euler.LiftedGradientSpace Euler.MetricTransport Euler.CylinderSobolev
  Euler.CylinderPhysicalTensor Euler.PacketInverseFlowGevrey Euler.PacketPiola
  Euler.OperatorGevreyCalculus Euler.Gevrey
open scoped ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) (P κ k : ℝ)
  (e : Icc (0 : ℝ) D.T → LiftDomain P → ℝ^3)
  (he : ∀ t x, ContDiff ℝ ∞ (localFieldLift P (e t) x))

/-- The field `κ F(t,x) e(t)` on the phase graph, before composition with the inverse flow. -/
@[expose] def graphReconstruction (t : Icc (0 : ℝ) D.T) (x : ℝ^3) : ℝ^3 :=
  κ • D.F.field t x (physicalField P k D.m₀ (e t) x)

include he in
/-- The graph reconstruction is smooth in space. -/
theorem graphReconstruction_contDiff (t : Icc (0 : ℝ) D.T) :
    ContDiff ℝ ∞ (graphReconstruction D P κ k e t) :=
  ((D.F.smooth t).clm_apply (physicalField_contDiff P k D.m₀ (e t) (he t))).const_smul κ

variable (R C A S : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hA : 0 ≤ A) (hS : 0 ≤ S)
  (hF : ∀ n t x,
    ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → (ℝ^3 →L[ℝ] ℝ^3)) x‖ ≤ C * majorant R 0 n)
  (hb : ∀ n t x, (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (e t) x‖) ≤
    A * S ^ n * (n.factorial : ℝ) ^ 2)

include he hR hC hA hS hF hb in
/-- Gevrey bound for the graph reconstruction with amplitude `3|κ|CA` and radius
`R + frequencyFactor k m₀ · S`. -/
private theorem graphReconstruction_gevrey (n : ℕ) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (graphReconstruction D P κ k e t) x‖ ≤
      (|κ| *3*C*A)*majorant (R+frequencyFactor k D.m₀*S) 0 n := by
  let Rg := R+frequencyFactor k D.m₀*S
  have hRg : 0 ≤ Rg := add_nonneg hR (mul_nonneg (frequencyFactor_nonneg k D.m₀) hS)
  have hFR : ∀ n x, ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → (ℝ^3 →L[ℝ] ℝ^3)) x‖ ≤
      C*majorant Rg 0 n := fun n x ↦ (hF n t x).trans
    (mul_le_mul_of_nonneg_left (majorant_radius_mono R Rg hR
      (le_add_of_nonneg_right (mul_nonneg (frequencyFactor_nonneg k D.m₀) hS)) 0 n) hC)
  have heR : ∀ n x, ‖iteratedFDeriv ℝ n (physicalField P k D.m₀ (e t)) x‖ ≤
      A*majorant Rg 0 n := fun n x ↦
    (physicalField_gevrey P k D.m₀ (e t) (he t) A S (fun n x ↦ hb n t x) n x).trans
      (mul_le_mul_of_nonneg_left (majorant_radius_mono (frequencyFactor k D.m₀*S) Rg
        (mul_nonneg (frequencyFactor_nonneg k D.m₀) hS) (le_add_of_nonneg_left hR) 0 n) hA)
  have hprod := clm_apply_bound (D.F.field t) (physicalField P k D.m₀ (e t))
    (D.F.smooth t) (physicalField_contDiff P k D.m₀ (e t) (he t)) Rg C A hRg hC hA 0 0 hFR heR n x
  change ‖iteratedFDeriv ℝ n (fun y ↦ κ • (D.F.field t y (physicalField P k D.m₀ (e t) y))) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply'
    (((D.F.smooth t).clm_apply (physicalField_contDiff P k D.m₀ (e t) (he t))).contDiffAt.of_le
      (by simp : (n : ℕ∞ω) ≤ ∞)), norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hprod (abs_nonneg κ)).trans_eq
      (by simp only [Nat.zero_add]; ring)

variable (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
  (hY : ∀ t, Differentiable ℝ (Y t))
  (hXY : ∀ t x, X t (Y t x) = x)
  (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)

/-- The physical velocity correction: the graph reconstruction composed with the inverse flow
`Y`. -/
@[expose] def physicalReconstruction (t : Icc (0 : ℝ) D.T) (x : ℝ^3) : ℝ^3 :=
  graphReconstruction D P κ k e t (Y t x)

/-- The Gevrey radius of the physical reconstruction after composition with the inverse flow. -/
@[expose] def physicalRadius : ℝ :=
  sourceInverseRadius C R*(9*C^2*(R+frequencyFactor k D.m₀*S)+2)

include he hR hC hA hS hF hb hX hY hXY hdet in
/-- Gevrey bound for the physical reconstruction, with amplitude `3|κ|CA` and radius
`physicalRadius`. -/
theorem physicalReconstruction_gevrey (n : ℕ) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (physicalReconstruction D P κ k e Y t) x‖ ≤
      (|κ| *3*C*A)*(physicalRadius D k R C S)^n*(n.factorial : ℝ)^2 := by
  apply pullback_gevrey D X Y hX hY hXY R C hR hdet hF
    (graphReconstruction D P κ k e) (graphReconstruction_contDiff D P κ k e he)
    (|κ| *3*C*A) (R+frequencyFactor k D.m₀*S) (by positivity)
    (add_nonneg hR (mul_nonneg (frequencyFactor_nonneg k D.m₀) hS)) _ n t x
  intro j s y
  simpa only [majorant, Nat.add_zero, mul_assoc] using
    graphReconstruction_gevrey D P κ k e he R C A S hR hC hA hS hF hb j s y

end Euler.PacketPhysicalGevrey
