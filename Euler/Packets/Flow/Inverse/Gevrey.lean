/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.Composition.InverseMap
public import Euler.Packets.Parent.CoefficientBounds

/-!
# Gevrey regularity of the inverse parent flow

The parent flow `X` has deformation `F` with determinant one, so the
inverse flow `Y` has derivative `F⁻¹ ∘ Y` and `F⁻¹` is the adjugate of `F`.
Gevrey bounds on `F` with constant `C` and radius `R` therefore give Gevrey
bounds on `Y` with constant `9C²` and radius `1 + 18C²R`, and composing a
Gevrey field with `Y` only enlarges the radius. No jet of the inverse flow
or the inverse deformation is assumed separately.

## Main definitions

* `sourceInverseRadius`: the Gevrey radius `1 + 18C²R` of the inverse flow.

## Main results

* `inverseFlow_fderiv`: the derivative of `Y` is `F⁻¹ ∘ Y`.
* `inverseFlow_gevrey`: Gevrey bounds with constant `9C²` for the inverse flow.
* `pullback_gevrey`: composing a Gevrey field with `Y` only enlarges the radius.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

open scoped ContDiff BoundedContinuousFunction

namespace Euler.PacketInverseFlowGevrey

open Set Euler.Gevrey Euler.GevreyComposition Euler.PacketCofactor Euler.PacketPiola

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U)
  (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
  (hY : ∀ t, Differentiable ℝ (Y t))
  (hXY : ∀ t x, X t (Y t x) = x)

include hX hY hXY in
/-- The derivative of the inverse flow is the inverse deformation evaluated
along the inverse flow. -/
theorem inverseFlow_fderiv (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    fderiv ℝ (Y t) x = D.FInv.field t (Y t x) := by
  apply fderiv_eq_inverse_field (X t) (Y t) (D.FInv.field t)
    (fun y ↦ (hX t y).differentiableAt) (hY t) (hXY t)
  intro y v
  rw [(hX t y).fderiv]
  exact D.inverse_left t y v

include hX hY hXY in
/-- The inverse flow is smooth at each time. -/
theorem inverseFlow_contDiff (t : Icc (0 : ℝ) D.T) : ContDiff ℝ ∞ (Y t) :=
  contDiff_of_fderiv_eq_comp (Y t) (D.FInv.field t) (hY t) (D.FInv.smooth t)
    (inverseFlow_fderiv D X Y hX hY hXY t)

/-- The Gevrey radius `1 + 18 C² R` of the inverse flow, for a deformation
with Gevrey constant `C` and radius `R`. -/
@[expose] def sourceInverseRadius (C R : ℝ) : ℝ := 1 + 18*C^2*R

/-- The inverse radius is the inverse-map radius for the adjugate constant
`9 C²`. -/
private lemma sourceInverseRadius_eq (C R : ℝ) :
    sourceInverseRadius C R = inverseMapRadius (9*C^2) R := by
  unfold sourceInverseRadius inverseMapRadius
  ring

/-- The inverse radius is positive. -/
lemma sourceInverseRadius_pos (C R : ℝ) (hR : 0 ≤ R) :
    0 < sourceInverseRadius C R := by cas

variable (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
  (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
  (hF : ∀ n t x,
    ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → EndSpace) x‖ ≤ C * majorant R 0 n)

include hX hY hXY hR hC hdet hF in
/-- The inverse flow has Gevrey bounds `9 C² ρ^n (n!)²` on its derivatives
of order `n+1`, with `ρ` the inverse radius. -/
theorem inverseFlow_gevrey (n : ℕ) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ (n+1) (Y t) x‖ ≤
      (9*C^2) * (sourceInverseRadius C R)^n * (n.factorial : ℝ)^2 := by
  rw [sourceInverseRadius_eq]
  apply norm_iteratedFDeriv_of_fderiv_eq_comp (Y t) (D.FInv.field t)
    (inverseFlow_contDiff D X Y hX hY hXY t) (D.FInv.smooth t)
    (inverseFlow_fderiv D X Y hX hY hXY t) (9*C^2) R (by positivity) hR
  intro j y
  simpa only [majorant, Nat.add_zero, mul_assoc] using
    coefficientInverse_bound D.F D.FInv.field hdet D.inverse_left R C hR hC hF j t y

include hX hY hXY hR hdet hF in
/-- Composing a Gevrey field with the inverse flow keeps its amplitude `A`
and only changes the radius, to `ρ (9C² S + 2)` with `ρ` the inverse radius. -/
theorem pullback_gevrey {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : Icc (0 : ℝ) D.T → ℝ^3 → V) (hg : ∀ t, ContDiff ℝ ∞ (g t))
    (A S : ℝ) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hgjet : ∀ n t x, ‖iteratedFDeriv ℝ n (g t) x‖ ≤ A * S ^ n * (n.factorial : ℝ) ^ 2)
    (n : ℕ) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (fun y ↦ g t (Y t y)) x‖ ≤
      A * (sourceInverseRadius C R * (9*C^2*S+2))^n * (n.factorial : ℝ)^2 := by
  have hC : 0 ≤ C := by
    have h := hF 0 t x
    rw [show majorant R 0 0 = 1 by simp [majorant], mul_one] at h
    exact (norm_nonneg _).trans h
  rw [sourceInverseRadius_eq]
  apply norm_iteratedFDeriv_comp_of_fderiv_eq_comp (Y t) (D.FInv.field t) (g t)
    (hY t) (D.FInv.smooth t) (hg t) (inverseFlow_fderiv D X Y hX hY hXY t)
    (9*C^2) R A S (by positivity) hR hA hS
  · intro j y
    simpa only [majorant, Nat.add_zero, mul_assoc] using
      coefficientInverse_bound D.F D.FInv.field hdet D.inverse_left R C hR hC hF j t y
  · exact fun j y ↦ hgjet j t y

end Euler.PacketInverseFlowGevrey
