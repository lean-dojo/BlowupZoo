/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Transport.Flow.Lagrangian
public import Euler.Packets.Flow.ContinuousInverse
public import Euler.Correction.AllOrder.Drift.Pressure.Basic

/-!
# Physical potential of the pressure correction

The signed pressure correction of a packet is built on the lifted cylinder as a normalized graph
potential. Read through the inverse particle map `Y`, it becomes a scalar function on physical
space, `Budget.physicalPotential`. Its gradient is the inverse-transpose reconstruction
`κ·(F⁻¹)ᵀ p(graph)` used in the correction estimates (`Budget.physicalPotential_gradient`), so
the Hessian of the pressure increment in (3.14) is one derivative of that reconstruction
(`Budget.physicalPotential_hessian_norm`).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.AllOrderDriftCorrection

open Set Euler.AllOrderCorrectionData Euler.GraphPressurePotential Euler.PacketInverseFlowGevrey
open scoped ContDiff Gradient

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) (P : ℝ) [Fact (0 < P)]
  {A : Data P D.T} (B : Budget P D.T_pos A)

/-- The pressure-correction potential in physical coordinates: the normalized graph potential
composed with the inverse particle map `Y t`. -/
def Budget.physicalPotential (k : ℝ) (Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
    (t : Icc (0 : ℝ) D.T) : ℝ^3 → ℝ :=
  B.normalizedGraphPotential P k t ∘ Y t

variable (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
  (hXY : ∀ t x, X t (Y t x) = x)
  (hY : Continuous (Function.uncurry Y))

include hX hXY hY in
/-- The physical correction potential is smooth when `kκ = 1`. -/
theorem Budget.physicalPotential_smooth (k : ℝ) (hk : k * A.κ = 1)
    (t : Icc (0 : ℝ) D.T) :
    ContDiff ℝ ∞ (B.physicalPotential D P k Y t) :=
  (B.normalizedGraphPotential_smooth P k hk t).comp
    (continuousInverse_contDiff D X Y hX hXY hY t)

include hX hXY hY in
/-- The gradient of the physical correction potential is `κ·(F⁻¹)ᵀ` applied to the point pressure on
the phase graph. -/
theorem Budget.physicalPotential_gradient (k : ℝ) (hk : k * A.κ = 1)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ∇ (B.physicalPotential D P k Y t) x =
      A.κ • (D.FInv.field t (Y t x)).adjoint
        (B.pointPressure P t (cylinderGraph P k A.direction (Y t x))) := by
  rw [Budget.physicalPotential, Euler.Lagrangian.gradient_pullback _ _ _ _
    (continuousInverse_hasFDerivAt D X Y hX hXY hY t x)
    ((B.normalizedGraphPotential_smooth P k hk t).differentiable (by simp) (Y t x)),
    B.normalizedGraphPotential_gradient P k hk t (Y t x), map_smul]

include hX hXY hY in
/-- All derivatives of the gradient agree with those of the inverse-transpose reconstruction. -/
private theorem Budget.physicalPotential_gradient_jet (k : ℝ) (hk : k * A.κ = 1)
    (n : ℕ) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    iteratedFDeriv ℝ n (∇ (B.physicalPotential D P k Y t)) x =
      iteratedFDeriv ℝ n (fun y ↦ A.κ • (D.FInv.field t (Y t y)).adjoint
        (B.pointPressure P t (cylinderGraph P k A.direction (Y t y)))) x := by
  congr 2
  funext y
  exact B.physicalPotential_gradient D P X Y hX hXY hY k hk t y

include hX hXY hY in
/-- The Hessian norm of the physical correction potential is the norm of the first derivative of the
inverse-transpose reconstruction. -/
theorem Budget.physicalPotential_hessian_norm (k : ℝ) (hk : k * A.κ = 1)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖fderiv ℝ (∇ (B.physicalPotential D P k Y t)) x‖ =
      ‖iteratedFDeriv ℝ 1 (fun y ↦ A.κ • (D.FInv.field t (Y t y)).adjoint
        (B.pointPressure P t (cylinderGraph P k A.direction (Y t y)))) x‖ := by
  rw [← norm_iteratedFDeriv_one,
    B.physicalPotential_gradient_jet D P X Y hX hXY hY k hk 1 t x]

end Euler.AllOrderDriftCorrection
