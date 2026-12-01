/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cutoffs.Spatial
public import Euler.Packets.Forward.Initialized.Equations.ResidualEquation
import Euler.Packets.Forward.Initialized.Correction.Data
import Euler.Analysis.Energy.Coordinates.GraphPullback
public import Euler.Packets.Exact.ShearError
public import Euler.Packets.Exact.PressureError
public import Euler.Packets.Forward.Initialized.Pressure

/-!
# Exact fields of the zero-history packet

A correction budget for the zero-history source data gives an exact corrected lifted packet. The
physical velocity of the exact packet is the finite velocity plus the correction, and its pressure
is the graph potential, so its Hessian splits in the same way.

## Main definitions

* `Euler.PacketTerminalDatum.forwardInitializedExactPhysicalVelocity`,
  `Euler.PacketTerminalDatum.forwardInitializedExactPhysicalPressure`: its physical velocity and
  pressure along an inverse flow `Y`.

## Main results

* `Euler.PacketTerminalDatum.forwardInitializedExactPhysicalVelocity_eq`: the physical velocity
  is the finite velocity plus the correction.
* `Euler.PacketTerminalDatum.forwardInitializedExactPhysicalPressure_hessian`: the Hessian of the
  pressure is that of the finite pressure plus that of the correction potential.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 9 to 13.
-/

public section

section

/-! The velocity and pressure of the exact zero-history packet are the finite ones plus the
correction. The pressure is the graph potential, which also identifies its Hessian. -/

noncomputable section

namespace Euler.PacketTerminalDatum

open Set InnerProductSpace ContinuousLinearMap Euler.SpatialCutoffs Euler.TransversePacketProvider
  Euler.PacketCylinderField Euler.GraphPressurePotential Euler.AllOrderDriftCorrection
open scoped ContDiff Gradient

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T)
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)
  (Cagree : SourceCoefficientAgreement M D) (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
  (Q : Budget period D.T_pos
    (forwardInitializedCorrectionData M D hTime δ hδ ξ hs α Cagree N hN k hk))

/-- The physical velocity of the exact packet along the inverse flow `Y`. -/
@[expose] def forwardInitializedExactPhysicalVelocity (t : Icc (0 : ℝ) D.T) (Y : ℝ^3 → ℝ^3)
    (x : ℝ^3) : ℝ^3 :=
  sourceExactPhysicalVelocity M hTime _ _ Cagree N hN k hk Q t Y x

/-- The physical velocity of the exact packet is the finite velocity at the lifted point plus the
correction. -/
theorem forwardInitializedExactPhysicalVelocity_eq (t : Icc (0 : ℝ) D.T) (Y : ℝ^3 → ℝ^3)
    (x : ℝ^3) :
    forwardInitializedExactPhysicalVelocity M D hTime δ hδ ξ hs α Cagree N hN k hk Q t Y x =
      forwardInitializedVelocity M D δ hδ ξ hs α N k⁻¹
        (t, (Y x, k*inner ℝ D.m₀ (Y x))) +
      k⁻¹ • D.F.field t (Y x) (Q.pointField period t (cylinderGraph period k D.m₀ (Y x))) :=
  sourceExactPhysicalVelocity_eq M hTime _ _ Cagree N hN k hk Q t Y x

/-- The physical pressure, the graph potential along `Y`. -/
@[expose]
def forwardInitializedExactPhysicalPressure (t : Icc (0 : ℝ) D.T) (Y : ℝ^3 → ℝ^3) : ℝ^3 → ℝ :=
  sourceExactPhysicalPressure M hTime _ _ Cagree N hN k hk Q t Y

variable (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
  (hXY : ∀ t x, X t (Y t x) = x) (hY : Continuous (Function.uncurry Y))

include hX hXY hY in
/-- The Hessian of the physical pressure. -/
theorem forwardInitializedExactPhysicalPressure_hessian
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    fderiv ℝ (∇ (forwardInitializedExactPhysicalPressure M D hTime δ hδ ξ hs α
      Cagree N hN k hk Q t (Y t))) x =
      fderiv ℝ (∇ (fun y ↦ forwardInitializedPressure M D δ hδ ξ hs α N k⁻¹
        (t, (Y t y, k*⟪D.m₀, Y t y⟫_ℝ)))) x +
      fderiv ℝ (∇ (Q.physicalPotential D period k Y t)) x :=
  sourceExactPhysicalPressure_hessian M hTime _ _ Cagree N hN k hk Q X Y hX hXY hY t x

end Euler.PacketTerminalDatum

end

end
