/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Mean.Packets.Forcing.OrbitForcing

/-!
# The mean pressure gradient as forcing

The gradient of the normalized scalar pressure `q̄` is `Fᵀ` applied to the pressure force, hence
an admissible smooth L² field.

## Main definitions

* `scalarGradient`: the spatial gradient of the provider pressure.
* `scalarGradientForcing`: the pressure gradient as admissible forcing.

## Main results

* `scalarGradient_eq`: the gradient is `Fᵀ` applied to the pressure force.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.3 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 8 and 9.
-/

public section

noncomputable section

namespace Euler.MeanPacketProvider.Forcing

open Set Euler.MeanScalarPressure Euler.PacketProfileRecursion
open scoped Gradient

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

/-- The spatial gradient of the provider pressure, as a raw cylinder field. -/
@[expose] def scalarGradient : VectorField := fun z ↦
  ∇ (fun x ↦ G.scalar (z.1,(x,z.2.2))) z.2.1

/-- The pressure gradient is `Fᵀ` applied to the pressure force. -/
theorem scalarGradient_eq (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    G.scalarGradient (t,(x,θ)) = (D.F.field t x).adjoint (G.pressureForce (t,(x,θ))) := by
  have h := (pressureScalar_spec D.T D.T_pos.le D.F D.F₁ D.opInv G.solution
    D.frameLower D.frameLower_pos D.frame_lower G.path G.pressureForcePath_orbit t).2.2 x
  simpa only [scalarGradient, scalar, pressureForce, Data.clamp_coe] using h

/-- The pressure gradient `∇q̄` is admissible forcing. -/
def scalarGradientForcing : Forcing D G.scalarGradient := by
  let A :=
      SmoothTimeField.map (Euler.TransverseGramInverse.realAdjoint (U := ℝ^3) (E := ℝ^3)) D.F
  have hAdj (M : ℝ^3 →L[ℝ] ℝ^3) :
      Euler.TransverseGramInverse.realAdjoint M = M.adjoint := rfl
  apply (G.pressureForceForcing.multiply A).congr
  intro t x θ
  simpa only [A, SmoothTimeField.map_apply, Data.clamp_coe,
    hAdj] using G.scalarGradient_eq t x θ

end Euler.MeanPacketProvider.Forcing
