/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Cover.Descent.SliceRepresentatives

public import Euler.Packets.Primary.Construction.Factorization
import Euler.Transverse.Packets.Primary.Homogeneity
import Euler.Packets.Cylinder.Field.Algebra.Basic

/-!
# Amplitude scaling of the primary

The history problem is linear, so multiplying the terminal datum by `a` multiplies the primary by
`a` (§4.2). Placing the amplitude `α` in the terminal datum therefore produces the physical
primary wave `(α/k) χ₁ v f_δ(k m₀ · y)` exactly. The linearity is proved for the terminal datum,
the initial data and the primary velocity (`vector_terminal_smul`).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 6.
-/

public section

noncomputable section

namespace Euler.PacketTerminalDatum

open Set MeasureTheory Euler.TransversePacketProvider Euler.SpatialCutoffs

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

omit [CompleteSpace U] in
/-- The terminal datum is linear in the endpoint `ξ`. -/
private theorem terminal_smul (δ : ℝ) (hδ : 0 < δ) (ξ : U) (a : ℝ) :
    terminal δ hδ (a • ξ) = a • terminal δ hδ ξ := by
  apply Lp.ext
  filter_upwards [terminal_ae δ hδ (a • ξ),
    Lp.coeFn_smul a (terminal δ hδ ξ), terminal_ae δ hδ ξ] with x hz hs hy
  rw [hz, hs, Pi.smul_apply, hy]
  simp only [field, smul_smul]
  congr 1
  ring

/-- The initial data are linear in the endpoint `ξ`. -/
private theorem initialData_value_smul (D : Data U) (δ : ℝ) (hδ : 0 < δ) (ξ : U)
    (hs : tsupport innerCutoff ⊆ D.support) (a : ℝ) :
    (initialData D δ hδ (a • ξ) hs).value = a • (initialData D δ hδ ξ hs).value := by
  apply Subtype.ext
  exact terminal_smul δ hδ ξ a

end Euler.PacketTerminalDatum

namespace Euler.PacketPrimaryShear

open Set InnerProductSpace ContinuousLinearMap Euler.CylinderSmoothOrbit Euler.PacketCylinderField
  Euler.TransversePacketProvider Euler.PacketTerminalDatum Euler.TransversePacketPrimary
  Euler.SpatialCutoffs
open scoped ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support)

/-- The primary is linear in the endpoint `ξ`. -/
theorem vector_terminal_smul (a : ℝ) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    vector τ hτ hτT B (initialData D δ hδ (a • ξ) hs) (t, (x, θ)) =
      a • vector τ hτ hτT B (initialData D δ hδ ξ hs) (t, (x, θ)) := by
  let G := vectorField τ hτ hτT B (initialData D δ hδ ξ hs)
  let H := vectorField τ hτ hτT B (initialData D δ hδ (a • ξ) hs)
  have hp : H.path = (G.smul a).path :=
    velocityPath_eq_smul τ hτ hτT B _ _ a (initialData_value_smul D δ hδ ξ hs a)
  have he := congrFun (pointField_eq_of_slice_eq period H.path (G.smul a).path
    H.orbit (G.smul a).orbit t t (congrArg (fun p ↦ p t) hp)) (x, (θ : AddCircle period))
  exact (H.raw_eq t x θ).trans (he.trans ((G.smul a).raw_eq t x θ).symm)

end Euler.PacketPrimaryShear
