/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Profile.Regularity
public import Euler.Packets.Profile.RecursiveBase
public import Euler.Transverse.Packets.Solution

/-!
# Regularity of the primary profile

The primary coefficient solves the forward equation (3.9) with zero forcing, and its pressure is
`π₁ = -2∂_θ^{-1}((m · MA₁)/D_m)` (§3.5). `ProfileRegularity.primary` packages a transverse
solution as a `ProfileRegularity` witness: smooth in the label and angle, supported in the packet
support, and with the slow curl correction attached. `ProfileRegularity.changeTime` moves such a
witness to an equal time horizon, and `homogeneousForcing` is the zero forcing of (3.9).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set MeasureTheory Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)]

/-- Transport a regularity witness along an equality of time horizons. -/
@[expose] def ProfileRegularity.changeTime {T' : ℝ} {hT : 0 ≤ T} {S : Set ℝ^3} {a : Profile}
    (G : ProfileRegularity P T hT S a) (h : T = T') (hT' : 0 ≤ T') :
    ProfileRegularity P T' hT' S a := by
  subst T'
  exact G

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Euler.TransversePacketProvider.Data U} {raw : VectorField}

/-- The primary profile `(A, 0, C_A, π, 0)` of a transverse solution is regular on the packet
support. -/
@[expose]
def ProfileRegularity.primary (A : Euler.TransversePacketProvider.Solution P D raw) (O : Operators)
    (hcorrector : O.curlCorrector = D.curlCorrector P) :
    ProfileRegularity P D.T D.T_pos.le D.support (primaryProfile O A.vector A.scalar) where
  high := A.vectorField
  mean := Field.zero P D.T
  corrector := A.correctorField.congr (fun _ _ _ ↦ by
    change O.curlCorrector A.vector _ = D.curlCorrector P A.vector _
    rw [hcorrector])
  pressure := A.scalarGradientField
  highT := A.vectorDerivative
  meanT := 0
  correctorT := A.correctorDerivative
  highDerivative := A.vectorDerivativeField
  meanDerivative := Field.zero P D.T
  correctorDerivative := A.correctorDerivativeField
  high_time := A.vectorField_time
  mean_time := Field.zero_time D.T_pos.le
  corrector_time := A.correctorField_time
  high_zero t x hx θ := A.vector_zero_outside t x hx θ
  corrector_zero t x hx θ := by
    change O.curlCorrector A.vector (t, (x, θ)) = 0
    rw [hcorrector]
    exact A.corrector_zero_outside t x hx θ
  pressure_zero t x hx θ := A.scalarGradient_zero_outside t x hx θ
  mean_angle _ _ _ := rfl

/-- Zero forcing, as a supported smooth cylinder path with zero angular integral. -/
@[expose] def homogeneousForcing (D : Euler.TransversePacketProvider.Data U) :
    Euler.TransversePacketProvider.Forcing P D (0 : VectorField) :=
  (Field.zero P D.T).transverseForcingOfRaw D (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ by simp)

end Euler.PacketCylinderField
