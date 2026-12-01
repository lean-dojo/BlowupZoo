/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Transverse.Packets.Parity

public import Euler.Transverse.Packets.Solution
public import Euler.Packets.Profile.Parity

/-!
# Operators and coefficient data of the source packet

The profile recursion of §3.5 is stated for an abstract family of operators: the inverse frame, the
strain, the normal, the mean inverse (3.21), the transverse inverse (3.29) and the curl corrector.
The source packet data and a transverse solver, either the forward one or the one joined to a
history, give an instance of that family. `F⁻¹`, `M` and the normal are smooth coefficients on the
mean packet's time interval.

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

open Set Euler.PacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Euler.TransversePacketProvider.Data U} (S : Euler.TransversePacketProvider.Solver P D)

/-- The operator family of the source packet: the inverse frame, strain and normal of the transverse
data, the mean inverse (3.21), the transverse inverse `S` of (3.29) and the curl corrector. -/
@[expose] def sourceOperators : Operators where
  interval := Icc (0 : ℝ) M.T
  period := P
  inverseFrame z := D.FInv.field (D.clamp z.1) z.2.1
  strain := D.strain
  normal := D.normalField
  meanSolve := Euler.MeanPacketProvider.meanSolve M
  highSolve := S.highSolve
  curlCorrector := D.curlCorrector P

/-- The coefficient data of `sourceOperators`, moved to the mean packet's interval by `hT`. No
regularity of a solved field or of an abstract operator is an input. -/
@[expose]
def sourceCoefficientData (hT : M.T = D.T) : CoefficientData P M.T (sourceOperators M S) where
  period_eq := rfl
  interval_eq := rfl
  inverse := (show Coefficient D.T (fun z ↦ D.FInv.field (D.clamp z.1) z.2.1) from {
    path := D.FInv.field
    orbit := D.FInv.translation_contDiff
    raw_eq := fun t _ _ ↦ by rw [Euler.TransversePacketProvider.Data.clamp_coe]
  }).changeTime hT.symm
  strain := (show Coefficient D.T D.strain from {
    path := D.M.field
    orbit := D.M.translation_contDiff
    raw_eq := fun t _ _ ↦ by
      simp only [Euler.TransversePacketProvider.Data.strain,
        Euler.TransversePacketProvider.Data.clamp_coe]
  }).changeTime hT.symm
  normal := (show Coefficient D.T D.normalField from {
    path := D.normal.field
    orbit := D.normal.translation_contDiff
    raw_eq := fun t _ _ ↦ by
      simp only [Euler.TransversePacketProvider.Data.normalField,
        Euler.TransversePacketProvider.Data.clamp_coe]
  }).changeTime hT.symm

/-- Even deformation data give even coefficients for the source operators. -/
theorem coefficientEven_sourceOperators (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (hM : ∀ t x, D.M.field t (-x) = D.M.field t x) :
    CoefficientEven M.T (sourceOperators M S) where
  inverse t x _ := D.inverse_even hF (D.clamp t) x
  strain t x _ := hM (D.clamp t) x
  normal t x _ := D.normal_even hF (D.clamp t) x

end Euler.PacketCylinderField
