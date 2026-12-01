/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.Sobolev.Algebra.Scaling
import Euler.Transverse.Packets.Parity

public import Euler.Transverse.Packets.Forward.GradeBounds

/-!
# Forced grades of the direct-forward branch

Every forced forward grade starts from zero, so the zero-initial forward solver has the five-field
grade budget at the common radius.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 9 to 13.
-/

public section

noncomputable section

namespace Euler.TransversePacketForward.Budget

open Set Euler.TransversePacketProvider Euler.PacketCylinderField Euler.ParameterWordGevrey
  Euler.Gevrey Euler.LpCylinderTranslation Euler.CylinderSobolev Euler.PacketShiftArithmetic

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (L : Budget D (Fin 4) 6)
  (N : Euler.TransversePacketJoin.NormalBudget D 6 L.R)

/-- The zero-initial forward solver has the grade budget. -/
theorem forward_gradeBudget (W : GradeGuards (P := P) L N 1) :
    (Solver.forward (InitialData.zero P D)).GradeBudget L.g L.positive L.R := by
  intro raw G F c hc p hp hforce
  have hf : (G.forcingField.normalized D.T_pos.le L.g L.positive).WordBound
      6 L.R (c*1) (highForceShift p) :=
    (hforce.unscale_profile D.T_pos.le L.g L.positive c hc).transfer _
  have hi (n : ℕ) : block standardDirection 6
      (fun a ↦ translate P a ((InitialData.zero P D).value : CylinderL2 P U)) n 0 ≤
        (c*1)*majorant L.R (highForceShift p) n := by
    simpa only [InitialData.zero, Submodule.coe_zero, map_zero, block_zero_function, mul_one] using
      mul_nonneg hc.le (majorant_nonneg L.R (zero_le_one.trans L.radius_one) (highForceShift p) n)
  exact L.grade_fields N 1 W G (InitialData.zero P D) c hc (highForceShift p) (highShift p)
    (by simp only [highForceShift, highShift]; omega) hf hi

end Euler.TransversePacketForward.Budget
