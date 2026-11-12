/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Profile.Regularity
public import Euler.Transverse.Packets.Solution
public import Euler.Mean.Packets.CylinderFields

/-!
# One recursion step preserves regularity

From regularity witnesses below grade `p`, one recursion step produces path, time-derivative and
locality witnesses for the new profile, through the source mean inverse and a transverse solver.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.ProfileRegularity

open Set Euler.PacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Euler.TransversePacketProvider.Data U) (hT : M.T = D.T)
  (S : Euler.TransversePacketProvider.Solver P D)
  {O : Operators} (C : CoefficientData P M.T O)
  (hmean : O.meanSolve = Euler.MeanPacketProvider.meanSolve M)
  (hhigh : O.highSolve = S.highSolve)
  (hcorrector : O.curlCorrector = D.curlCorrector P)
  {p : ℕ} {a : ℕ → Profile}

/-- Regularity witnesses for the profile of one recursion step. -/
def step (hp : 2 ≤ p)
    (G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (a i)) :
    ProfileRegularity P M.T M.T_pos.le D.support (Euler.PacketProfileRecursion.step O p a) := by
  let F := prefixFields G
  let W := G (p-1) (by omega)
  let hm : Nonempty (Euler.MeanPacketProvider.Forcing M (meanForce O p a)) :=
    ⟨F.meanForcing M C (by omega) W.correctorDerivative W.corrector_time W.pressure⟩
  let hh : Nonempty (Euler.TransversePacketProvider.Forcing P D (highForce O p a)) :=
    ⟨F.highForcing M D hT C hp W.correctorDerivative W.corrector_time W.pressure hmean
      (prefixLocality G) W.pressure_zero⟩
  let GM := Classical.choice hm
  let A := S.solve (Classical.choice hh)
  have hA : O.highSolve (highForce O p a) = (A.vector, A.scalar) := by
    rw [hhigh, S.highSolve_of_admissible hh]
  refine {
    high := (A.vectorField.changeTime hT.symm).congr (fun _ _ _ ↦ by
      change (O.highSolve (highForce O p a)).1 _ = _; rw [hA])
    mean := (GM.vectorCylinderField P).congr (fun _ _ _ ↦ by
      change (O.meanSolve (meanForce O p a)).1 _ = _
      rw [hmean, Euler.MeanPacketProvider.meanSolve_of_admissible M _ hm])
    corrector := (A.correctorField.changeTime hT.symm).congr (fun _ _ _ ↦ by
      change O.curlCorrector (O.highSolve (highForce O p a)).1 _ = _; rw [hcorrector, hA])
    pressure := (A.scalarGradientField.changeTime hT.symm).congr (fun _ _ _ ↦ by
      change pressureGradient (O.highSolve (highForce O p a)).2 _ = _; rw [hA])
    highT := A.vectorDerivative
    meanT := GM.vectorDerivative
    correctorT := A.correctorDerivative
    highDerivative := A.vectorDerivativeField.changeTime hT.symm
    meanDerivative := GM.vectorDerivativeCylinderField P
    correctorDerivative := A.correctorDerivativeField.changeTime hT.symm
    high_time := A.vectorField.changeTime_derivative A.vectorDerivativeField hT.symm
      D.T_pos.le M.T_pos.le A.vectorField_time
    mean_time := GM.vectorCylinderField_time P
    corrector_time := A.correctorField.changeTime_derivative A.correctorDerivativeField hT.symm
      D.T_pos.le M.T_pos.le A.correctorField_time
    high_zero := ?_
    corrector_zero := ?_
    pressure_zero := ?_
    mean_angle := ?_ }
  · intro t x hx θ
    change (O.highSolve (highForce O p a)).1 (t, (x, θ)) = 0
    rw [hA]
    exact A.vector_zero_outside t x hx θ
  · intro t x hx θ
    change O.curlCorrector (O.highSolve (highForce O p a)).1 (t, (x, θ)) = 0
    rw [hcorrector, hA]
    exact A.corrector_zero_outside ⟨t, by rw [← hT]; exact t.property⟩ x hx θ
  · intro t x hx θ
    change pressureGradient (O.highSolve (highForce O p a)).2 (t, (x, θ)) = 0
    rw [hA]
    exact A.scalarGradient_zero_outside ⟨t, by rw [← hT]; exact t.property⟩ x hx θ
  · intro t x θ
    change (O.meanSolve (meanForce O p a)).1 (t, (x, θ)) =
        (O.meanSolve (meanForce O p a)).1 (t, (x, 0))
    rw [hmean, Euler.MeanPacketProvider.meanSolve_of_admissible M _ hm]
    exact GM.vector_angle_independent t x θ 0

end Euler.PacketCylinderField.ProfileRegularity
