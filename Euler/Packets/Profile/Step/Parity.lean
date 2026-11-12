/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Profile.Parity
public import Euler.Transverse.Packets.Solution
public import Euler.Packets.Profile.Regularity

/-!
# One recursion step preserves parity

If the coefficients are even, the transverse solver preserves the joint parity and the profiles
below grade `p` have the reflection parity, then so does the profile produced by one recursion
step.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.ProfileParity

open Set Euler.PacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) (hT : M.T = D.T)
  (S : Euler.TransversePacketProvider.Solver P D)
  {O : Operators} (C : CoefficientData P M.T O)
  (hmean : O.meanSolve = Euler.MeanPacketProvider.meanSolve M)
  (hhigh : O.highSolve = S.highSolve)
  (hcorrector : O.curlCorrector = D.curlCorrector P)
  (E : CoefficientEven M.T O) (eM : Euler.MeanPacketProvider.EvenData M)
  (hS : S.PreservesParity)
  {p : ℕ} {a : ℕ → Profile}

include hT C hmean hhigh hcorrector E eM hS in
/-- One recursion step preserves the profile parity. -/
theorem step (hp : 2 ≤ p)
    (G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (a i))
    (H : ∀ i, i < p → ProfileParity M.T (a i)) :
    ProfileParity M.T (Euler.PacketProfileRecursion.step O p a) := by
  let F := ProfileRegularity.prefixFields G
  let W := G (p-1) (by omega)
  have Hpre := prefixOdd H
  let hm : Nonempty (Euler.MeanPacketProvider.Forcing M (meanForce O p a)) :=
    ⟨F.meanForcing M C (by omega) W.correctorDerivative W.corrector_time W.pressure⟩
  let hh : Nonempty (Euler.TransversePacketProvider.Forcing P D (highForce O p a)) :=
    ⟨F.highForcing M D hT C hp W.correctorDerivative W.corrector_time W.pressure hmean
      (ProfileRegularity.prefixLocality G) W.pressure_zero⟩
  have hA : O.highSolve (highForce O p a) =
      ((S.solve (Classical.choice hh)).vector, (S.solve (Classical.choice hh)).scalar) := by
    rw [hhigh, S.highSolve_of_admissible hh]
  have hmOdd := F.meanForce_odd Hpre C E (by omega) M.T_pos W.correctorDerivative
    W.corrector_time W.pressure (H (p-1) (by omega)).pressure
  have hm0 (t : Icc (0 : ℝ) M.T) (x : ℝ^3) :
      meanForce O p a (t, (-x, 0)) = -meanForce O p a (t, (x, 0)) := by
    simpa only [neg_zero] using hmOdd t x 0
  have hA' := hS (Classical.choice hh)
    ((F.solvedHighForce_odd M Hpre C E eM hp W.correctorDerivative W.corrector_time
      W.pressure (H (p-1) (by omega)).pressure hmean).changeTime hT)
  refine { high := ?_, mean := ?_, corrector := ?_, highPressure := ?_, meanPressure := ?_ }
  · intro t x θ
    change (O.highSolve (highForce O p a)).1 (t, (-x, -θ)) =
      -(O.highSolve (highForce O p a)).1 (t, (x, θ))
    rw [hA]
    exact hA'.vector_odd ⟨t, by rw [← hT]; exact t.property⟩ x θ
  · intro t x θ
    change (O.meanSolve (meanForce O p a)).1 (t, (-x, -θ)) =
      -(O.meanSolve (meanForce O p a)).1 (t, (x, θ))
    rw [hmean]
    exact Euler.MeanPacketProvider.meanSolve_odd M eM _ hm hm0 t x θ
  · intro t x θ
    change O.curlCorrector (O.highSolve (highForce O p a)).1 (t, (-x, -θ)) =
      -O.curlCorrector (O.highSolve (highForce O p a)).1 (t, (x, θ))
    rw [hcorrector, hA]
    exact hA'.corrector_odd ⟨t, by rw [← hT]; exact t.property⟩ x θ
  · intro t x θ
    change (O.highSolve (highForce O p a)).2 (t, (-x, -θ)) =
      (O.highSolve (highForce O p a)).2 (t, (x, θ))
    rw [hA]
    exact hA'.scalar_even ⟨t, by rw [← hT]; exact t.property⟩ x θ
  · intro t x θ
    change (O.meanSolve (meanForce O p a)).2 (t, (-x, -θ)) =
      (O.meanSolve (meanForce O p a)).2 (t, (x, θ))
    rw [hmean]
    exact Euler.MeanPacketProvider.meanSolve_even M eM _ hm hm0 t x θ

end Euler.PacketCylinderField.ProfileParity
