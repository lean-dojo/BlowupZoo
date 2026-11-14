/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Source.Fields.Regularity.Basic
public import Euler.Packets.Source.Fields.Equations
import Euler.Packets.Residual.Recursive

/-!
# Residual tail of the source packet

The truncated expansion (3.34) cancels every grade of the momentum residual up to `N`, leaving the
tail that §3.5 bounds by (3.45). The generic tail identity applies to the source recursion. The
regularity, tangency and jet equations it requires come from the source solves in the neighbouring
files. The residual is then the sum of `κⁿ` times the recursive grade over `N+1 ≤ n < 2N+3`.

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

open Set Finset Euler.PacketPointJets Euler.PacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Euler.TransversePacketProvider.Data U} (hT : M.T = D.T)
  (S : Euler.TransversePacketProvider.Solver P D)
  (A : Euler.TransversePacketProvider.Solution P D 0)

include hT in
/-- For `N ≥ 1` and `κ ≠ 0`, the momentum residual of the assembled source packet equals its
uncancelled tail `∑_{n=N+1}^{2N+2} κⁿ · recursiveGrade n`. -/
theorem source_residual_tail (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (κ : ℝ) (hκ : κ ≠ 0)
    (t : Icc (0 : ℝ) M.T) (x : ℝ^3) (θ : ℝ) :
    slicedMomentumResidual (Icc (0 : ℝ) M.T) κ
        ((sourceOperators M S).inverseFrame (t, (x, θ)))
        ((sourceOperators M S).strain (t, (x, θ)))
        ((sourceOperators M S).normal (t, (x, θ)))
        (fieldSum (N+1) κ (assembledVelocity N (sourceProfiles M S A)))
        (fieldSum (N+1) κ (assembledPressure N (sourceProfiles M S A))) (t, (x, θ)) =
      ∑ n ∈ Ico (N+1) (2*N+3), κ^n •
        recursiveGrade (sourceOperators M S) N (sourceProfiles M S A) (t, (x, θ)) n := by
  apply recursive_residual_tail (sourceOperators M S)
    A.vector A.scalar N hN κ hκ (t, (x, θ))
  · intro p
    exact source_high_slice M hT S A p t x θ
  · intro p
    exact source_mean_slice M hT S A p t x θ
  · intro p
    exact source_corrector_slice M hT S A p t x θ
  · intro p
    exact (source_meanPressure_smooth M hT S A p t).differentiable (by simp) (x, θ)
  · intro p
    exact (source_highPressure_smooth M hT S A p t).differentiable (by simp) (x, θ)
  · intro p _
    change (pressureJet (sourceProfiles M S A p).meanPressure (t, (x, θ))).2
      angleDirection • ((sourceOperators M S).normal (t, (x, θ))) = (0 : ℝ^3)
    rw [source_meanPressure_angle M hT S A p t x θ, zero_smul]
  · exact A.vector_tangent ⟨t, by rw [← hT]; exact t.property⟩ x θ
  · exact source_solution_equation M hT A t x θ
  · intro p _ _
    exact source_high_tangent M hT S A p t x θ
  · intro p hp _
    exact source_mean_equation M hT S A Ag p hp t x θ
  · intro p hp _
    exact source_high_equation M hT S A p hp t x θ

end Euler.PacketCylinderField
