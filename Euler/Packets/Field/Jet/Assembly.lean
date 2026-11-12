/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Field.Bounds.PointJets
public import Euler.Packets.Grades.Finite.Assembly

/-!
# Packet sums of the graded assembly

The packet expansion of §3 interleaves the profile terms `uᵢ` with the divergence correctors
`cᵢ`. When both families vanish at degree zero, the field sum of the assembled family through
degree `N + 1` is `∑ (κ^(i+1) uᵢ₊₁ + κ^(i+2) cᵢ₊₁)` over `i < N`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 9 to 13.
-/

public section

noncomputable section

namespace Euler.PacketPointJets

open Euler.FiniteGrades Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The extra degree `N + 1` holds only the final corrector `c_N`, the last `C_{p-1}` of (3.33). -/
theorem fieldSum_assemble_from_one (N : ℕ) (κ : ℝ) (u c : ℕ → Domain → E)
    (hu : u 0 = 0) (hc : c 0 = 0) (z : Domain) :
    fieldSum (N+1) κ (assemble N u c) z =
      ∑ i ∈ range N, (κ^(i+1) • u (i+1) z+κ^(i+2) • c (i+1) z) := by
  have h := congrArg (fun f : Domain → E ↦ f z)
    (evaluate_assemble_from_one N κ u c hu hc)
  simpa only [fieldSum, evaluate, Finset.sum_apply, Pi.smul_apply, Pi.add_apply] using h

end Euler.PacketPointJets
