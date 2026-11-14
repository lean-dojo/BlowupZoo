/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Primary.Bounds.GradeBounds
public import Euler.Transverse.Packets.Primary.Radius

/-!
# The grade radius

Each primary grade imposes finitely many fixed lower bounds on the external radius, and
`gradeRadius` is the least radius that meets them. Enlarging the radius keeps the time profile
and every source cost, including the terminal amplitude before its scalar multiplier.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 9 to 13.
-/

public section

section

noncomputable section

namespace Euler.TransversePacketPrimary.Budget

open Euler.TransversePacketProvider

variable {P : ℝ}
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {L : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6}
  (H : Budget L) (N : Euler.TransversePacketJoin.NormalBudget D 6 L.R)
  (C : ℝ)

/-- The least radius allowed by the grade guards. -/
@[expose] def gradeRadius : ℝ :=
  max L.R (max (H.commonCost*C) (max (H.correctorAmplitude (P := P) N*C)
    (max (H.correctorTimeAmplitude (P := P) N*C) (3*H.pressureAmplitude (P := P) N*C))))

/-- The grade radius dominates each of its lower bounds. -/
private theorem gradeRadius_bounds :
    L.R ≤ H.gradeRadius (P := P) N C ∧
    H.commonCost*C ≤ H.gradeRadius (P := P) N C ∧
    H.correctorAmplitude (P := P) N*C ≤ H.gradeRadius (P := P) N C ∧
    H.correctorTimeAmplitude (P := P) N*C ≤ H.gradeRadius (P := P) N C ∧
    3*H.pressureAmplitude (P := P) N*C ≤ H.gradeRadius (P := P) N C := by
  unfold gradeRadius
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))⟩

/-- Every radius above the grade radius satisfies the grade guards. -/
theorem gradeRadius_guards (hC : 0 ≤ C) (R' : ℝ)
    (hR : H.gradeRadius (P := P) N C ≤ R') :
    ∃ h : L.R ≤ R', GradeGuards (P := P) (H.enlargeRadius R' h)
      (N.enlargeRadius R' h) C := by
  have hb := H.gradeRadius_bounds (P := P) N C
  refine ⟨hb.1.trans hR, ?_⟩
  exact ⟨hC, hb.2.1.trans hR, hb.2.2.1.trans hR,
    hb.2.2.2.1.trans hR, hb.2.2.2.2.trans hR⟩

end Euler.TransversePacketPrimary.Budget

end

end
