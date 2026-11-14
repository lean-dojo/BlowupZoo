/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base.Geometry.PhaseGeometry
import NavierStokes.Waves.Bounds.Linear

/-!
# The primary material-phase defect

The large axial term in the phase is cancelled by its material derivative
before estimating any jets. Only the slow coordinate map and slot
coordinate require polynomial bounds; the angular coordinate and the
unstripped phase itself need no such bound. The phases are those of
Section 7.1 in the paper, and the defect enters the remainder (9.2) in the
proof of Proposition 9.1.

## Main definitions

* `expression`: the algebraic expression after material cancellation.

## Main results

* `differentiableAt_phase`: differentiability of the model phase.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 7.1, Step 1: the phase transport defect `E_ik` of equation (7.9).
-/

open NavierStokes.PhaseCalculus (Slot Slow)

noncomputable section

namespace NavierStokes.PrimaryMaterialDefect

open Set WeightedClasses LinearWaveBounds
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The model phase is differentiable at a slot whenever its two slow profiles are. -/
theorem differentiableAt_phase (ε p pz x0 : ℝ) (F G : Slow → ℝ) (q : Slot)
    (hF : DifferentiableAt ℝ F q.1) (hG : DifferentiableAt ℝ G q.1) :
    DifferentiableAt ℝ (PhaseCalculus.phase ε p pz x0 F G) q := by
  have hi : DifferentiableAt ℝ (fun z : Slot ↦ z) q := differentiableAt_id
  have hFl := hF.comp q hi.fst
  have hGl := hG.comp q hi.fst
  exact (((hi.snd.fst.const_mul p).add (hi.fst.snd.fst.const_mul (pz / ε))).add
    (hi.fst.fst.const_mul x0)).sub
      (hi.snd.snd.mul ((hFl.const_mul p).add (hGl.const_mul pz)))

/-- The algebraic expression after exact material cancellation. -/
noncomputable def expression (ε p pz x0 v b G FR GR FT GT FZ GZ : ℝ) : ℝ :=
  b * x0 - v * (b * (p * FR + pz * GR) - ε * (p * FT + pz * GT) +
    ε * G * (p * FZ + pz * GZ))

end NavierStokes.PrimaryMaterialDefect
