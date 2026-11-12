/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Cycle.State.Reindex
import NavierStokes.Torus.Harmonics.Interaction.WaveInteraction

/-!
# Harmonic divergence under a change of product association

The particular solver of Proposition 7.2 works in coordinates whose product
factors are associated differently from those of the correction state. We
pull a complex single-mode field back along the corresponding cylinder
isometry and show that its cylindrical divergence is preserved, including the
transported radial and axial directions. So the divergence-free condition of
the harmonic needs no new premise in the solver coordinates.
-/

noncomputable section

namespace NavierStokes.ModeSolenoidalReindex

open HarmonicCalculus WeightedClasses

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The single mode of a reindexed block is the pullback of the original mode. -/
private theorem singleMode_pull (e : D ≃ₗᵢ[ℝ] E) (b : CorrectionState.HarmonicBlock E)
    (j : ℤ) (n : ℕ) :
    HarmonicWaveInteraction.singleMode (StateReindex.block e b) j n =
      fun x ↦ HarmonicWaveInteraction.singleMode b j n (StateReindex.cylinder e x) := by
  funext x i
  simp only [HarmonicWaveInteraction.singleMode, HarmonicResidual.vectorField,
    HarmonicFields.field, HarmonicFields.evaluate_single,
    HarmonicWaveInteraction.amplitude, HarmonicMeanInteraction.blockAmplitude,
    StateReindex.block, StateReindex.realCoefficients_pull,
    StateReindex.coefficients_apply, StateReindex.cylinder_apply]

/-- Lifting a direction field commutes with reindexing. -/
private theorem liftDirection_pull (e : D ≃ₗᵢ[ℝ] E) (V : E → E) :
    HarmonicResidual.liftDirection (StateReindex.vector e V) =
      StateReindex.vector (StateReindex.cylinder e) (HarmonicResidual.liftDirection V) := by rfl

/-- The angular direction is invariant under reindexing. -/
private theorem angularDirection_pull (e : D ≃ₗᵢ[ℝ] E) :
    StateReindex.vector (StateReindex.cylinder e)
      (HarmonicResidual.angularDirection (D := E)) = HarmonicResidual.angularDirection := by
  funext x
  change (e.symm 0, (1 : ℝ)) = (0, 1)
  rw [map_zero]

/-- The cylindrical divergence commutes with pullback along an isometry. -/
private theorem cylindricalDivergence_pull (e : D ≃ₗᵢ[ℝ] E) (R : E → ℝ)
    (Vr Vθ Vz : E → E) (a : E → ComplexVector) (x : D) :
    cylindricalDivergence (fun y ↦ R (e y)) (StateReindex.vector e Vr)
      (StateReindex.vector e Vθ) (StateReindex.vector e Vz) (fun y ↦ a (e y)) x =
      cylindricalDivergence R Vr Vθ Vz a (e x) := by
  simp only [cylindricalDivergence, StateReindex.along_pull_component]

/-- The divergence of a reindexed single mode is the divergence of the original at the image point.
-/
private theorem singleMode_divergence_pull (e : D ≃ₗᵢ[ℝ] E)
    (c : CorrectionState.Context E) (b : CorrectionState.HarmonicBlock E)
    (j : ℤ) (n : ℕ) (p : D × ℝ) :
    cylindricalDivergence (fun q ↦ (StateReindex.context e c).operators.radius q.1)
      (HarmonicResidual.liftDirection
        (HarmonicResidual.contextFrame (StateReindex.context e c) n).radial)
      HarmonicResidual.angularDirection
      (HarmonicResidual.liftDirection
        (HarmonicResidual.contextFrame (StateReindex.context e c) n).axial)
      (HarmonicWaveInteraction.singleMode (StateReindex.block e b) j n) p =
    cylindricalDivergence (fun q ↦ c.operators.radius q.1)
      (HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).radial)
      HarmonicResidual.angularDirection
      (HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).axial)
      (HarmonicWaveInteraction.singleMode b j n) (StateReindex.cylinder e p) := by
  rw [StateReindex.contextFrame_pull, singleMode_pull]
  change cylindricalDivergence (fun q ↦ c.operators.radius (e q.1))
    (HarmonicResidual.liftDirection
        (StateReindex.vector e (HarmonicResidual.contextFrame c n).radial))
    HarmonicResidual.angularDirection
    (HarmonicResidual.liftDirection
        (StateReindex.vector e (HarmonicResidual.contextFrame c n).axial))
    (fun q ↦ HarmonicWaveInteraction.singleMode b j n (StateReindex.cylinder e q)) p = _
  rw [liftDirection_pull, liftDirection_pull, ← angularDirection_pull e]
  exact cylindricalDivergence_pull (StateReindex.cylinder e)
    (fun q : E × ℝ ↦ c.operators.radius q.1)
    (HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).radial)
    HarmonicResidual.angularDirection
    (HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).axial)
    (HarmonicWaveInteraction.singleMode b j n) p

/-- Reindexing preserves the divergence-free condition of a harmonic block. -/
theorem modeSolenoidal_pull (e : D ≃ₗᵢ[ℝ] E) {s : StripData E}
    {c : CorrectionState.Context E} {b : CorrectionState.HarmonicBlock E}
    (hb : HarmonicWaveInteraction.ModeSolenoidal s c b) :
    HarmonicWaveInteraction.ModeSolenoidal (ParticularWaveBounds.reindexStrip e s)
      (StateReindex.context e c) (StateReindex.block e b) := by
  intro j hj n p hp
  rw [singleMode_divergence_pull]
  exact hb j hj n (StateReindex.cylinder e p) hp

end NavierStokes.ModeSolenoidalReindex
