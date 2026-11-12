/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Uniform.BlockBounds
import NavierStokes.Iteration.Uniform.HarmonicInteraction

/-!
# Exact transport of mean bounds and residual coefficient classes

Section 8.7 of the paper recomputes each correction in a new chart. Pullback along a linear isometry
`e : D ≃ₗᵢ[ℝ] E`, using the state and context construction from `StateReindex`, leaves every
derivative norm and every scalar majorant unchanged, so this recomputation needs no new constants.
Uniform constants are chosen before the label both before and after reassociation.

## Main results

* `strip_roundtrip`: reindexing a strip along `e.symm` and then along `e` is the identity.
* `uniformClass_return`: a returned uniform class keeps its constants.
* `residualBlock_uniform_pull`: the residual blocks move to the new chart with their context.
-/

noncomputable section

namespace NavierStokes.MeanBoundsReindex

open Set Function Filter WeightedClasses LabelSumBounds
open scoped ContDiff Topology

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reindexing a strip along `e.symm` and then along `e` returns the original strip. -/
theorem strip_roundtrip (e : D ≃ₗᵢ[ℝ] E) (s : StripData D) :
    ParticularWaveBounds.reindexStrip e (ParticularWaveBounds.reindexStrip e.symm s) = s := by
  cases s
  simp only [ParticularWaveBounds.reindexStrip, preimage_preimage, e.symm_apply_apply]
  rfl

/-! ## Returning solver classes to the original chart -/

/-- Returning a uniform class retains the same constants chosen before
both the label and the band. -/
theorem uniformClass_return {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : D ≃ₗᵢ[ℝ] E) {s : StripData D} {w : ι → ℕ → D → ℝ} {α : ℝ}
    {f : ι → ℕ → E → F}
    (hf : UniformClass (ParticularWaveBounds.reindexStrip e.symm s)
      (fun l n y ↦ w l n (e.symm y)) α f) :
    UniformClass s w α (fun l n x ↦ f l n (e x)) := by
  have hh := UniformBlockBounds.uniform_reindex e hf
  simpa only [strip_roundtrip, e.symm_apply_apply] using hh

/-! ## Uniform classes of the harmonic residual -/

/-- Uniform harmonic velocity bounds pull back along a linear isometry `e`, with the
harmonic blocks reindexed by `e` and the same decay exponent `α`. -/
private theorem uniformVelocity_pull {ι : Type*} (e : D ≃ₗᵢ[ℝ] E) {s : StripData E}
    {P : ι → ℕ → E → ℝ} {α : ℝ} {b : ι → CorrectionState.HarmonicBlock E}
    (hb : UniformHarmonicInteraction.UniformVelocity s P α b) :
    UniformHarmonicInteraction.UniformVelocity (ParticularWaveBounds.reindexStrip e s)
      (fun l n x ↦ P l n (e x)) α (fun l ↦ StateReindex.block e (b l)) := by
  intro i j hj
  exact UniformBlockBounds.block_velocity_reindex e i j (hb i j hj)

/-- The residual is sent to the new chart along with its context,
state, carrier and both excluded error coefficient families. -/
theorem residualBlock_uniform_pull {ι : Type*} (e : D ≃ₗᵢ[ℝ] E)
    {s : StripData E} {P : ι → ℕ → E → ℝ} {α : ℝ}
    (c : CorrectionState.Context E) (u : CorrectionState.State E)
    (b : ι → CorrectionState.HarmonicBlock E) (G A : ι → HarmonicResidual.BlockCoefficients E)
    (hb : UniformHarmonicInteraction.UniformVelocity s P α
      (fun l ↦ HarmonicResidual.residualBlock c u (b l) (G l) (A l))) :
    UniformHarmonicInteraction.UniformVelocity (ParticularWaveBounds.reindexStrip e s)
      (fun l n x ↦ P l n (e x)) α
      (fun l ↦ HarmonicResidual.residualBlock (StateReindex.context e c)
        (StateReindex.state e u) (StateReindex.block e (b l))
        (StateReindex.blockCoefficients e (G l)) (StateReindex.blockCoefficients e (A l))) := by
  simpa only [StateReindex.residualBlock_pull] using uniformVelocity_pull e hb

end NavierStokes.MeanBoundsReindex
