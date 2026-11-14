/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Heat.AllOrders

/-!
# Transferring inequalities to Sobolev fields

A continuous inequality between real functionals that holds on smooth representatives passes to the
finite Sobolev space, because the smooth fields are dense there.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.SmoothInequalityTransfer

open MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.MetricTransport Euler.SobolevHeat
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every continuous inequality proved for smooth H∞ representatives passes to the finite Sobolev
space. -/
theorem binary_le_of_smooth {q : ℕ}
    (F G : SobolevSpace period q × SobolevSpace period q → ℝ) (hF : Continuous F)
    (hG : Continuous G)
    (hbound : ∀ (u v : SobolevSpace period q) (f g : LiftDomain period → ℝ^3),
      (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] f →
      (value period v : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g →
      (∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) →
      (∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) →
      (∀ j, ∀ w : Fin j → Fin 4,
          MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) →
      (∀ j, ∀ w : Fin j → Fin 4,
          MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) →
      F (u, v) ≤ G (u, v)) (u v : SobolevSpace period q) : F (u, v) ≤ G (u, v) := by
  let U : ℕ → SobolevSpace period q :=
      fun n ↦ restrictOperator period (by omega : q ≤ q + 3) (smoothApprox period q n u)
  let V : ℕ → SobolevSpace period q :=
      fun n ↦ restrictOperator period (by omega : q ≤ q + 3) (smoothApprox period q n v)
  have hU : Filter.Tendsto U Filter.atTop (𝓝 u) := smoothApprox_tendsto period u
  have hV : Filter.Tendsto V Filter.atTop (𝓝 v) := smoothApprox_tendsto period v
  have hp : Filter.Tendsto (fun n ↦ (U n, V n)) Filter.atTop (𝓝 (u, v)) := hU.prodMk_nhds hV
  have hleft : Filter.Tendsto (fun n ↦ F (U n, V n)) Filter.atTop (𝓝 (F (u, v))) :=
      (hF.tendsto (u, v)).comp hp
  have hright : Filter.Tendsto (fun n ↦ G (U n, V n)) Filter.atTop (𝓝 (G (u, v))) :=
      (hG.tendsto (u, v)).comp hp
  apply le_of_tendsto_of_tendsto hleft hright
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨f, hf, hfs, hfL⟩ := smoothApprox_representative_all period n u
  obtain ⟨g, hg, hgs, hgL⟩ := smoothApprox_representative_all period n v
  exact hbound (U n) (V n) f g hf hg hfs hgs hfL hgL

end Euler.SmoothInequalityTransfer
