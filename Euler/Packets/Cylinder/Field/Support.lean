/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Field.Basic

/-!
# Support of field witnesses

If the raw field vanishes for `x ∉ S`, each path slice is supported in `S`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSmoothOrbit
  Euler.LpCylinderTranslation Euler.LpCylinderPaths Euler.LpSupportedSubspace

variable {P T : ℝ} [Fact (0 < P)] {raw : Euler.PacketProfileRecursion.VectorField}
  (G : Field P T raw) (S : Set ℝ^3) (hS : MeasurableSet S)

/-- A raw field vanishing outside `S` has path slices supported in `S`. -/
theorem supported_of_raw_zero
    (h : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ, raw (t, (x, θ)) = 0)
    (t : Icc (0 : ℝ) T) : G.path t ∈ Supported P ℝ^3 S hS := by
  apply (mem_supportedSpace_ae (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) (G.path t)).mpr
  filter_upwards [pointField_ae P G.path G.orbit t] with z hz hzs
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective z.2
  have he := G.raw_eq t z.1 θ
  rw [hθ] at he
  exact hz.trans (he.symm.trans (h t z.1 hzs θ))

end Euler.PacketCylinderField.Field
