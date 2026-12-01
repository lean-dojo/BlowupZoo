/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Field.Bounds
public import Euler.Analysis.Cylinder.Potential.Weight

/-!
# Time profiles of field witnesses

Multiplying a field witness by a continuous time profile `g`, or dividing by a positive one, is
again a witness. A profile with `|g| ≤ C` multiplies the word amplitude by `C` and keeps the
radius. Spatial derivatives commute with division by the profile.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.1.
-/

public section

noncomputable section

namespace Euler.ContinuousTimeWeight

open ContinuousLinearMap

/-- The weight operator of `g` has norm at most any pointwise bound on `|g|`. -/
private theorem weight_norm_of_pointwise {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : C(K, ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ t, |g t| ≤ C) : ‖weight (E := E) g‖ ≤ C := by
  apply opNorm_le_bound _ hC
  intro p
  apply (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg p))).mpr
  intro t
  rw [weight_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hg t) (p.norm_coe_le_norm t) (norm_nonneg _) hC

end Euler.ContinuousTimeWeight

namespace Euler.PacketCylinderField.Field

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderSmoothOrbit
  Euler.CylinderSobolev Euler.LpCylinderTranslation Euler.LpCylinderRectangular
  Euler.ContinuousTimeWeight Euler.CylinderPotential Euler.ParameterWordGevrey
  Euler.PacketProfileRecursion
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)

/-- The field multiplied by the time profile `g`. -/
@[expose] def weighted (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T, ℝ)) :
    Field P T (fun z ↦ g (projIcc 0 T hT z.1) • raw z) :=
  ofLifted (weight g G.path) (weighted_orbit P g G.path G.orbit)
    (fun t x ↦ g t • pointField P G.path G.orbit t x)
    (fun t ↦ (Euler.MetricTransport.smoothField_continuous P _
      (pointField_smooth P G.path G.orbit t)).const_smul (g t))
    (fun t ↦ by
      filter_upwards [Lp.coeFn_smul (g t) (G.path t), pointField_ae P G.path G.orbit t] with x hs hp
      exact hs.trans (congrArg (g t • ·) hp))
    (fun t x θ ↦ by rw [projIcc_of_mem hT t.property, G.raw_eq])

/-- The field divided by the positive time profile `g`. -/
@[expose] def normalized (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t) :
    Field P T (fun z ↦ (g (projIcc 0 T hT z.1))⁻¹ • raw z) :=
  G.weighted hT (reciprocal g hg)

/-- The path of the weighted field. -/
@[simp] theorem weighted_path (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T, ℝ)) :
    (G.weighted hT g).path = weight g G.path := by rfl

/-- The path of the normalized field. -/
@[simp] theorem normalized_path (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t) :
    (G.normalized hT g hg).path = normalize g hg G.path := by rfl

/-- Spatial derivatives commute with normalization. -/
theorem derivative_normalized_path (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T, ℝ))
    (hg : ∀ t, 0 < g t) (i : Fin 4) :
    ((G.normalized hT g hg).derivative i).path = ((G.derivative i).normalized hT g hg).path :=
  derivativePath_weight P (reciprocal g hg) G.path G.orbit i

variable {G}

/-- A profile bounded by `C` multiplies the amplitude by `C`. -/
theorem WordBound.weighted {q d : ℕ} {R A : ℝ} (hG : G.WordBound q R A d)
    (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T, ℝ)) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ t, |g t| ≤ C) :
    (G.weighted hT g).WordBound q R (C*A) d := by
  intro n
  have he : (fun a : LiftTangent ↦ pathTranslate P a (G.weighted hT g).path) =
      weight g ∘ (fun a : LiftTangent ↦ pathTranslate P a G.path) :=
    funext (fun a ↦ translate_weight P g a G.path)
  rw [he]
  have hn := block_comp_clm_le_of_norm_le standardDirection q (weight (E := LiftL2 P) g)
    (weight_norm_of_pointwise g C hC hg) (fun a : LiftTangent ↦ pathTranslate P a G.path)
    G.orbit n 0
  exact hn.trans ((mul_le_mul_of_nonneg_left (hG n) hC).trans_eq (by ring))

end Euler.PacketCylinderField.Field
