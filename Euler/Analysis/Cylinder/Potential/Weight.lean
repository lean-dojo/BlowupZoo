/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Potential.Path
public import Euler.Analysis.Cylinder.Paths.Words
public import Euler.Analysis.Cylinder.Lp.Coefficients.TimeWeight

/-!
# Time weights and the vector potential

Multiplication of a path by a scalar time profile `g` commutes with translations, spatial
derivatives, the angular primitive, angle-independent multipliers and the vector potential. The
normalized potential `Q/g` therefore satisfies the potential estimates with no bound on `g` or its
derivatives.

## Main results

* `weighted_orbit`: weighting preserves smooth orbits
* `wordPath_weight`: the entire spatial/angular word commutes with a time-only scalar factor
* `derivativePath_weight`: derivative paths commute with weighting
* `pathPrimitive_weight`: the path primitive commutes with weighting
* `fullMultiplier_weight`: angle-independent multipliers commute with weighting
* `potentialPath_weight`: the potential commutes with weighting
* `potentialPath_normalize`: the potential commutes with normalization by a positive profile
* `normalized_potentialPath_block_bound`: the bound applies to the quotient `Q/g` with no bound on
  `g` or its derivatives

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderPotential

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderSmoothOrbit
  Euler.LpCylinderTranslation Euler.LpCylinderRectangular Euler.CylinderAnglePrimitive
  Euler.ContinuousTimeWeight Euler.ParameterWordGevrey Euler.MeanCoefficients Euler.Gevrey
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(K,LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(K,LiftL2 P) := inferInstance

variable (g : C(K, ℝ)) (p : C(K, LiftL2 P))

/-- Weighting preserves smooth orbits. -/
theorem weighted_orbit (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p)) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (weight g p)) := by
  have he : (fun a : LiftTangent ↦ pathTranslate P a (weight g p)) =
      fun a ↦ weight g (pathTranslate P a p) := funext (fun a ↦ translate_weight P g a p)
  rw [he]
  exact (weight g).contDiff.comp hp

/-- The entire spatial/angular word commutes with a time-only scalar factor. -/
private theorem wordPath_weight (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
    {n : ℕ} (w : Fin n → Fin 4) :
    wordPath P (weight g p) w = weight g (wordPath P p w) := by
  have he : (fun a : LiftTangent ↦ pathTranslate P a (weight g p)) =
      weight g ∘ (fun a : LiftTangent ↦ pathTranslate P a p) :=
    funext (fun a ↦ translate_weight P g a p)
  unfold wordPath
  rw [he]
  exact wordDerivative_comp_clm Euler.CylinderSobolev.standardDirection (weight g)
    (fun a : LiftTangent ↦ pathTranslate P a p) hp w 0

/-- Derivative paths commute with weighting. -/
theorem derivativePath_weight (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
    (i : Fin 4) : derivativePath P (weight g p) i = weight g (derivativePath P p i) :=
  wordPath_weight P g p hp (fun _ : Fin 1 ↦ i)

/-- The path primitive commutes with weighting. -/
private theorem pathPrimitive_weight :
    pathPrimitive P (weight g p) = weight g (pathPrimitive P p) := by
  apply ContinuousMap.ext
  intro t
  exact (Euler.CylinderAnglePrimitive.primitive P).map_smul (g t) (p t)

variable (B : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))

/-- Angle-independent multipliers commute with weighting. -/
theorem fullMultiplier_weight : fullMultiplierMap P B (weight g p) =
    weight g (fullMultiplierMap P B p) := by
  apply ContinuousMap.ext
  intro t
  exact (fullOperatorMap P (B t)).map_smul (g t) (p t)

/-- The potential commutes with weighting. -/
theorem potentialPath_weight : potentialPath P B (weight g p) = weight g (potentialPath P B p) := by
  unfold potentialPath
  rw [pathPrimitive_weight, fullMultiplier_weight]

/-- The potential commutes with normalization by a positive profile. -/
private theorem potentialPath_normalize (hg : ∀ t, 0 < g t) :
    potentialPath P B (normalize g hg p) = normalize g hg (potentialPath P B p) :=
  potentialPath_weight P (reciprocal g hg) p B

/-- The bound applies to the quotient `Q/g` with no bound on `g` or its derivatives. -/
theorem normalized_potentialPath_block_bound (hg : ∀ t, 0 < g t)
    (hB : ContDiff ℝ ∞ (translateCoefficientPath B))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg p)))
    {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1)
    (q : ℕ) (Rc C R D : ℝ) (hRc : 0 ≤ Rc) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius ι Rc ≤ R)
    (hbB : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath B) a‖ ≤ C*majorant Rc 0 n)
    (d : ℕ) (hbp : ∀ n, block directions q
      (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg p)) n 0 ≤ D*majorant R d n)
    (n : ℕ) :
    block directions q
    (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg (potentialPath P B p))) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc C*(P*D))*majorant R d n := by
  rw [← potentialPath_normalize P g p B hg]
  exact potentialPath_block_bound P B hB (normalize g hg p) hp directions hd q Rc C R D
    hRc hD hR hbB d hbp n

end Euler.CylinderPotential
