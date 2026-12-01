/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Potential.Time
public import Euler.Analysis.Cylinder.Potential.Weight

/-!
# Bounds and normalization of the potential derivative

The potential time derivative satisfies same-radius mixed-word estimates with the factor `6 C' P D`,
where `C'` is the Sobolev coefficient amplitude. It commutes with division of the path by a positive
time profile `g`.

## Main results

* `potentialDerivative_block_bound`: same-radius mixed-word estimate for the potential derivative
* `potentialDerivative_normalize`: the potential derivative commutes with normalization by a
  positive profile
* `normalized_potentialDerivative_block_bound`: estimate Q_t/g from A/g and A_t/g, without
  differentiating the profile g

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderPotential

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.MeanCoefficients Euler.ParameterWordGevrey Euler.Gevrey Euler.ContinuousTimeWeight
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] (T : ℝ)
  (B B₁ : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
  (hB : ContDiff ℝ ∞ (translateCoefficientPath B))
  (hB₁ : ContDiff ℝ ∞ (translateCoefficientPath B₁))
  (p f : C(Icc (0 : ℝ) T, LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a f))

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,LiftL2 P) := inferInstance

include hB hB₁ hp hf in
/-- Same-radius mixed-word estimate for the potential derivative. -/
private theorem potentialDerivative_block_bound {ι : Type*} [Fintype ι]
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (Rc C R D : ℝ) (hRc : 0 ≤ Rc) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius ι Rc ≤ R)
    (hbB : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath B) a‖ ≤ C * majorant Rc 0 n)
    (hbB₁ : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath B₁) a‖ ≤ C * majorant Rc 0 n)
    (d : ℕ)
    (hbp : ∀ n, block directions q (fun a : LiftTangent ↦ pathTranslate P a p) n 0 ≤
      D*majorant R d n)
    (hbf : ∀ n, block directions q (fun a : LiftTangent ↦ pathTranslate P a f) n 0 ≤
      D*majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent ↦
      pathTranslate P a (potentialDerivative P T B B₁ p f)) n 0 ≤
      (6*sobolevCoefficientAmplitude ι q Rc C*(P*D))*majorant R d n := by
  have he : (fun a : LiftTangent ↦ pathTranslate P a (potentialDerivative P T B B₁ p f)) =
      (fun a : LiftTangent ↦ pathTranslate P a (potentialPath P B₁ p)) +
        (fun a : LiftTangent ↦ pathTranslate P a (potentialPath P B f)) := by rfl
  rw [he]
  have hs := block_add_le directions q _ _
    (potentialPath_orbit P B₁ hB₁ p hp) (potentialPath_orbit P B hB f hf) n (0 : LiftTangent)
  have h₁ := potentialPath_block_bound P B₁ hB₁ p hp directions hd q
    Rc C R D hRc hD hR hbB₁ d hbp n
  have h₂ := potentialPath_block_bound P B hB f hf directions hd q
    Rc C R D hRc hD hR hbB d hbf n
  exact (hs.trans (add_le_add h₁ h₂)).trans_eq (by ring)

/-- The potential derivative commutes with normalization by a positive profile. -/
private theorem potentialDerivative_normalize (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t) :
    normalize g hg (potentialDerivative P T B B₁ p f) =
      potentialDerivative P T B B₁ (normalize g hg p) (normalize g hg f) := by
  unfold potentialDerivative Euler.ContinuousTimeWeight.normalize
  rw [map_add, potentialPath_weight P (reciprocal g hg) p B₁,
    potentialPath_weight P (reciprocal g hg) f B]

include hB hB₁ hp hf in
/-- Estimate Q_t/g from A/g and A_t/g, without differentiating the profile g. -/
theorem normalized_potentialDerivative_block_bound
    (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
    {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (Rc C R D : ℝ) (hRc : 0 ≤ Rc) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius ι Rc ≤ R)
    (hbB : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath B) a‖ ≤ C * majorant Rc 0 n)
    (hbB₁ : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath B₁) a‖ ≤ C * majorant Rc 0 n)
    (d : ℕ)
    (hbp : ∀ n, block directions q
      (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg p)) n 0 ≤ D*majorant R d n)
    (hbf : ∀ n, block directions q
      (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg f)) n 0 ≤ D*majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent ↦
      pathTranslate P a (normalize g hg (potentialDerivative P T B B₁ p f))) n 0 ≤
      (6*sobolevCoefficientAmplitude ι q Rc C*(P*D))*majorant R d n := by
  rw [potentialDerivative_normalize]
  exact potentialDerivative_block_bound P T B B₁ hB hB₁
    (normalize g hg p) (normalize g hg f)
    (weighted_orbit P (reciprocal g hg) p hp) (weighted_orbit P (reciprocal g hg) f hf)
    directions hd q Rc C R D hRc hD hR hbB hbB₁ d hbp hbf n

end Euler.CylinderPotential
