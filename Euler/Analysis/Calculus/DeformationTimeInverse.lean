/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Time.NormalTimeMap
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Time derivatives of the inverse deformation

For a differentiable family of invertible deformation matrices `F(t)`, the inverse `G = F⁻¹` has
derivative `-G F' G`. With `F' = M F` this gives the equation for `F⁻¹`, and hence for the
transported normal `m = F⁻ᵀ m₀` of (2.4) and (3.7), whose derivative is `-Mᵀ m`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 2.1 and 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.DeformationTime

open Set ContinuousLinearMap

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance

/-- An operator with a two-sided inverse, packaged as a unit of the operator algebra. -/
private def inverseUnit (F G : ℝ^3 →L[ℝ] ℝ^3)
    (hFG : F.comp G = ContinuousLinearMap.id ℝ ℝ^3)
    (hGF : G.comp F = ContinuousLinearMap.id ℝ ℝ^3) : (ℝ^3 →L[ℝ] ℝ^3)ˣ where
  val := F
  inv := G
  val_inv := hFG
  inv_val := hGF

/-- Derivative of the inverse: `(F⁻¹)' = -F⁻¹ F' F⁻¹`. -/
theorem inverse_hasDerivWithinAt (s : Set ℝ) (t : ℝ) (ht : t ∈ s)
    (F G : ℝ → ℝ^3 →L[ℝ] ℝ^3) (F₁ : ℝ^3 →L[ℝ] ℝ^3)
    (hFG : ∀ r ∈ s, (F r).comp (G r) = ContinuousLinearMap.id ℝ ℝ^3)
    (hGF : ∀ r ∈ s, (G r).comp (F r) = ContinuousLinearMap.id ℝ ℝ^3)
    (hF : HasDerivWithinAt F F₁ s t) :
    HasDerivWithinAt G (-((G t).comp (F₁.comp (G t)))) s t := by
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ)
    (inverseUnit (F t) (G t) (hFG t ht) (hGF t ht))).comp_hasDerivWithinAt t hF
  change HasDerivWithinAt (fun r ↦ Ring.inverse (F r)) (-((G t).comp (F₁.comp (G t)))) s t at h
  apply h.congr_of_mem _ ht
  intro r hr
  exact (Ring.inverse_unit (inverseUnit (F r) (G r) (hFG r hr) (hGF r hr))).symm

/-- F_t=MF implies (F⁻¹)_t=−F⁻¹M on the same closed time set. -/
theorem inverse_strain_hasDerivWithinAt (s : Set ℝ) (t : ℝ) (ht : t ∈ s)
    (F G : ℝ → ℝ^3 →L[ℝ] ℝ^3) (M : ℝ^3 →L[ℝ] ℝ^3)
    (hFG : ∀ r ∈ s, (F r).comp (G r) = ContinuousLinearMap.id ℝ ℝ^3)
    (hGF : ∀ r ∈ s, (G r).comp (F r) = ContinuousLinearMap.id ℝ ℝ^3)
    (hF : HasDerivWithinAt F (M.comp (F t)) s t) :
    HasDerivWithinAt G (-((G t).comp M)) s t := by
  have h := inverse_hasDerivWithinAt s t ht F G (M.comp (F t)) hFG hGF hF
  rwa [ContinuousLinearMap.comp_assoc M (F t) (G t), hFG t ht, ContinuousLinearMap.comp_id] at h

end Euler.DeformationTime
