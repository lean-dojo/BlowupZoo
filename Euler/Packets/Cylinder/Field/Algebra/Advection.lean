/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Field.Algebra.Products
public import Euler.Analysis.Cylinder.Scalar.Primitive
public import Euler.Analysis.Smooth.Paths.Coefficient.Basic

/-!
# Advection of field witnesses

The slow transport `(u · ∇ₓ) v` and the angular transport `⟨m, u⟩ ∂θ v` of two field witnesses
are field witnesses. The normal component `v ↦ ⟨m, v⟩` is a continuous bilinear map, and its
coefficient path has a smooth orbit when the normal has one.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5: the transport terms of the forcing (3.35).
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.CylinderPathProduct
  Euler.CylinderScalarPrimitive Euler.MeanCoefficients Euler.PacketProfileRecursion
open scoped ContDiff BoundedContinuousFunction

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance

/-- Embed the normal component into a fixed unit vector. -/
@[expose] def normalComponentMap : ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3 :=
  ((ContinuousLinearMap.compL ℝ ℝ^3 ℝ ℝ^3) scalarEmbed).comp
    (toDual ℝ ℝ^3).toContinuousLinearMap

/-- The normal component map embeds `⟨m, v⟩` as a vector. -/
@[simp] theorem normalComponentMap_apply (m v : ℝ^3) :
    normalComponentMap m v = scalarEmbed (inner ℝ m v) := by rfl

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The coefficient path of the normal component map. -/
@[expose] def normalComponentPath (N : C(K, ℝ^3 →ᵇ ℝ^3)) : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) :=
  SmoothTimeField.mapPath (E := ℝ^3) normalComponentMap N

/-- The normal component path has a smooth translation orbit. -/
theorem normalComponentPath_orbit (N : C(K, ℝ^3 →ᵇ ℝ^3))
    (hN : ContDiff ℝ ∞ (translateCoefficientPath N)) :
    ContDiff ℝ ∞ (translateCoefficientPath (normalComponentPath N)) := by
  have he : translateCoefficientPath (normalComponentPath N) =
      (SmoothTimeField.mapPath (E := ℝ^3) normalComponentMap) ∘ translateCoefficientPath N := by rfl
  rw [he]
  exact (SmoothTimeField.mapPath (E := ℝ^3) (K := K) normalComponentMap).contDiff.comp hN

namespace Field

variable {P T : ℝ} [Fact (0 < P)] {raw raw' : VectorField}

/-- The slow transport `(u · ∇ₓ) v`, written as the `(x, θ)` derivative of `raw'` applied to
`(raw, 0)`. -/
@[expose] def spatialTransport (G : Field P T raw) (H : Field P T raw') :
    Field P T (fun z ↦ fderiv ℝ (fun y ↦ raw' (z.1, y)) z.2 (raw z, 0)) where
  path := advectionPath P G.path H.path G.orbit H.orbit
  orbit := advectionPath_orbit P G.path H.path G.orbit H.orbit
  raw_eq t x θ := by
    rw [H.raw_fderiv, G.raw_eq]
    exact (pointField_advectionPath P G.path H.path G.orbit H.orbit t (x, (θ : AddCircle P))).symm

/-- The angular transport `⟨m, u⟩ ∂θ v` for a normal `m` given by a coefficient path `N` with a
smooth orbit. The normal itself need not lie in `L²`. -/
@[expose] def angularTransport (G : Field P T raw) (H : Field P T raw')
    (N : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ ℝ^3))
    (hN : ContDiff ℝ ∞ (translateCoefficientPath N)) (m : VectorField)
    (hm : ∀ (t : Icc (0 : ℝ) T) x θ, m (t, (x, θ)) = N t x) :
    Field P T (fun z ↦ inner ℝ (m z) (raw z) •
      fderiv ℝ (fun y ↦ raw' (z.1, y)) z.2 (0, 1)) := by
  let NG := G.multiply (normalComponentPath N) (normalComponentPath_orbit N hN)
    (fun z ↦ normalComponentMap (m z)) (fun t x θ ↦ by rw [hm]; rfl)
  let Q := NG.scalarProduct (H.derivative 0) scalarProject (le_of_eq scalarProject_norm)
  exact Q.congr (fun t x θ ↦ by norm_num)

end Field
end Euler.PacketCylinderField
