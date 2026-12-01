/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.SlowCurl.Basic
public import Euler.Analysis.Cylinder.Potential.Path
import Euler.Analysis.Cylinder.Support.Raw

/-!
# Spatial support of the potential and slow curl

A path supported over a closed spatial set `S` has a point field vanishing outside `S`. Its
derivative paths, its vector potential and its slow curl are supported over `S`.

## Main results

* `primitive_supported`: pure angular integration does not move the spatial support
* `fieldFDeriv_zero_outside`: outside a closed spatial support, all local first derivatives vanish
* `pointField_zero_outside`: the point field vanishes outside a closed spatial support
* `derivativePath_supported`: derivative paths preserve closed spatial support
* `potentialPath_supported`: the potential preserves spatial support
* `slowCurlPath_supported`: the slow curl preserves closed spatial support

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderLocalSupport

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.LiftedWeakDerivative Euler.CylinderSmoothOrbit Euler.LpSupportedSubspace
  Euler.LpCylinderTranslation Euler.LpCylinderPaths Euler.CylinderAnglePrimitive
  Euler.CylinderPotential
open scoped ContDiff Topology BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] (S : Set ℝ^3) (hS : MeasurableSet S)

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (Supported P ℝ^3 S hS) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (Supported P ℝ^3 S hS) := inferInstance

/-- Pure angular integration does not move the spatial support. -/
private theorem primitive_supported (u : LiftL2 P) (hu : u ∈ Supported P ℝ^3 S hS) :
    primitive P u ∈ Supported P ℝ^3 S hS := by
  have hs (s : ℝ) : translate P (0,s) u ∈ Supported P ℝ^3 S hS := by
    apply translate_mem P (0,s) S S hS hS _ ⟨u,hu⟩
    intro x hx
    change x+(0 : ℝ^3) ∈ S at hx
    simpa only [add_zero] using hx
  have hsk (s : ℝ) : kernelCurve P u s ∈ Supported P ℝ^3 S hS :=
    (Supported P ℝ^3 S hS).smul_mem s (hs s)
  let f : ℝ → Supported P ℝ^3 S hS := fun s ↦ ⟨kernelCurve P u s,hsk s⟩
  have hf : Continuous f := Continuous.subtype_mk (kernelCurve_continuous P u) _
  let v : Supported P ℝ^3 S hS := P⁻¹ • (∫ s in (0 : ℝ)..P, f s)
  have he : (v : LiftL2 P) = primitive P u := by
    change (Supported P ℝ^3 S hS).subtypeL (P⁻¹ • (∫ s in (0 : ℝ)..P, f s)) = _
    rw [map_smul, ← (Supported P ℝ^3 S hS).subtypeL.intervalIntegral_comp_comm
      (hf.intervalIntegrable 0 P)]
    rfl
  rw [← he]
  exact v.property

omit hS [Fact (0 < P)] in
/-- Outside a closed spatial support, all local first derivatives vanish. -/
private theorem fieldFDeriv_zero_outside (hSc : IsClosed S) (f : LiftDomain P → ℝ^3)
    (hf : ∀ x : LiftDomain P, x.1 ∉ S → f x = 0)
    (x : LiftDomain P) (hx : x.1 ∉ S) : fieldFDeriv P f x = 0 := by
  have hn : {a : LiftTangent | x.1+a.1 ∈ Sᶜ} ∈ 𝓝 (0 : LiftTangent) :=
    (hSc.isOpen_compl.preimage (continuous_const.add continuous_fst)).mem_nhds
      (by
        change x.1+(0 : LiftTangent).1 ∉ S
        simpa only [Prod.fst_zero, add_zero] using hx)
  have he : localFieldLift P f x =ᶠ[𝓝 (0 : LiftTangent)] (fun _ ↦ (0 : ℝ^3)) := by
    filter_upwards [hn] with a ha
    exact hf (x.1+a.1,x.2+(a.2 : AddCircle P)) ha
  simpa only [fieldFDeriv, fderiv_const_apply] using he.fderiv_eq (𝕜 := ℝ)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (p : C(K, LiftL2 P)) (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))

include hp in
/-- The point field vanishes outside a closed spatial support. -/
theorem pointField_zero_outside (hSc : IsClosed S)
    (hs : ∀ t, p t ∈ Supported P ℝ^3 S hS) (t : K) (x : LiftDomain P) (hx : x.1 ∉ S) :
    pointField P p hp t x = 0 := by
  rw [pointField_eq_representative]
  exact representative_zero_outside P S hS hSc (p t) _ (hs t) x hx

include hp in
/-- Derivative paths preserve closed spatial support. -/
private theorem derivativePath_supported (hSc : IsClosed S)
    (hs : ∀ t, p t ∈ Supported P ℝ^3 S hS) (i : Fin 4) (t : K) :
    derivativePath P p i t ∈ Supported P ℝ^3 S hS := by
  apply (mem_supportedSpace_ae (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) _).mpr
  filter_upwards [pointField_ae P (derivativePath P p i) (derivativePath_orbit P p hp i) t]
    with x hx hnot
  rw [hx, pointField_derivativePath P p hp i t x,
    fieldFDeriv_zero_outside P S hSc (pointField P p hp t)
      (pointField_zero_outside P S hS p hp hSc hs t) x hnot, zero_apply]

/-- The potential preserves spatial support. -/
theorem potentialPath_supported (B : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
    (hs : ∀ t, p t ∈ Supported P ℝ^3 S hS) (t : K) :
    potentialPath P B p t ∈ Supported P ℝ^3 S hS :=
  Euler.LpOperatorField.full_mem (liftMeasure P) (spatialSet P S) (spatialSet_measurable P S hS)
    (fieldLift P (B t)) ⟨primitive P (p t), primitive_supported P S hS (p t) (hs t)⟩

include hp in
/-- The slow curl preserves closed spatial support. -/
theorem slowCurlPath_supported (G : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3)) (hSc : IsClosed S)
    (hs : ∀ t, p t ∈ Supported P ℝ^3 S hS) (t : K) :
    Euler.CylinderSlowCurl.path P G p t ∈ Supported P ℝ^3 S hS := by
  change (∑ i : Fin 3, Euler.CylinderSlowCurl.term P G p i) t ∈ Supported P ℝ^3 S hS
  rw [ContinuousMap.sum_apply]
  apply (Supported P ℝ^3 S hS).sum_mem
  intro i _
  exact Euler.LpOperatorField.full_mem (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS)
    (fieldLift P (Euler.PacketPiola.curlCoefficientPath i G t))
    ⟨derivativePath P p i.succ t, derivativePath_supported P S hS p hp hSc hs i.succ t⟩

end Euler.CylinderLocalSupport
