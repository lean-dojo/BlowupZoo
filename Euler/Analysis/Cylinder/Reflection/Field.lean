/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Reflection.Basic
public import Euler.Analysis.Cylinder.Lp.Rectangular.Basic
import Euler.Analysis.Curl.Classical.PressureCurl

/-!
# Joint reflection for Hilbert-valued cylinder fields

Pullback by `x ↦ -x` is an isometric involution of `CylinderL2 P V`; for `V = ℝ³` it is the map
`reflection` of `Euler.Analysis.Cylinder.Reflection.Basic`. A field is even or odd in L² exactly
when a continuous representative is even or odd pointwise. Reflection acts on continuous paths,
commutes with multiplication by even angle-independent coefficients, and preserves the supported
spaces over symmetric spatial sets.

## Main definitions

* `reflection`: pullback by the joint reflection `x ↦ -x` on cylinder L²
* `pathReflection`: reflection acting pointwise on continuous paths
* `supportedReflection`: reflection on the supported space over a symmetric spatial set
* `supportedPathReflection`: supported reflection acting pointwise on continuous paths

## Main results

* `reflection_ae`: reflection agrees almost everywhere with composition with negation
* `reflection_involutive`: reflecting twice is the identity
* `reflection_of_representative`: a pointwise parity `f (-x) = c f x` of a representative gives
  `reflection u = c u`
* `representative_of_reflection`: conversely, `reflection u = c u` gives the pointwise parity of a
  continuous representative
* `reflection_fullOperator`: reflection commutes with multiplication by an even angle-independent
  coefficient
* `reflection_mem`: reflection preserves fields supported over a symmetric spatial set
* `supportedReflection_operator`: supported reflection commutes with even supported multipliers

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderFieldReflection

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.LpCylinderRectangular Euler.LpSupportedSubspace
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]

section Basic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pullback by the joint reflection `x ↦ -x` on cylinder L². -/
@[expose] def reflection : CylinderL2 P V →ₗᵢ[ℝ] CylinderL2 P V :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : LiftDomain P ↦ -x)
    (by exact Euler.CylinderReflection.measurePreserving_reflection P)

/-- Reflection agrees almost everywhere with composition with negation. -/
private theorem reflection_ae (u : CylinderL2 P V) :
    reflection P u =ᵐ[liftMeasure P] fun x ↦ u (-x) :=
  Lp.coeFn_compMeasurePreserving u (Euler.CylinderReflection.measurePreserving_reflection P)

/-- Reflecting twice is the identity. -/
theorem reflection_involutive (u : CylinderL2 P V) : reflection P (reflection P u) = u := by
  apply Lp.ext
  filter_upwards [reflection_ae P (reflection P u),
    (Euler.CylinderReflection.measurePreserving_reflection P).quasiMeasurePreserving.ae
      (reflection_ae P u)] with x h₁ h₂
  simp only [h₁,h₂,neg_neg]

/-- A pointwise parity `f (-x) = c f x` of a representative gives `reflection u = c u`. -/
theorem reflection_of_representative (u : CylinderL2 P V) (f : LiftDomain P → V)
    (hf : u =ᵐ[liftMeasure P] f) (c : ℝ) (hc : ∀ x, f (-x) = c • f x) :
    reflection P u = c • u := by
  apply Lp.ext
  filter_upwards [reflection_ae P u,
    (Euler.CylinderReflection.measurePreserving_reflection P).quasiMeasurePreserving.ae hf,
    Lp.coeFn_smul c u, hf] with x hr hn hs he
  rw [hr,hn,hc,hs,Pi.smul_apply,he]

/-- Conversely, `reflection u = c u` gives the pointwise parity of a continuous representative. -/
theorem representative_of_reflection (u : CylinderL2 P V) (f : LiftDomain P → V)
    (hf : u =ᵐ[liftMeasure P] f) (hcont : Continuous f) (c : ℝ)
    (hc : reflection P u = c • u) (x : LiftDomain P) : f (-x) = c • f x := by
  have he : (fun y ↦ f (-y)) =ᵐ[liftMeasure P] (fun y ↦ c • f y) := by
    filter_upwards [reflection_ae P u,
      (Euler.CylinderReflection.measurePreserving_reflection P).quasiMeasurePreserving.ae hf,
      Lp.coeFn_smul c u, hf] with y hr hn hs hy
    rw [hc] at hr
    rw [hs,Pi.smul_apply,hy,hn] at hr
    exact hr.symm
  exact congrFun
      (Measure.eq_of_ae_eq he (hcont.comp continuous_neg) (continuous_const.smul hcont)) x

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Reflection acting pointwise on continuous paths. -/
@[expose] def pathReflection : C(K,CylinderL2 P V) →L[ℝ] C(K,CylinderL2 P V) :=
  (reflection P).toContinuousLinearMap.compLeftContinuous ℝ K

omit [CompactSpace K] in
/-- Pointwise formula for path reflection. -/
@[simp] theorem pathReflection_apply (u : C(K, CylinderL2 P V)) (t : K) :
    pathReflection P u t = reflection P (u t) := by rfl

end Basic

section Coefficients

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Reflection commutes with multiplication by an even angle-independent coefficient. -/
theorem reflection_fullOperator (A : ℝ^3 →ᵇ E →L[ℝ] F)
    (hA : ∀ x, A (-x) = A x) (u : CylinderL2 P E) :
    reflection P (fullOperatorMap P A u) = fullOperatorMap P A (reflection P u) := by
  apply Lp.ext
  filter_upwards [reflection_ae P (fullOperatorMap P A u),
    (Euler.CylinderReflection.measurePreserving_reflection P).quasiMeasurePreserving.ae
      (Euler.LpOperatorField.full_ae (liftMeasure P) (fieldLift P A) u),
    Euler.LpOperatorField.full_ae (liftMeasure P) (fieldLift P A) (reflection P u),
    reflection_ae P u] with x hr hn hf hu
  change fullOperatorMap P A u (-x) = A (-x.1) (u (-x)) at hn
  change fullOperatorMap P A (reflection P u) x = A x.1 (reflection P u x) at hf
  rw [hr,hn,hf,hu,hA]

end Coefficients

section Supported

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S : Set ℝ^3) (hS : MeasurableSet S) (hSym : ∀ x, -x ∈ S ↔ x ∈ S)

include hSym in
/-- Reflection preserves fields supported over a symmetric spatial set. -/
theorem reflection_mem (u : Supported P V S hS) :
    reflection P (u : CylinderL2 P V) ∈ Supported P V S hS := by
  apply (mem_supportedSpace_ae (liftMeasure P) (spatialSet P S)
      (spatialSet_measurable P S hS) _).mpr
  filter_upwards [reflection_ae P (u : CylinderL2 P V),
    (Euler.CylinderReflection.measurePreserving_reflection P).quasiMeasurePreserving.ae
      ((mem_supportedSpace_ae (liftMeasure P) (spatialSet P S) (spatialSet_measurable P S hS)
        (u : CylinderL2 P V)).mp u.property)] with x hr hu hx
  rw [hr]
  apply hu
  intro hn
  exact hx ((hSym x.1).mp hn)

/-- Reflection on the supported space over a symmetric spatial set. -/
@[expose] def supportedReflection : Supported P V S hS →L[ℝ] Supported P V S hS :=
  ((reflection P).toContinuousLinearMap.comp (Supported P V S hS).subtypeL).codRestrict
    (Supported P V S hS) (reflection_mem P S hS hSym)

/-- The supported reflection is the full reflection after inclusion. -/
@[simp] theorem supportedReflection_coe (u : Supported P V S hS) :
    (supportedReflection P S hS hSym u : CylinderL2 P V) = reflection P (u : CylinderL2 P V) := by
  rfl

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Supported reflection acting pointwise on continuous paths. -/
@[expose] def supportedPathReflection : C(K,Supported P V S hS) →L[ℝ] C(K,Supported P V S hS) :=
  (supportedReflection P S hS hSym).compLeftContinuous ℝ K

omit [CompactSpace K] in
/-- Pointwise formula for supported path reflection. -/
@[simp] theorem supportedPathReflection_apply (u : C(K, Supported P V S hS)) (t : K) :
    supportedPathReflection P S hS hSym u t = supportedReflection P S hS hSym (u t) := by rfl

end Supported

section SupportedCoefficients

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (S : Set ℝ^3) (hS : MeasurableSet S) (hSym : ∀ x, -x ∈ S ↔ x ∈ S)

/-- Supported reflection commutes with even supported multipliers. -/
theorem supportedReflection_operator (A : ℝ^3 →ᵇ E →L[ℝ] F)
    (hA : ∀ x, A (-x) = A x) (u : Supported P E S hS) :
    supportedReflection P S hS hSym (supportedOperatorMap P S hS A u) =
      supportedOperatorMap P S hS A (supportedReflection P S hS hSym u) := by
  apply Subtype.ext
  exact reflection_fullOperator P A hA (u : CylinderL2 P E)

end SupportedCoefficients
end Euler.CylinderFieldReflection
