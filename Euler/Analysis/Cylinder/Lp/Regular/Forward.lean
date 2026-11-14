/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Lp.Translation.SolutionTranslation
import Euler.Analysis.Cylinder.Lp.Regular.Coefficient
import Euler.Analysis.Cylinder.Lp.Translation.Orbit
import Euler.Analysis.Linear.Duhamel.Gevrey

/-!
# The fixed-space family for a regular forward coefficient

The family is built from translated coefficient fields and projected translations of the data, with
all homogeneous evolutions obtained from the Picard construction. On the support-margin neighborhood
it is the mixed cylinder translation orbit of the original solution. Only the zero-parameter
propagator uses the quantitative H³ assumption.

## Main definitions

* `coefficientFamily`: the multiplication coefficient on the fixed supported space
* `evolutionFamily`: its homogeneous evolution is constructed, not assumed
* `solutionFamily`: the profile-normalized forced solution in the fixed space

## Main results

* `solutionFamily_contDiff`: coefficient and data regularity give smoothness of the solved family
* `solutionFamily_translation_eventually`: near zero the locally translated family is the cylinder
  L² mixed translation orbit of the normalized solution
* `source_solution_contDiff`: the locally constructed family gives smoothness of the whole mixed
  translation orbit of the solution

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderRegularForward

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.LpCylinderSolutionTranslation Euler.LpCylinderCoefficients
  Euler.LinearDuhamel Euler.LinearFundamentalExistence Euler.MeanCoefficients
open scoped ContDiff Topology BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (T : ℝ) (hT : 0 ≤ T) (Ω : Set ℝ^3) (hΩ : MeasurableSet Ω)
  (B : C(Icc (0 : ℝ) T, ℝ^3 →ᵇ V →L[ℝ] V))
  (hB : ContDiff ℝ ∞ (translateCoefficientPath B))

/-- Local shortcut for the inferred `NormedRing` instance. -/
private local instance : NormedRing (V →L[ℝ] V) := inferInstance
/-- Local shortcut for the inferred `NormedRing` instance. -/
private local instance : NormedRing (ℝ^3 →ᵇ V →L[ℝ] V) := inferInstance

/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (CylinderL2 period V) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (CylinderL2 period V) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup (Supported period V Ω hΩ) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ (Supported period V Ω hΩ) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,CylinderL2 period V) := inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,CylinderL2 period V) := inferInstance
/-- Local shortcut for the inferred `NormedAddCommGroup` instance. -/
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,Supported period V Ω hΩ) :=
  inferInstance
/-- Local shortcut for the inferred `NormedSpace` instance. -/
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,Supported period V Ω hΩ) := inferInstance

/-- The multiplication coefficient on the fixed supported space. -/
@[expose] def coefficientFamily (a : LiftTangent) :
    C(Icc (0 : ℝ) T,Supported period V Ω hΩ →L[ℝ] Supported period V Ω hΩ) :=
  liftedOperatorPath period Ω hΩ T (translateCoefficientPath B a.1)

/-- Its homogeneous evolution is constructed, not assumed. -/
def evolutionFamily (a : LiftTangent) : Evolution T hT (coefficientFamily period T Ω hΩ B a) :=
  constructedEvolution period Ω hΩ T hT (translateCoefficientPath B a.1)

/-- The profile-normalized forced solution in the fixed space. -/
@[expose] def solutionFamily (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
    (f : C(Icc (0 : ℝ) T, CylinderL2 period V)) (a₀ : CylinderL2 period V) (a : LiftTangent) :
    C(Icc (0 : ℝ) T,Supported period V Ω hΩ) :=
  (evolutionFamily period T hT Ω hΩ B a).weightedSolution g hg
    (translatedForcing period Ω hΩ f a) (translatedData period Ω hΩ a₀ a)

include hB in
/-- Coefficient and data regularity give smoothness of the solved family. -/
theorem solutionFamily_contDiff (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
    (f : C(Icc (0 : ℝ) T, CylinderL2 period V)) (a₀ : CylinderL2 period V)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a f))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate period a a₀)) :
    ContDiff ℝ ∞ (solutionFamily period T hT Ω hΩ B g hg f a₀) :=
  weightedSolution_contDiff T hT (coefficientFamily period T Ω hΩ B)
    (evolutionFamily period T hT Ω hΩ B)
    g hg (translatedForcing period Ω hΩ f) (translatedData period Ω hΩ a₀)
    (mixedCoefficient_contDiff period Ω hΩ T B hB)
    (translatedForcing_contDiff period Ω hΩ f hf) (translatedData_contDiff period Ω hΩ a₀ ha₀)

/-- Localized pointwise H3 is precisely the needed base-parameter L² bound. -/
theorem evolutionFamily_propagator_zero
    (g : Icc (0 : ℝ) T → ℝ) (hg : ∀ t, 0 < g t) (C : ℝ) (hC : 0 ≤ C)
    (hprop : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ∀ x ∈ Ω,
      ‖((fundamentalPath (A := ℝ^3 →ᵇ V →L[ℝ] V) T hT B).forward t x).comp
        ((fundamentalPath (A := ℝ^3 →ᵇ V →L[ℝ] V) T hT B).backward s x)‖ ≤ C*g t/g s)
    (t s : Icc (0 : ℝ) T) (hst : s ≤ t) :
    ‖(evolutionFamily period T hT Ω hΩ B 0).propagator t s‖ ≤ C*g t/g s := by
  have hz : translateCoefficientPath B (0 : ℝ^3) = B := by
    apply ContinuousMap.ext
    intro r
    exact translated_zero (B r)
  change ‖(constructedEvolution period Ω hΩ T hT (translateCoefficientPath B 0)).propagator t s‖ ≤ _
  rw [hz]
  exact constructedEvolution_propagator_norm period Ω hΩ T hT B g hg C hC hprop t s hst

/-- Near zero the locally translated family is the cylinder L² mixed translation orbit of the
normalized solution. -/
theorem solutionFamily_translation_eventually
    (K : Set ℝ^3) (hK : MeasurableSet K) (hKc : IsCompact K) (hΩo : IsOpen Ω) (hsub : K ⊆ Ω)
    (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
    (f : C(Icc (0 : ℝ) T, Supported period V K hK))
    (a₀ : Supported period V K hK) :
    (fun a : LiftTangent ↦ includePath period Ω hΩ
      (solutionFamily period T hT Ω hΩ B g hg (includePath period K hK f) (a₀ : CylinderL2 period V)
        a)) =ᶠ[𝓝 0]
      (fun a ↦ pathTranslate period a (includePath period K hK
        ((constructedEvolution period K hK T hT B).weightedSolution g hg f a₀))) :=
  weighted_solution_translation_eventually period T hT K Ω hK hΩ B
    (constructedEvolution period K hK T hT B) hKc hΩo hsub
    (evolutionFamily period T hT Ω hΩ B) g hg f a₀

include hΩ hB in
/-- The locally constructed family gives smoothness of the whole mixed translation orbit of the
solution. -/
theorem source_solution_contDiff
    (K : Set ℝ^3) (hK : MeasurableSet K) (hKc : IsCompact K) (hΩo : IsOpen Ω) (hsub : K ⊆ Ω)
    (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
    (f : C(Icc (0 : ℝ) T, Supported period V K hK)) (a₀ : Supported period V K hK)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a (includePath period K hK f)))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate period a (a₀ : CylinderL2 period V))) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a (includePath period K hK
      ((constructedEvolution period K hK T hT B).weightedSolution g hg f a₀))) := by
  apply pathOrbit_contDiff_of_zero
  have hu := solutionFamily_contDiff period T hT Ω hΩ B hB g hg (includePath period K hK f)
    (a₀ : CylinderL2 period V) hf ha₀
  have hi : ContDiff ℝ ∞ (fun a : LiftTangent ↦ includePath period Ω hΩ
      (solutionFamily period T hT Ω hΩ B g hg (includePath period K hK f)
          (a₀ : CylinderL2 period V) a)) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := C(Icc (0 : ℝ) T,Supported period V Ω hΩ))
      (F := C(Icc (0 : ℝ) T,CylinderL2 period V)) (includePath period Ω hΩ)).comp hu
  exact hi.contDiffAt.congr_of_eventuallyEq
    (solutionFamily_translation_eventually period T hT Ω hΩ B K hK hKc hΩo hsub g hg f a₀).symm

end Euler.LpCylinderRegularForward
