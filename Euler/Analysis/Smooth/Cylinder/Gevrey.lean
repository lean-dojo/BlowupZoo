/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Integral.Prod

import Euler.Analysis.Gevrey.Composition.JetCompositionLp
import Euler.Analysis.Lp.ParameterIntegral
public import Euler.Analysis.Smooth.Cylinder.Jets
public import Euler.Analysis.Smooth.Flow.Regularity.TimeGevrey
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# The all-order L² composition step

The all-order L² step for a volume-preserving flow. The spatial base may be a periodic cylinder. The
output is the time integral of the finite Taylor composition; identifying it with the displacement
jet uses the already constructed flow's differentiated integral equation.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

section

open Set MeasureTheory Filter
open scoped ENNReal Interval

namespace Euler.GevreyFlowLpIntegration

variable {X E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform positive inner-jet bounds and the outer L² bounds imply an
L² bound for the integrated composition at every finite order. -/
private theorem integrated_composition_bound
    (T : ℝ) (hT : 0 ≤ T) (μ : Measure X) [SFinite μ]
    (φ : ℝ → X → X) (hφ : ∀ t ∈ Icc 0 T, MeasurePreserving (φ t) μ μ)
    (P : ℝ → X → FormalMultilinearSeries ℝ E E)
    (Q : ℝ → X → FormalMultilinearSeries ℝ E F) (n : ℕ)
    (hm : AEStronglyMeasurable
      (fun p : ℝ × X ↦ (Q p.1 (φ p.1 p.2)).taylorComp (P p.1 p.2) n)
      ((volume.restrict (Icc 0 T)).prod μ))
    (A B R S : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hQLp : ∀ t ∈ Icc 0 T, ∀ j ≤ n, MemLp (fun x ↦ Q t x j) 2 μ)
    (hQ : ∀ t ∈ Icc 0 T, ∀ j ≤ n,
      (eLpNorm (fun x ↦ Q t x j) 2 μ).toReal ≤ A * S ^ j * (j.factorial : ℝ) ^ 2)
    (hP : ∀ t ∈ Icc 0 T, ∀ j, 0 < j → j ≤ n → ∀ x,
      ‖P t x j‖ ≤ B * R ^ j * (j.factorial : ℝ) ^ 2) :
    MemLp (fun x ↦ ∫ t in 0..T, (Q t (φ t x)).taylorComp (P t x) n) 2 μ ∧
      (eLpNorm (fun x ↦ ∫ t in 0..T, (Q t (φ t x)).taylorComp (P t x) n) 2 μ).toReal ≤
        T * A * (R * (B * S + 2)) ^ n * (n.factorial : ℝ) ^ 2 := by
  let C := A * (R * (B * S + 2)) ^ n * (n.factorial : ℝ) ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MemLp (fun x ↦ (Q t (φ t x)).taylorComp (P t x) n) 2 μ ∧
        (eLpNorm (fun x ↦ (Q t (φ t x)).taylorComp (P t x) n) 2 μ).toReal ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hm.prodMk_left] with t ht hmt
    exact Euler.GevreyJetCompositionLp.composition_memLp_and_bound μ (φ t) (hφ t ht)
      (P t) (Q t) n hmt A B R S hB hR (hQLp t ht) (hQ t ht) (hP t ht)
  obtain ⟨hLp, hNorm⟩ := Euler.LpParameterIntegral.intervalIntegral_memLp_and_bound
    T hT μ (fun p : ℝ × X ↦ (Q p.1 (φ p.1 p.2)).taylorComp (P p.1 p.2) n) hm C hC hbound
  refine ⟨hLp, hNorm.trans_eq ?_⟩
  dsimp [C]
  ring

end Euler.GevreyFlowLpIntegration

end

section

/-! The periodic flow displacement has simultaneous uniform and
L² Gevrey bounds. The L² estimate uses the cylinder's own Haar measure
and the differentiated equation of the constructed flow. -/

namespace Euler.SmoothCylinderFlow

open Set MeasureTheory Euler.LiftedGradientSpace Euler.CylinderCoverDescent Euler.SmoothFlowGevrey
open scoped ContDiff Interval BoundedContinuousFunction

private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] LiftTangent) :=
    inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] LiftTangent) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
private local instance (n : ℕ) : MeasurableSpace (LiftTangent [×n]→L[ℝ] LiftTangent) := borel _
private local instance (n : ℕ) : BorelSpace (LiftTangent [×n]→L[ℝ] LiftTangent) := ⟨rfl⟩
/-- The continuous `n`-multilinear maps on `LiftTangent` form a finite-dimensional space. -/
theorem finiteDimensional_liftTangentMultilinear (n : ℕ) :
    FiniteDimensional ℝ (LiftTangent [×n]→L[ℝ] LiftTangent) := by
  let J : (LiftTangent [×n]→L[ℝ] LiftTangent) →ₗ[ℝ]
      MultilinearMap ℝ (fun _ : Fin n ↦ LiftTangent) LiftTangent :=
    ContinuousMultilinearMap.toMultilinearMapLinear
  exact FiniteDimensional.of_injective J ContinuousMultilinearMap.toMultilinearMap_injective

attribute [local instance] finiteDimensional_liftTangentMultilinear

variable (P T : ℝ) [Fact (0 < P)] (hT : 0 ≤ T)
  (A : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent)
  (hA : ∀ (c : AddSubgroup.zmultiples P) (t : Icc (0 : ℝ) T) z,
    A.field t (z.1, (c : ℝ) + z.2) = A.field t z)

variable (hdiv : ∀ t x,
  LinearMap.trace ℝ LiftTangent
      (fderiv ℝ (A.field t : LiftTangent → LiftTangent) x).toLinearMap = 0)

include hA hdiv in
/-- For `BRT ≤ 1/8`, the displacement jets are in L² with a Gevrey-2 bound. -/
theorem displacementJet_memLp_and_bound (B R C S : ℝ)
    (hB : 0 ≤ B) (hR : 0 < R) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hsmall : B * R * T ≤ 1 / 8)
    (hb : ∀ n,
      letI : NormedAddCommGroup
          (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
      ‖A.jet n‖ ≤ B * R ^ n * (n.factorial : ℝ) ^ 2)
    (n : ℕ)
    (hLp : ∀ t : Icc (0 : ℝ) T, ∀ j ≤ n,
      MemLp (fun q ↦ jetSeries P (A.field t : LiftTangent → LiftTangent) q j) 2 (liftMeasure P))
    (hNorm : ∀ t : Icc (0 : ℝ) T, ∀ j ≤ n,
      (eLpNorm (fun q ↦ jetSeries P (A.field t : LiftTangent → LiftTangent) q j)
        2 (liftMeasure P)).toReal ≤ C * S ^ j * (j.factorial : ℝ) ^ 2)
    (t : Icc (0 : ℝ) T) :
    MemLp (fun q ↦ displacementJet P T hT A t q n) 2 (liftMeasure P) ∧
      (eLpNorm (fun q ↦ displacementJet P T hT A t q n) 2 (liftMeasure P)).toReal ≤
        (t : ℝ) * C * (flowRadius B R T S) ^ n * (n.factorial : ℝ) ^ 2 := by
  have hm := (compositionJet_joint_measurable P T hT A hA n).aestronglyMeasurable
    (μ := (volume.restrict (Icc 0 (t : ℝ))).prod (liftMeasure P))
  have hi := Euler.GevreyFlowLpIntegration.integrated_composition_bound (t : ℝ) t.property.1
    (liftMeasure P) (fun s ↦ forward P T hT A (projIcc 0 T hT s))
    (fun s _ ↦ forward_measurePreserving P T hT A hA hdiv (projIcc 0 T hT s))
    (fun s ↦ jetSeries P (forwardCover T hT A s))
    (fun s ↦ jetSeries P (velocityCover T hT A s)) n hm
    C (1 + B * T) (4 * R + 1) S hC (by positivity) (by positivity) hS
    (fun s _ ↦ hLp (projIcc 0 T hT s)) (fun s _ ↦ hNorm (projIcc 0 T hT s))
    (fun s _ j hj _ q ↦ forward_positive_bound T hT A B R hB hR hsmall hb j hj
      (projIcc 0 T hT s) (sectionPoint P q))
  have he : (fun q ↦ ∫ s in (0 : ℝ)..(t : ℝ), compositionJet P T hT A s q n) =
      fun q ↦ displacementJet P T hT A t q n :=
    funext (fun q ↦ (displacementJet_integral P T hT A hA t q n).symm)
  change MemLp (fun q ↦ ∫ s in (0 : ℝ)..(t : ℝ), compositionJet P T hT A s q n)
      2 (liftMeasure P) ∧
    (eLpNorm (fun q ↦ ∫ s in (0 : ℝ)..(t : ℝ), compositionJet P T hT A s q n)
      2 (liftMeasure P)).toReal ≤
          (t : ℝ) * C * (flowRadius B R T S) ^ n * (n.factorial : ℝ) ^ 2 at hi
  rwa [he] at hi

end Euler.SmoothCylinderFlow

end
