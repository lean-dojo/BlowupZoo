/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Translation.PeriodicFlow
import Euler.Analysis.Smooth.Flow.Geometry.Volume
public import Euler.Analysis.Cylinder.Cover.Descent.Jets
public import Euler.Analysis.Smooth.Flow.Derivatives.Jets

/-!
# The periodic flow on the cylinder

A smooth divergence-free velocity on the cover, periodic in the last variable, has a flow that
commutes with the deck translations and descends to the cylinder. The descended forward and backward
maps are jointly continuous, mutually inverse and preserve the cylinder measure. The displacement
jets on the cylinder are time integrals of the Taylor compositions of the velocity with the flow.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

section

namespace Euler.SmoothCylinderFlow

open Set MeasureTheory Euler.LiftedGradientSpace Euler.SmoothBanachFlow

private local instance : Measure.IsAddHaarMeasure (volume : Measure LiftTangent) := by
  change Measure.IsAddHaarMeasure ((volume : Measure (ℝ^3)).prod (volume : Measure ℝ))
  infer_instance

variable (P T : ℝ) [Fact (0 < P)] (hT : 0 ≤ T)
  (A : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent)
  (hA : ∀ (c : AddSubgroup.zmultiples P) (t : Icc (0 : ℝ) T) z,
    A.field t (z.1, (c : ℝ) + z.2) = A.field t z)

include hA in
omit [Fact (0 < P)] in
/-- The velocity is periodic in the cylinder variable. -/
theorem velocity_deck (c : AddSubgroup.zmultiples P) (t : ℝ) (z : LiftTangent) :
    (flowData T hT A).velocity t (z.1, (c : ℝ) + z.2) = (flowData T hT A).velocity t z :=
  hA c (projIcc 0 T hT t) z

/-- The forward flow on the cylinder. -/
@[expose] def forward (t : ℝ) : LiftDomain P → LiftDomain P :=
  Euler.CylinderPeriodicFlow.flow P (flowData T hT A) 0 t

variable (hdiv : ∀ t x,
  LinearMap.trace ℝ LiftTangent
      (fderiv ℝ (A.field t : LiftTangent → LiftTangent) x).toLinearMap = 0)

include hA hdiv in
/-- The forward flow preserves the cylinder measure. -/
theorem forward_measurePreserving (t : Icc (0 : ℝ) T) :
    MeasurePreserving (forward P T hT A t) (liftMeasure P) (liftMeasure P) :=
  Euler.CylinderPeriodicFlow.flow_measurePreserving P (flowData T hT A)
      (velocity_deck P T hT A hA) 0 t
    (Euler.SmoothBanachFlow.forward_measurePreserving T hT A hdiv volume t)

end Euler.SmoothCylinderFlow

end

section

/-! Periodic displacement jets and their differentiated integral equation. The displacement
`z ↦ forwardCover t z - z` of the cover flow is periodic (`coverDisplacement_deck`). Its jets at
the section points of the cylinder (`displacementJet`) are the time integrals of the Taylor
compositions of the velocity with the flow (`displacementJet_integral`). -/

namespace Euler.SmoothCylinderFlow

open Set MeasureTheory Euler.LiftedGradientSpace Euler.CylinderCoverDescent
  Euler.SmoothBanachFlow Euler.FinitePathTensor Euler.VolterraConvolution
open scoped ContDiff Interval

private local instance (n : ℕ) : MeasurableSpace (LiftTangent [×n]→L[ℝ] LiftTangent) := borel _
private local instance (n : ℕ) : BorelSpace (LiftTangent [×n]→L[ℝ] LiftTangent) := ⟨rfl⟩

variable (P T : ℝ) [Fact (0 < P)] (hT : 0 ≤ T)
  (A : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent)
  (hA : ∀ (c : AddSubgroup.zmultiples P) (t : Icc (0 : ℝ) T) z,
    A.field t (z.1, (c : ℝ) + z.2) = A.field t z)

/-- The velocity on the cover, clamped in time. -/
@[expose] def velocityCover (t : ℝ) : LiftTangent → LiftTangent := A.field (projIcc 0 T hT t)

/-- The forward flow on the cover, clamped in time. -/
@[expose] def forwardCover (t : ℝ) : LiftTangent → LiftTangent :=
  (flowData T hT A).forward (projIcc 0 T hT t)

include hA in
omit [Fact (0 < P)] in
/-- The cover flow commutes with deck translations. -/
private theorem forwardCover_deck (t : ℝ) (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    forwardCover T hT A t (z.1, (c : ℝ) + z.2) =
      ((forwardCover T hT A t z).1, (c : ℝ) + (forwardCover T hT A t z).2) :=
  Euler.CylinderPeriodicFlow.flow_deck P (flowData T hT A) (velocity_deck P T hT A hA)
    0 (projIcc 0 T hT t) c z

include hA in
omit [Fact (0 < P)] in
/-- The cover displacement is periodic. -/
theorem coverDisplacement_deck (t : ℝ) (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    Euler.SmoothBanachFlow.displacement T hT A t (z.1, (c : ℝ) + z.2) =
      Euler.SmoothBanachFlow.displacement T hT A t z := by
  change forwardCover T hT A t (z.1, (c : ℝ) + z.2) - (z.1, (c : ℝ) + z.2) =
    forwardCover T hT A t z - z
  rw [forwardCover_deck P T hT A hA]
  apply Prod.ext <;> simp

/-- The `n`-th jet of the displacement at a point of the cylinder. -/
@[expose]
def displacementJet (t : ℝ) (q : LiftDomain P) (n : ℕ) : LiftTangent [×n]→L[ℝ] LiftTangent :=
  jetSeries P (Euler.SmoothBanachFlow.displacement T hT A t) q n

/-- The `n`-th jet of the velocity composed with the flow, as a Taylor composition. -/
@[expose]
def compositionJet (t : ℝ) (q : LiftDomain P) (n : ℕ) : LiftTangent [×n]→L[ℝ] LiftTangent :=
  (jetSeries P (velocityCover T hT A t) (forward P T hT A (projIcc 0 T hT t) q)).taylorComp
    (jetSeries P (forwardCover T hT A t) q) n

include hA in
/-- The composition jet is the iterated derivative of the composed map. -/
private theorem compositionJet_eq (t : ℝ) (q : LiftDomain P) (n : ℕ) :
    compositionJet P T hT A t q n =
      iteratedFDeriv ℝ n (velocityCover T hT A t ∘ forwardCover T hT A t) (sectionPoint P q) := by
  exact (jetSeries_comp P (velocityCover T hT A t)
    (fun c z ↦ hA c (projIcc 0 T hT t) z) (forwardCover T hT A t)
    (A.smooth _) (forward_contDiff T hT A _) q n).symm

include hA in
/-- The composition jet is the velocity jet path along the trajectory. -/
private theorem compositionJet_path (t : ℝ) (q : LiftDomain P) (n : ℕ) :
    compositionJet P T hT A t q n =
      extendPath T hT (velocityJetPath T hT A n (sectionPoint P q)) t := by
  rw [compositionJet_eq P T hT A hA]
  exact (velocityJetPath_apply T hT A n (sectionPoint P q) (projIcc 0 T hT t)).symm

/-- The displacement jet is the displacement jet path along the trajectory. -/
private theorem displacementJet_path (t : ℝ) (q : LiftDomain P) (n : ℕ) :
    displacementJet P T hT A t q n =
      extendPath T hT (displacementJetPath T hT A n (sectionPoint P q)) t :=
  (displacementJetPath_apply T hT A n (sectionPoint P q) t).symm

include hA in
/-- The displacement jets are the time integrals of the composition jets. -/
theorem displacementJet_integral (t : Icc (0 : ℝ) T) (q : LiftDomain P) (n : ℕ) :
    displacementJet P T hT A t q n = ∫ s in (0 : ℝ)..(t : ℝ), compositionJet P T hT A s q n := by
  rw [displacementJet_path, displacementJetPath_integral]
  simp only [extendPath, projIcc_of_mem hT t.property, Euler.ContinuousTimeIntegral.integral_apply,
    Euler.ContinuousTimeIntegral.realIntegral]
  apply intervalIntegral.integral_congr
  intro s _
  exact (compositionJet_path P T hT A hA s q n).symm

omit [Fact (0 < P)] in
/-- The velocity jet paths are continuous in the label. -/
private theorem velocityJetPath_label_continuous (n : ℕ) :
    Continuous (velocityJetPath T hT A n) :=
  (tensorPathMap n).continuous.comp
    (ContDiff.continuous_iteratedFDeriv (by simp) (velocityFamily_contDiff T hT A))

include hA in
/-- The composition jets are jointly measurable in time and position. -/
theorem compositionJet_joint_measurable (n : ℕ) :
    letI : MeasurableSpace (LiftTangent [×n]→L[ℝ] LiftTangent) := borel _
    Measurable (fun z : ℝ × LiftDomain P ↦ compositionJet P T hT A z.1 z.2 n) := by
  have hc : Continuous (fun z : ℝ × LiftTangent ↦
      extendPath T hT (velocityJetPath T hT A n z.2) z.1) :=
    ((velocityJetPath_label_continuous T hT A n).comp continuous_snd).eval
      (continuous_projIcc.comp continuous_fst)
  have hm := hc.measurable.comp (measurable_fst.prodMk
    ((sectionPoint_measurable P).comp measurable_snd))
  simpa only [compositionJet_path P T hT A hA, Function.comp_def] using hm

end Euler.SmoothCylinderFlow

end
