/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Mean.Coefficients.PathJets
import Euler.Transverse.Forward.CoefficientGevrey

public import Euler.Transverse.Source.ForwardCoefficient
public import Euler.Analysis.Cylinder.Lp.Rectangular.Regularity

/-!
# Projected forcing and physical velocity on cylinder L²

The projected forcing uses the constructed Gram left inverse. The physical
velocity uses the frame. Both preserve the closed spatial support,
mixed-orbit smoothness, and the external-word radius at fixed Hq.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.SourceCylinderForcing

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.SourceForwardCoefficient
  Euler.LpCylinderTranslation Euler.LpCylinderPaths Euler.LpCylinderRectangular Euler.Gevrey
  Euler.ParameterWordGevrey Euler.TimeLpGramGevrey Euler.TransverseForwardCoefficientGevrey
open scoped BoundedContinuousFunction ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {K U E ι : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
  (S : Set ℝ^3) (hS : MeasurableSet S)
  (Q : SmoothTimeField K ℝ^3 (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Q.field t x v‖ ^ 2)

/-- The projected forcing on the supported cylinder. -/
@[expose] def projectedForcing (f : C(K, Supported period E S hS)) : C(K,Supported period U S hS) :=
  supportedMultiplierMap period S hS (sourceForcing Q c hc hQ) f

/-- The physical velocity associated with the coordinate field. -/
@[expose] def physicalVelocity (u : C(K, Supported period U S hS)) : C(K,Supported period E S hS) :=
  supportedMultiplierMap period S hS Q.field u

/-- The projected forcing inherits a smooth translation orbit from the forcing. -/
theorem projectedForcing_contDiff (f : C(K, Supported period E S hS))
    (hf :
      ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a (includePath period S hS f))) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a
      (includePath period S hS (projectedForcing period S hS Q c hc hQ f))) :=
  supported_product_orbit_contDiff period (sourceForcing Q c hc hQ)
    (sourceForcing_translation_contDiff Q c hc hQ) S hS f hf

omit [CompleteSpace U] [CompleteSpace E] in
/-- The physical velocity inherits a smooth translation orbit from the coordinates. -/
theorem physicalVelocity_contDiff (u : C(K, Supported period U S hS))
    (hu :
      ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a (includePath period S hS u))) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a
      (includePath period S hS (physicalVelocity period S hS Q u))) :=
  supported_product_orbit_contDiff period Q.field Q.translation_contDiff S hS u hu

/-- The projected forcing costs an explicit coefficient polynomial and keeps the radius and
shift of the forcing. -/
theorem projectedForcing_block_bound
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (f : C(K, Supported period E S hS))
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a (includePath period S hS f)))
    (Rc C Ri R D : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hRi : 2*gramCost c C 1*(Rc+1) ≤ Ri)
    (hR : sobolevCoefficientRadius ι (4*Ri) ≤ R)
    (hbQ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q.field t : ℝ^3 → U →L[ℝ] E) x‖ ≤ C*majorant Rc 0 n)
    (d : ℕ) (hbf : ∀ n, block directions q
      (fun a : LiftTangent ↦ pathTranslate period a (includePath period S hS f)) n 0 ≤ D *
      majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent ↦ pathTranslate period a
      (includePath period S hS (projectedForcing period S hS Q c hc hQ f))) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q (4*Ri) (3*Ri*C)*D)*majorant R d n := by
  obtain ⟨hRi₀,-⟩ := inverseRadius_bounds c C Rc Ri hc hRc hRi
  change block directions q (fun a : LiftTangent ↦ pathTranslate period a
    (includePath period S hS (supportedMultiplierMap period S hS (sourceForcing Q c hc hQ) f))) n
        0 ≤ _
  rw [include_supportedMultiplier]
  exact product_orbit_block_bound period (sourceForcing Q c hc hQ)
    (sourceForcing_translation_contDiff Q c hc hQ) directions hd q (includePath period S hS f) hf
    (4*Ri) (3*Ri*C) R D (by positivity) (by positivity) hD hR
    (sourceForcing_translation_bound Q c hc hQ Rc C Ri hRc hC hRi hbQ) d hbf n

omit [CompleteSpace U] [CompleteSpace E] in
/-- Reconstruction by the physical frame also preserves the same external radius. -/
theorem physicalVelocity_block_bound
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (u : C(K, Supported period U S hS))
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a (includePath period S hS u)))
    (Rc C R D : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius ι Rc ≤ R)
    (hbQ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q.field t : ℝ^3 → U →L[ℝ] E) x‖ ≤ C*majorant Rc 0 n)
    (d : ℕ) (hbu : ∀ n, block directions q
      (fun a : LiftTangent ↦ pathTranslate period a (includePath period S hS u)) n 0 ≤ D *
      majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent ↦ pathTranslate period a
      (includePath period S hS (physicalVelocity period S hS Q u))) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc C*D)*majorant R d n := by
  change block directions q (fun a : LiftTangent ↦ pathTranslate period a
    (includePath period S hS (supportedMultiplierMap period S hS Q.field u))) n 0 ≤ _
  rw [include_supportedMultiplier]
  exact product_orbit_block_bound period Q.field Q.translation_contDiff directions hd q
    (includePath period S hS u) hu Rc C R D hRc hC hD hR
    (fun j a ↦ Q.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hC (majorant_nonneg Rc hRc 0 j)) (hbQ j) a) d hbu n

end Euler.SourceCylinderForcing
