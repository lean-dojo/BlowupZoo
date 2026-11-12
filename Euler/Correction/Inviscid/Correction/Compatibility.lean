/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Restriction.Source
public import Euler.Correction.Inviscid.Correction.Uniqueness

/-!
# Inviscid corrections agree across Sobolev levels

The correction `e` of Lemma 3.3 is constructed at each finite Sobolev order `q`, and the proof in
§3.6 identifies the solutions built with different derivative cutoffs by uniqueness at the lowest
order. Restricting the inviscid correction equation, (3.51) with `ν = 0`, from order `q + 1` to
order `q` gives the equation at order `q`, so corrections at compatible levels agree.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6: Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

section

noncomputable section

namespace Euler.InviscidCorrectionRestriction

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.CorrectionOperators Euler.SobolevCoefficientPressure
  Euler.CorrectionLowerData Euler.CorrectionSourceRestriction Euler.QuadraticSource
  Euler.VolterraConvolution Euler.CorrectionStabilityBudget Euler.InviscidCorrectionUniqueness

variable (period : ℝ) [Fact (0 < period)]

/-- The inviscid equation is preserved by lowering the Sobolev order. -/
theorem inviscid_equation_restrict {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t ↦ coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t ↦ coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ i t)))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period ((q + 1) + 1)))
    (hu : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r ↦ value period (extendPath T hT u r))
        (value period ((D.coefficients period (by omega : 6 ≤ q + 1)).apply
          ⟨t, ht.1.le, ht.2.le⟩ (u ⟨t, ht.1.le, ht.2.le⟩))) t)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r ↦ value period (extendPath T hT
      ((truncateOperator period (q + 1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u) r))
      (value period (((lowerData period D KG KL KQ hG hL hQ).coefficients period hq).apply
        ⟨t, ht.1.le, ht.2.le⟩ (truncateOperator period (q + 1) (u ⟨t, ht.1.le, ht.2.le⟩)))) t := by
  have hs := congrArg (value period (q := q))
    (truncate_source period hq D KG KL KQ hG hL hQ ⟨t, ht.1.le, ht.2.le⟩ (u ⟨t, ht.1.le, ht.2.le⟩))
  rw [value_truncateOperator] at hs
  exact (hu t ht).congr_deriv hs

end Euler.InviscidCorrectionRestriction

end

end

section

noncomputable section

namespace Euler.InviscidCorrectionCompatibility

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.CorrectionOperators Euler.SobolevCoefficientPressure
  Euler.CorrectionLowerData Euler.CorrectionSourceRestriction Euler.QuadraticSource
  Euler.VolterraConvolution Euler.CorrectionStabilityBudget Euler.InviscidCorrectionUniqueness

variable (period : ℝ) [Fact (0 < period)]

/-- Inviscid corrections constructed at neighboring Sobolev orders coincide after restriction. -/
theorem inviscid_corrections_compatible {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t ↦ coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t ↦ coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ i t)))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period ((q + 1) + 1)))
    (hu : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r ↦ value period (extendPath T hT u r))
        (value period ((D.coefficients period (by omega : 6 ≤ q + 1)).apply
          ⟨t, ht.1.le, ht.2.le⟩ (u ⟨t, ht.1.le, ht.2.le⟩))) t)
    (B : StabilityBudget period hT (lowerData period D KG KL KQ hG hL hQ))
    (v : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hv : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r ↦ value period (extendPath T hT v r))
        (value period (((lowerData period D KG KL KQ hG hL hQ).coefficients period hq).apply
          ⟨t, ht.1.le, ht.2.le⟩ (v ⟨t, ht.1.le, ht.2.le⟩))) t)
    (hi : truncateOperator period (q + 1) (u ⟨0, le_rfl, hT⟩) = v ⟨0, le_rfl, hT⟩)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hud : ∀ t, value period (u t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hvd : ∀ t, value period (v t) ∈ divergenceFreeSpace period D.κ D.direction) :
    (truncateOperator period (q + 1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u = v := by
  let w := (truncateOperator period (q + 1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u
  apply inviscid_correction_unique period hq T hT (lowerData period D KG KL KQ hG hL hQ) B w v hi
  · exact Euler.InviscidCorrectionRestriction.inviscid_equation_restrict period hq T hT
      D KG KL KQ hG
        hL hQ u hu
  · exact hv
  · exact hz
  · exact hud
  · exact hvd

end Euler.InviscidCorrectionCompatibility

end

end
