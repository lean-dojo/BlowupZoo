/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.PanelArithmetic
public import DeGregorio.Certificates.Residual.Panels.Curvature
public import CAS.Analysis.Approximation.Splines.HermiteRational
public import CAS.Continuum.Interval.Rational.TranslatedLogPanel
public import CAS.Continuum.Interval.Rational.DyadicHull
public import DeGregorio.Certificates.SlopeResidual.Global
public import DeGregorio.Profiles.Reconstruction.Signs

/-!
# Absolute log-panel enclosures for the rational candidate

The global certificate identifies the candidate's values with the complete binary64
smoothing replay. The mesh is the exact paper mesh, and the candidate slopes keep
their exact rational values.
-/

@[expose] public section

open CAS.Splines.HermiteSlopeSystem CAS.Numerics

open PDE.Analysis CAS.Splines CAS.Continuum
open CAS.Analysis
open RationalInterval

open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

/-- The rational left endpoint decodes to the exact paper mesh. -/
theorem panelLeftQ_cast (i : Fin 8000) : (panelLeftQ i : ℝ) = referenceMesh.panelLeft i := by
  simp [panelLeftQ, referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.knot]

/-- The rational right endpoint decodes to the exact paper mesh. -/
theorem panelRightQ_cast (i : Fin 8000) : (panelRightQ i : ℝ) = referenceMesh.panelRight i := by
  simp [panelRightQ, referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot]

/-- The rational candidate values are the values of the replayed input profile. -/
private theorem candidateValueQ_cast (i : Fin 8001) :
    (candidateValueQ i : ℝ) = (referenceInput GlobalReplay.candidateSlopes).value i := by
  change (candidateValueQ i : ℝ) =
    FloatLib.Floats.Formats.BinaryInterchange.Model.toReal (smoothedProfile 30 i)
  rw [GlobalReplay.all_values_eq]
  simp only [candidateValueQ, GlobalReplay.certifiedValues, realVector, rationalVector,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]

/-- Exact rational decoding of each candidate slope. -/
theorem candidateSlopeQ_cast (i : Fin 8001) :
    (candidateSlopeQ i : ℝ) = GlobalReplay.candidateSlopes i := by
  simp only [candidateSlopeQ, GlobalReplay.candidateSlopes, realVector, rationalVector,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]

/-- The candidate panel is exactly the polynomial used by the rational evaluator. -/
private theorem candidateProfilePanel_eq_hermite (i : Fin 8000) :
    profilePanel GlobalReplay.candidateSlopes i =
      hermitePolynomial (panelLeftQ i) ((1 / 800 : ℚ) : ℝ)
        (candidateValueQ i.castSucc) (candidateValueQ i.succ)
        (candidateSlopeQ i.castSucc) (candidateSlopeQ i.succ) := by
  rw [panelLeftQ_cast, candidateValueQ_cast, candidateValueQ_cast,
    candidateSlopeQ_cast, candidateSlopeQ_cast]
  change hermitePolynomial _ (referenceMesh.panelRight i - referenceMesh.panelLeft i) _ _ _ _ = _
  rw [referenceMesh_panel_width]
  norm_num
  rfl

/-- All polynomial jets of the candidate have the executable coefficient representation. -/
theorem candidatePanelCoefficients_sound (k : ℕ) (i : Fin 8000) (x : ℚ) (y : ℝ) :
    (Polynomial.derivative^[k] (profilePanel GlobalReplay.candidateSlopes i)).eval y =
      ∑ j : Fin 4, ((differentiateCubicCoefficients^[k]
        (candidatePanelCoefficients i x)) j : ℝ) * (y - (x : ℝ)) ^ j.val := by
  apply iterate_derivative_eval_translated
  intro z
  rw [candidateProfilePanel_eq_hermite]
  exact hermitePolynomial_eval_translated _ _ _ _ _ _ _ (by norm_num) z

/-- The executable interval encloses the candidate panel integral,
including singularities. -/
theorem candidatePanelInterval_sound (bits terms k : ℕ) (i : Fin 8000) (x : ℚ) :
    (candidatePanelInterval bits terms k i x).MemReal
      (polynomialLogPanel (Polynomial.derivative^[k]
          (profilePanel GlobalReplay.candidateSlopes i))
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x) := by
  rw [← panelLeftQ_cast, ← panelRightQ_cast]
  apply dyadicHull_sound
  apply translatedLogPanelInterval_sound
  · intro j
    exact memReal_const _
  · exact candidatePanelCoefficients_sound k i x

end DeGregorio.Certificates.Residual
