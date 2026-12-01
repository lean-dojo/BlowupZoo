/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Panels.Curvature
public import PDE.Analysis.Calculus.Deriv.CountableExceptionalSet

/-!
# Interior curvature of the reference Hilbert velocity

The panel curvature expression is continuous across every interior knot: its
singular terms are integrals of polynomials against a logarithm. The fundamental
theorem of calculus off a countable set therefore removes the knot exclusions
from the existing derivative formula. Only the two support endpoints remain
excluded; their slope jumps can produce logarithmic curvature singularities.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open CAS.Analysis
open scoped Topology

namespace DeGregorio.Profiles

open PDE.Analysis.Calculus Certificates.Residual

/-- The reference velocity has an ordinary second derivative at every point
strictly between its support endpoints, including all spline knots. Shared
first jets suffice; no exact second-jet or numerical certificate is needed. -/
theorem differentiableAt_deriv_interpolatedVelocity (slopes : Fin 8001 → ℝ)
    {x : ℝ} (hx : x ∈ Ioo (-10) 10) :
    DifferentiableAt ℝ (deriv (interpolatedVelocity slopes)) x := by
  let d : ℝ → ℝ := fun z ↦ Real.pi⁻¹ *
    ((∑ i : Fin 8000,
      (polynomialLogPanel (profilePanel slopes i).derivative.derivative
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) z -
        polynomialLogPanel (profilePanel slopes i).derivative.derivative
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-z))) +
      slopes (Fin.last 8000) * (Real.log (z + 10) - Real.log (z - 10)))
  have hp (i : Fin 8000) : (profilePanel slopes i).derivative.derivative.natDegree ≤ 2 :=
    (profilePanel slopes i).derivative.natDegree_derivative_le.trans
      ((Nat.sub_le _ _).trans ((profilePanel slopes i).natDegree_derivative_le.trans
        (Nat.sub_le_sub_right (((referenceInput slopes).polynomialData
          referenceMesh).degree_le i) 1)))
  have hd : ContinuousOn d (Ioo (-10) 10) := by
    intro z hz
    have hpanel (i : Fin 8000) := continuous_polynomialLogPanel
      (profilePanel slopes i).derivative.derivative (hp i)
      (referenceMesh.panelLeft i) (referenceMesh.panelRight i)
    have hsum : Continuous (fun z ↦ ∑ i : Fin 8000,
        (polynomialLogPanel (profilePanel slopes i).derivative.derivative
            (referenceMesh.panelLeft i) (referenceMesh.panelRight i) z -
          polynomialLogPanel (profilePanel slopes i).derivative.derivative
            (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-z))) := by
      exact continuous_finsetSum _ fun i _ ↦ (hpanel i).sub ((hpanel i).comp continuous_neg)
    have hm : z - 10 ≠ 0 := sub_ne_zero.mpr hz.2.ne
    have hplus : z + 10 ≠ 0 := by linarith [hz.1]
    exact (hsum.continuousAt.add (continuousAt_const.mul
      (((continuousAt_id.add continuousAt_const).log hplus).sub
        ((continuousAt_id.sub continuousAt_const).log hm)))).const_mul
          Real.pi⁻¹ |>.continuousWithinAt
  have hf := continuous_hilbertPV_of_lipschitzWith_compactSupport
    (exists_lipschitzWith_interpolatedProfile slopes).choose_spec
    (hasCompactSupport_interpolatedProfile slopes)
  have hdiffer : HasDerivAt (hilbertPV (interpolatedProfile slopes)) (d x) x := by
    apply hasDerivAt_on_Ioo_of_off_countable
      ((countable_range referenceMesh.knot).union
        (countable_range (fun k ↦ -referenceMesh.knot k))) hf.continuousOn hd _ hx
    intro z hz
    apply hasDerivAt_hilbertPV_interpolatedProfile
    · intro k hk
      exact hz.2 (Or.inl ⟨k, hk.symm⟩)
    · intro k hk
      apply hz.2 (Or.inr ⟨k, ?_⟩)
      linarith
  have he : deriv (interpolatedVelocity slopes) = hilbertPV (interpolatedProfile slopes) :=
    funext fun z ↦ (hasDerivAt_interpolatedVelocity slopes z).deriv
  rw [he]
  exact hdiffer.differentiableAt

end DeGregorio.Profiles
