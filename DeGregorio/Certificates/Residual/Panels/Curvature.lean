/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Panels.Velocity
public import PDE.Analysis.Fourier.HilbertTransform.LogPotential.SlopeJump

/-!
# Curvature of the Hermite velocity, including the support endpoint jump

The candidate need only share its nodal slopes. No exact C² slope equation is used.
Away from the reflected knots, the second derivative of its Hilbert velocity
is the reflected second-polynomial log sum plus the outer slope logarithm.
-/

@[expose] public section

noncomputable section

open PDE.Analysis CAS.Splines
open CAS.Analysis

open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

/-- Differentiate the PV using the finite panel identity and shared first jets. -/
theorem hasDerivAt_hilbertPV_interpolatedProfile (slopes : Fin 8001 → ℝ) (x : ℝ)
    (hx : ∀ k, x ≠ referenceMesh.knot k) (hneg : ∀ k, -x ≠ referenceMesh.knot k) :
    HasDerivAt (hilbertPV (interpolatedProfile slopes))
      (Real.pi⁻¹ *
        ((∑ i : Fin 8000,
            (polynomialLogPanel (profilePanel slopes i).derivative.derivative
                (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x -
              polynomialLogPanel (profilePanel slopes i).derivative.derivative
                (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x))) +
          slopes (Fin.last 8000) * (Real.log (x + 10) - Real.log (x - 10)))) x := by
  have hp (i : Fin 8000) : (profilePanel slopes i).derivative.natDegree ≤ 2 :=
    (profilePanel slopes i).natDegree_derivative_le.trans
      (Nat.sub_le_sub_right (((referenceInput slopes).polynomialData referenceMesh).degree_le i) 1)
  have hl (i : Fin 8000) :
      (profilePanel slopes i).derivative.eval (referenceMesh.panelLeft i) =
        slopes i.castSucc := by
    change polynomialJet 1 (((referenceInput slopes).polynomialData referenceMesh).piece i)
      (referenceMesh.panelLeft i) = (referenceInput slopes).slope i.castSucc
    exact (referenceInput slopes).slope_left referenceMesh i
  have hr (i : Fin 8000) :
      (profilePanel slopes i).derivative.eval (referenceMesh.panelRight i) =
        slopes i.succ := by
    change polynomialJet 1 (((referenceInput slopes).polynomialData referenceMesh).piece i)
      (referenceMesh.panelRight i) = (referenceInput slopes).slope i.succ
    exact (referenceInput slopes).slope_right referenceMesh i
  have h := (hasDerivAt_even_mesh_log_sum referenceMesh
    (fun i ↦ (profilePanel slopes i).derivative) slopes hp referenceMesh_endpoints.1
    hl hr x hx hneg).const_mul Real.pi⁻¹
  have heq : hilbertPV (interpolatedProfile slopes) =
      fun z ↦ Real.pi⁻¹ * ∑ i : Fin 8000,
        (polynomialLogPanel (profilePanel slopes i).derivative
            (referenceMesh.panelLeft i) (referenceMesh.panelRight i) z +
          polynomialLogPanel (profilePanel slopes i).derivative
            (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-z)) :=
    funext (hilbertPV_interpolatedProfile_eq_panels slopes)
  rw [heq]
  simpa only [referenceMesh_endpoints.2] using h

end DeGregorio.Certificates.Residual
