module

public import BoussinesqBlowup.Boundary.Stability.ModeIntegrals
public import Upstream.PDEAtlas.Analysis.Approximation.AffineTransportCell

/-!
# Signed nodal values for the corrected mode

## Motivation
Which nodal expression is the physical derivative of the corrected strain flow?

## The idea
Match the response, its two first derivatives and the cutoff to the spatial jet of the same
mode. The affine transport formula then gives the physical value. In the horizontal derivative
of the vorticity component the bare first derivative cancels. Apply the four-corner estimate
to this derivative itself, with the pure curvatures of the corrected field.

## Main results
* `strainFlowTerm_eq_cellJet` (all): the signed nodal expression is the physical component.
* `strainFlowTerm_omega_cellSlope` (all): a closed-cell derivative and its corner price.

## Relations
Uses `strainFlowTerm_component_eq` and `PDE.Analysis.Approximation.IsRectJet.affineTransport`.
The resulting horizontal derivative is the input to the direct weighted-mode price.

## What stays open
The underlying spline enclosures and the identity of the aggregate used in the signed margin.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE PDE.Analysis.Approximation Set

/-- Identifying the value and the two first jets of the actual response fixes the sign and
coefficient of each directional term, including the localized origin-jet subtraction. -/
theorem strainFlowTerm_eq_cellJet (modes : PerturbationState) (component : Fin 3)
    (field correction : ℕ → ℕ → ℝ → ℝ → ℝ) (u v : ℝ)
    (hval : field 0 0 u v = modes.component component !₂[u, v])
    (hdx : field 1 0 u v = partialDerivWithin 0 (modes.component component) {y | 0 ≤ y 1} !₂[u, v])
    (hdy : field 0 1 u v = partialDerivWithin 1 (modes.component component) {y | 0 ≤ y 1} !₂[u, v])
    (hc : correction 0 0 u v = (nonlinearRange component).component component !₂[u, v]) :
    (strainFlowTerm modes).component component !₂[u, v] =
      affineTransportJet (![1, 1, 3] component) (-1) 1
        (originJetScalar component (modes.component component)) field correction 0 0 u v := by
  rw [strainFlowTerm_component_eq]
  simp [strainFlowScalar, affineTransportJet, hval, hdx, hdy, hc, sub_eq_add_neg]

/-- Interpolate the horizontal vorticity derivative, not the vorticity. The fourth spatial
derivatives of the raw response enter its two curvature prices; nothing is inferred from an
absolute height bound alone. The derivative is one-sided at a cell edge. -/
theorem strainFlowTerm_omega_cellSlope (modes : PerturbationState)
    {field correction : ℕ → ℕ → ℝ → ℝ → ℝ} {left right bottom top u v cap curvX curvY : ℝ}
    (hf : IsRectJet field left right bottom top 4)
    (hg : IsRectJet correction left right bottom top 3)
    (hu : u ∈ Icc left right) (hv : v ∈ Icc bottom top) :
    let κ := originJetScalar 0 modes.omega
    let jet := affineTransportJet 1 (-1) 1 κ field correction
    let slope := -u * field 2 0 u v + v * field 1 1 u v - κ * correction 1 0 u v
    (∀ z ∈ Icc left right, (strainFlowTerm modes).omega !₂[z, v] = jet 0 0 z v) →
    (∀ z ∈ Icc left right, ∀ w ∈ Icc bottom top, |jet 3 0 z w| ≤ curvX) →
    (∀ z ∈ Icc left right, ∀ w ∈ Icc bottom top, |jet 1 2 z w| ≤ curvY) →
    |jet 1 0 left bottom| ≤ cap → |jet 1 0 left top| ≤ cap →
    |jet 1 0 right bottom| ≤ cap → |jet 1 0 right top| ≤ cap →
    HasDerivWithinAt (fun z ↦ (strainFlowTerm modes).omega !₂[z, v]) slope (Icc left right) u ∧
      |slope| ≤ cap + curvX * (right - left) ^ 2 / 8 + curvY * (top - bottom) ^ 2 / 8 := by
  intro κ jet slope hmode hcx hcy hll hlr hrl hrr
  have hjet : IsRectJet jet left right bottom top 3 := hf.affineTransport hg 1 (-1) 1 κ
  have heq : jet 1 0 u v = slope := by simp [jet, affineTransportJet, slope]
  rw [← heq]
  exact ⟨(hjet.dx 0 0 (by decide) u hu v hv).congr_of_mem hmode hu,
    hjet.abs_le_corner_price (i := 1) (j := 0) (by decide) hcx hcy hll hlr hrl hrr hu hv⟩

end Boussinesq.BoundaryBlowup
