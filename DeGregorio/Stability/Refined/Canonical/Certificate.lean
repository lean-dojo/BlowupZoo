/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.EvolvedSpatial.Energy
public import DeGregorio.Stability.Refined.Canonical.BoundaryWeight
public import DeGregorio.Stability.Refined.Canonical.DensityBounds
public import DeGregorio.Stability.Refined.Canonical.GramBounds
public import DeGregorio.Stability.Refined.Canonical.NodalBounds
public import DeGregorio.Stability.Refined.Canonical.NumeratorDomains
public import DeGregorio.Stability.Refined.Canonical.OriginMargin
public import DeGregorio.Stability.Refined.Canonical.RightMargin

/-!
# The canonical refined derivative certificate

The fixed canonical profile satisfies all seven conditions for the refined
derivative estimate. The comparison margins and nodal monotonicity use the
velocity curvature; the density, positive reserve, six vector domains,
and signed Gram trace are supplied by their canonical bounds.

## How it works

Lemma 4.2 of Chen, Hou and Huang, proved as Lemma 8.1 of their supplementary material, bounds the
weighted `H¹` production by `-0.25 ⟨ω_x², ψ⟩ + 7.5 ⟨ω², φ⟩`. Their proof needs the damping bound
`S₁ < -0.25` of (8.28), the reserve `S₃ = 7.5 - S₂` of (8.29), and `C* < 1` for the boundary form
(8.25), which they check through the Schatten bound (8.27) with `p = 4`. Four fields of
`EvolvedSpatial.RefinedCertificate` are these inputs: `density_bound` is `S₁ ψ ≤ -ψ/4`, `weight_pos`
is `S₃ φ > 0`, `vectors` puts the six vectors of (8.23) in `L²`, and `trace_lt` is `tr(X⁴) < 16`.

The seven inputs come from `NodalBounds` (nodal monotonicity), `OriginMargin` and `RightMargin`
(the two comparison margins), `DensityBounds` (the derivative density with its endpoint
collars), `BoundaryWeight` (the positive boundary reserve), `NumeratorDomains` (the six
square-integrable moment vectors) and `GramBounds` with `GramTrace` (the signed Gram trace).
The Gram calculation covers 1026 regular cells, each with six numerator intervals and one
reciprocal-reserve interval at scale `2⁻⁴⁰`, proposed in `GramSums/candidates.json` and read
by `GramData`. `GramChecks` checks every cell, `GramSums` adds the recorded endpoints in exact
integer arithmetic, and the fourth trace comes out below `49/5`, under the `16` the
certificate needs. A numerical inequality enters only after an analytic soundness theorem
extends the cell check to the whole cell.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4.1, Lemma 4.2; supplementary material, Section 8, Lemma 8.1 and equations
  (8.22) to (8.29).
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

/-- The canonical refined certificate, with all fixed conditions discharged. -/
theorem refined_certificate : EvolvedSpatial.RefinedCertificate where
  nodal_mono := nodal_mono
  origin_margin := origin_margin
  right_margin := right_margin
  density_bound := fun _ hx ↦ derivativeDensity_le hx
  weight_pos := ae_boundaryWeight_pos
  vectors := memLp_numerators_div_sqrt_boundaryWeight
  trace_lt := lt_trans trace_pairedMomentMatrix_four_lt (by norm_num)

end DeGregorio.Stability.Refined.Canonical
