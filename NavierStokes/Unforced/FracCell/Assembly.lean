/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StClauses

/-!
# From a fractional cell certificate to a steady fractional certificate, given six clauses

## Motivation

The fractional chain passes from a cell certificate (`IsFracCell α c`) to the steady
certificate of the folder `FracCert` (`IsFracCert`), which gives a rotating profile. Most
clauses of the steady certificate are clauses of the cell certificate. Six are not: they are
statements about every perturbation. This module does the bookkeeping. It takes the six
clauses as hypotheses and copies the rest. It serves the analogue with fractional dissipation
(question `unforced`).

## The idea

The certificate data of a cell certificate are `c.toCertData α`: the data of `c`, with the
model form, the model field and the model pins defined from the cell data (`formOf`,
`modelFieldOf`, `pinOf`). `IsFracCert` has 68 clauses. Of these, 62 are fields of `h.base`,
where `h : IsFracCell α c`, and are copied. The other six are stated as propositions in
`StClauses`, each for `1 < α < 5/4`, every cell certificate, and every field of second order
`(v, G, H)`; the first five are also for every parameter `p` of the box:
`model_regular` (the model field is measurable and locally square integrable),
`model_lower` (`coercivity · size² ≤ modelForm + rows(modelField + Q)² + pinWeight · ∑ modelPin²`
for every gradient field `Q`),
`model_form` (`modelForm - potLoss · size²` is at most the pairing of the local field with
`negSecondTrace H`),
`model_field` (the rows of `localField - modelField + Q` are at most `rowLoss · size`, for some
gradient field `Q`),
`model_pin` (the model pins differ from the pins by at most `pinLoss · size`), and
`split_rows` (the rows of the split field are at most `splitBound · splitEnergy`).

## Main results

* **all** `Breakdown.CellCert.isFracCert_of_clauses`: if `ModelRegularStatement`,
  `ModelLowerStatement`, `ModelFormStatement`, `ModelFieldStatement`, `ModelPinStatement` and
  `SplitRowsStatement` hold, then for `1 < α < 5/4` and every cell data `c` with
  `IsFracCell α c`, the data `c.toCertData α` satisfy `IsFracCert α`.

This is the only declaration of the module.

## Relations

The six statements are in `NavierStokes.Unforced.FracCell.StClauses`.
`Breakdown.CellCert.IsFracCell` and `Breakdown.CellCert.FracCellData.toCertData` are in
`NavierStokes.Unforced.FracCell.Defs`, and `Breakdown.SteadyCert.IsFracCert` is in
`NavierStokes.Unforced.FracCert.Defs`. `NavierStokes.Unforced.FracCell.CertificateOfCell`
supplies the six statements and obtains `Breakdown.CellCert.isFracCert_of_cell`.

## What stays open

The six clauses are hypotheses of this module; other modules of the folder prove them.
`IsFracCell α c` is the hypothesis of the theorem. The library does not construct cell data
that satisfy it.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CellCert

open SteadyCert

theorem isFracCert_of_clauses (h1 : ModelRegularStatement) (h2 : ModelLowerStatement) (h3 : ModelFormStatement)
    (h4 : ModelFieldStatement) (h5 : ModelPinStatement) (h6 : SplitRowsStatement) (α : ℝ) (hα₁ : 1 < α)
    (hα₂ : α < 5 / 4) {k N : ℕ} (c : FracCellData k N) (h : IsFracCell α c) : IsFracCert α (c.toCertData α) where
  order_ge := h.base.order_ge
  coercivity_pos := h.base.coercivity_pos
  coercivity_lt := h.base.coercivity_lt
  pinWeight_pos := h.base.pinWeight_pos
  rowMax_pos := h.base.rowMax_pos
  multiplierScale_pos := h.base.multiplierScale_pos
  weight_measurable := h.base.weight_measurable
  weightMin_pos := h.base.weightMin_pos
  weight_lower := h.base.weight_lower
  weight_upper := h.base.weight_upper
  weight_class := h.base.weight_class
  radius_nonneg := h.base.radius_nonneg
  slope_ne_zero := h.base.slope_ne_zero
  ellipsoidRadius_nonneg := h.base.ellipsoidRadius_nonneg
  ellipsoid_le := h.base.ellipsoid_le
  frame_near := h.base.frame_near
  frameDefect_lt := h.base.frameDefect_lt
  rotationRate_continuous := h.base.rotationRate_continuous
  multiplier_continuous := h.base.multiplier_continuous
  profile_smooth := h.base.profile_smooth
  profile_second := h.base.profile_second
  profile_divergence := h.base.profile_divergence
  profile_class := h.base.profile_class
  profile_bounds := h.base.profile_bounds
  profile_drift := h.base.profile_drift
  profile_power := h.base.profile_power
  profile_continuous := h.base.profile_continuous
  actuator_two := h.base.actuator_two
  actuator_class := h.base.actuator_class
  pin_measurable := h.base.pin_measurable
  pin_two := h.base.pin_two
  pinGap_bound := h.base.pinGap_bound
  pinGap_nonneg := h.base.pinGap_nonneg
  row_two := h.base.row_two
  row_orthonormal := h.base.row_orthonormal
  row_support := h.base.row_support
  row_class := h.base.row_class
  rowWeight_pos := h.base.rowWeight_pos
  rowWeight_le := h.base.rowWeight_le
  model_regular := h1 α hα₁ hα₂ c h
  model_lower := h2 α hα₁ hα₂ c h
  model_form := h3 α hα₁ hα₂ c h
  model_field := h4 α hα₁ hα₂ c h
  model_pin := h5 α hα₁ hα₂ c h
  losses_nonneg := h.base.losses_nonneg
  reduced_pos := h.base.reduced_pos
  reduced_le := h.base.reduced_le
  lowLoss_bound := h.base.lowLoss_bound
  reducedGap_pos := h.base.reducedGap_pos
  formScale_nonneg := h.base.formScale_nonneg
  formScale_bound := h.base.formScale_bound
  splitBound_nonneg := h.base.splitBound_nonneg
  split_rows := h6 α hα₁ hα₂ c h
  contraction_lt := h.base.contraction_lt
  productConst_nonneg := h.base.productConst_nonneg
  productConst_bound := h.base.productConst_bound
  defect_norm := h.base.defect_norm
  defect_rows := h.base.defect_rows
  size_ge := h.base.size_ge
  size_small := h.base.size_small
  adjoint_solenoidal := h.base.adjoint_solenoidal
  adjoint_local := h.base.adjoint_local
  adjoint_spread := h.base.adjoint_spread
  adjointQuad_nonneg := h.base.adjointQuad_nonneg
  adjoint_quad := h.base.adjoint_quad
  active_inclusion := h.base.active_inclusion
  stiff_inclusion := h.base.stiff_inclusion
  nontrivial := h.base.nontrivial

end CellCert

end Breakdown
