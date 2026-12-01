/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.Defs
public import NavierStokes.Unforced.FracCell.GivenProfileDefs
public import NavierStokes.Unforced.FracCell.ReductionAdjointDefs
public import NavierStokes.Unforced.FracCell.Defs
public import NavierStokes.Unforced.FracCell.StatementDefs
public import NavierStokes.Unforced.FracCell.GivenAuxInverseSquareRing
public import NavierStokes.Unforced.FracCell.GivenAuxInverseSquareModes

/-!
# Ring representations for the terms of the remainder of a given adjoint

## Motivation

The remainder field of a given adjoint is a sum of eight kinds of terms. To show that its
inverse square part has finitely many angular modes, each term must agree almost everywhere
with a trigonometric polynomial in the angle on circles about the axis. This module proves that
for seven of the eight kinds, term by term; the convection term is treated in
`NavierStokes.Unforced.FracCell.GivenAuxInverseSquareModes`. It serves the step from a cell
system to the certificate in the analogue with fractional dissipation (question `unforced`).

## The idea

The given fields are ring sums, by the imported module. The drift term is a combination of the
adjoint, of its derivative along `y` and of its derivative along the rotation field, all ring
sums. The convection term with the profile or with a tangent field is treated in the imported
module (`ringRep_convectionField`). The other terms are weak derivatives: the weak Laplacians of
`ν · adjoint + sharp`, of a pin potential, of the dual field and of the potential field, the
weak gradient of the adjoint pressure and the weak divergence of the flux field. Each is
locally integrable, because it is measurable with `|y| L` in `L²` or bounded. A locally
integrable weak derivative of a locally integrable ring sum has a ring representation.

## Main results

* **all** `Breakdown.CellCert.GivenFields.ringRep_drift`: for valid auxiliary data and all
  real `α`, `a`, the field `driftAdjointField α a` of the given adjoint and its derivative has
  a ring representation.
* **all** `Breakdown.CellCert.GivenFields.ringRep_sharpTrace`,
  `Breakdown.CellCert.GivenFields.ringRep_dualTrace`,
  `Breakdown.CellCert.GivenFields.ringRep_potentialTrace`: a weak `-Δ`, called `L`, of
  `ν · adjoint + sharp`, of the dual field or of the potential field, with `|y| L` in `L²`,
  has a ring representation.
* **all** `Breakdown.CellCert.GivenFields.ringRep_pinTrace`: a weak `-Δ` of a pin potential
  that is measurable and bounded almost everywhere has a ring representation.
* **all** `Breakdown.CellCert.GivenFields.ringRep_pressureGrad`,
  `Breakdown.CellCert.GivenFields.ringRep_fluxDiv`: a weak gradient `Q` of the adjoint pressure
  with `|y| Q` in `L²`, and a weak divergence `L` of the flux field with `|y| L` in `L²`, have
  ring representations.

The 6 private lemmas combine ring sums and derive measurability and local integrability from
the weighted bounds.

## Relations

The module uses `NavierStokes.Unforced.FracCell.GivenAuxInverseSquareModes` (the ring sums of
the given fields, `ringRep_of_weakNegTrace`, `ringRep_of_weakScalarGradient`,
`ringRep_of_weakMatrixDivergence`, the local integrability lemmas) and
`Breakdown.CellCert.GivenFields.weighted_locallyIntegrable` of
`NavierStokes.Unforced.FracCell.GivenAuxInverseSquareRing`. All seven results are used by
`NavierStokes.Unforced.FracCell.GivenAuxInverseSquare`, which takes the convection term from
`Breakdown.CellCert.GivenFields.ringRep_convectionField`.

## What stays open

Nothing inside the module. That the weak derivatives exist with the weighted bounds is a
hypothesis of each statement; the modules on dual fields and on pins prove it.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenFields

open SteadyCert

private theorem trig_sub {S : Finset ℤ} {F G : Space → Space} (hF : IsRingTrigSum S F) (hG : IsRingTrigSum S G) :
    IsRingTrigSum S (fun y => F y - G y) := by
  have h := hF.add (hG.smul (-1))
  simp only [neg_one_smul, ← sub_eq_add_neg] at h
  exact h

private theorem trig_atomFamily (P : ChartParams) {k : ℕ} (F : AtomFamily k) (phase : (Fin k → ℝ) → ℝ)
    (p : Fin k → ℝ) : ∃ S : Finset ℤ, IsRingTrigSum S (F.eval P phase p) :=
  RingModesInternal.trig_fsum F.indices (fun γ => atomOf P (F.coef γ) (phase p)) (fun γ => multiPow γ p)
    (fun γ => ringTrig_atomOf P (F.coef γ) (phase p))

private theorem trig_turn {S : Finset ℤ} {F : Space → Space} (hF : IsRingTrigSum S F) :
    IsRingTrigSum S (fun y => axialTurn (F y)) := by
  intro ρ z
  obtain ⟨a, b, h⟩ := hF ρ z
  refine ⟨fun n => Complex.I * a n, fun _ => 0, fun θ => ⟨?_, ?_⟩⟩
  · have e1 := (h θ).1
    have hsum : (∑ n ∈ S, Complex.I * a n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) =
        Complex.I * ∑ n ∈ S, a n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hsum, ← e1]
    simp only [Reduction.horizontalPart, axialTurn, PiLp.add_apply, PiLp.single_apply]
    simp
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [Reduction.verticalPart, axialTurn]

private theorem ringRep_of_trig {S : Finset ℤ} {F : Space → Space} (h : IsRingTrigSum S F) : HasRingRep F :=
  ⟨S, F, Filter.Eventually.of_forall (fun _ => rfl), h⟩

private theorem locInt_of_weighted {L : Space → Space} (hw : MemLp (fun y => ‖y‖ • L y) 2 volume) :
    LocallyIntegrable L volume :=
  weighted_locallyIntegrable (aesm_of_weighted hw) hw

theorem ringRep_drift (P : ChartParams) (hP : IsChartParams P) {k : ℕ} (A : AuxData k) (hA : IsAuxData P A)
    (j : Fin k) (p : Fin k → ℝ) (α a : ℝ) :
    HasRingRep (fun y => Reduction.driftAdjointField α a (A.adjointField P j p)
      (fun z => fderiv ℝ (A.adjointField P j p) z) y) := by
  obtain ⟨S, hS⟩ := ringTrig_adjointField P A j p
  have h1 := ringRep_of_trig (hS.smul (1 - 4 * (1 / (2 * α))))
  have h2 := (ringRep_fderiv_self P hP A hA j p).smul (1 / (2 * α))
  have h3 := ((ringRep_fderiv_turn P hP A hA j p).sub (ringRep_of_trig (trig_turn hS))).smul a
  exact (h1.sub h2).sub h3

theorem ringRep_sharpTrace (P : ChartParams) (hP : IsChartParams P) {k : ℕ} (A : AuxData k) (hA : IsAuxData P A)
    (j : Fin k) (p : Fin k → ℝ) (ν : ℝ) (L : Space → Space)
    (hL : Reduction.IsWeakNegTraceOf (fun y => ν • A.adjointField P j p y + A.sharpField P ν j p y) L)
    (hLw : MemLp (fun y => ‖y‖ • L y) 2 volume) : HasRingRep L := by
  obtain ⟨S, hS⟩ := ringTrig_adjointField P A j p
  obtain ⟨T, hT⟩ := trig_atomFamily P (A.sharpSum j) A.phase p
  have hS' := hS.mono (Finset.subset_union_left (s₂ := T))
  have hT' := hT.mono (Finset.subset_union_right (s₁ := S))
  have hX : IsRingTrigSum (S ∪ T) (fun y => ν • A.adjointField P j p y + A.sharpField P ν j p y) :=
    (hS'.smul ν).add (trig_sub (trig_sub (hS'.smul (A.sharpLead j)) hT') (hS'.smul ν))
  have hadj := locInt_adjointField P hP A hA j p
  have hsum := locInt_atomFamily P hP (A.sharpSum j) A.phase p
  have hXloc : LocallyIntegrable (fun y => ν • A.adjointField P j p y + A.sharpField P ν j p y) volume :=
    (hadj.smul ν).add (((hadj.smul (A.sharpLead j)).sub hsum).sub (hadj.smul ν))
  exact ringRep_of_weakNegTrace hX hXloc (locInt_of_weighted hLw) hL

theorem ringRep_pinTrace (P : ChartParams) (hP : IsChartParams P) {k : ℕ} (A : AuxData k) (hA : IsAuxData P A)
    (l : Fin k) (L : Space → Space) (hL : Reduction.IsWeakNegTraceOf (A.pinPotentialField P l) L)
    (hLm : AEStronglyMeasurable L volume) (hLb : ∃ C : ℝ, ∀ᵐ y ∂volume, ‖L y‖ ≤ C) : HasRingRep L := by
  obtain ⟨S, hS⟩ := ringTrig_fieldOf P (A.pinData l) A.phaseBase
  have hX := locInt_pinPotentialField P hP A hA l
  obtain ⟨C, hC⟩ := hLb
  exact ringRep_of_weakNegTrace hS hX ((memLp_top_of_bound hLm C hC).locallyIntegrable le_top) hL

theorem ringRep_pressureGrad (P : ChartParams) (hP : IsChartParams P) {k : ℕ} (A : AuxData k) (_hA : IsAuxData P A)
    (j : Fin k) (p : Fin k → ℝ) (Q : Space → Space)
    (hQ : Reduction.IsWeakScalarGradientOf (A.adjointPressureField P j p) Q)
    (hQw : MemLp (fun y => ‖y‖ • Q y) 2 volume) : HasRingRep Q := by
  obtain ⟨S, hS⟩ := ringTrig_adjointPressureField P A j p
  exact ringRep_of_weakScalarGradient hS (locInt_adjointPressureField P hP A j p) (locInt_of_weighted hQw) hQ

theorem ringRep_dualTrace (P : ChartParams) (hP : IsChartParams P) {k : ℕ} (A : AuxData k) (_hA : IsAuxData P A)
    (j : Fin k) (p : Fin k → ℝ) (L : Space → Space) (hL : Reduction.IsWeakNegTraceOf (A.dualFieldOf P j p) L)
    (hLw : MemLp (fun y => ‖y‖ • L y) 2 volume) : HasRingRep L := by
  obtain ⟨S, hS⟩ := trig_atomFamily P (A.dualFamily j) A.phase p
  exact ringRep_of_weakNegTrace hS (locInt_atomFamily P hP (A.dualFamily j) A.phase p)
    (locInt_of_weighted hLw) hL

theorem ringRep_potentialTrace (P : ChartParams) (hP : IsChartParams P) {k : ℕ} (A : AuxData k)
    (_hA : IsAuxData P A) (j : Fin k) (p : Fin k → ℝ) (L : Space → Space)
    (hL : Reduction.IsWeakNegTraceOf (A.potentialFieldOf P j p) L)
    (hLw : MemLp (fun y => ‖y‖ • L y) 2 volume) : HasRingRep L := by
  obtain ⟨S, hS⟩ := trig_atomFamily P (A.potentialFamily j) A.phase p
  exact ringRep_of_weakNegTrace hS (locInt_atomFamily P hP (A.potentialFamily j) A.phase p)
    (locInt_of_weighted hLw) hL

theorem ringRep_fluxDiv (P : ChartParams) (hP : IsChartParams P) {k : ℕ} (A : AuxData k) (_hA : IsAuxData P A)
    (j : Fin k) (p : Fin k → ℝ) (L : Space → Space)
    (hL : Reduction.IsWeakMatrixDivergenceOf (A.fluxFieldOf P j p) L)
    (hLw : MemLp (fun y => ‖y‖ • L y) 2 volume) : HasRingRep L := by
  obtain ⟨S, hS⟩ := ringTrig_fluxFieldOf_columns P A j p
  exact ringRep_of_weakMatrixDivergence hS (locInt_fluxFieldOf P hP A j p) (locInt_of_weighted hLw) hL

end GivenFields

end CellCert

end Breakdown
