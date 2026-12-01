/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StAssembly
public import NavierStokes.Unforced.FracCert.SecondOrderComplete
public import NavierStokes.Unforced.FracCert.GradientAdd

/-!
# The admissible tuples of a fractional cell certificate form a linear space

## Motivation

The quadratic form of a fractional cell certificate is evaluated on tuples
`x = (v, G, H, κ, Q)`: a perturbation with its weak gradient and second derivative, the
multipliers, and a gradient field. The reduction to finitely many moments treats these tuples
as vectors, so sums and multiples of admissible tuples must be admissible. This module proves
it. It serves the analogue with fractional dissipation, in the assembly of the fractional cell
system (question `unforced`).

## The idea

`IsAdmissible c x` asks three things. The triple `(v, G, H)` is a field of second order in the
symmetry class of order `m = c.order` (`IsSecondOrderField`). The field `Q` is a gradient field
(`IsGradientField`). And `Q` is in the symmetry class (`IsClassField`): almost everywhere it
commutes with the rotation by `2π/m` about the axis and with the reflection `z ↦ -z`. Each
condition is linear. The rotation `turnStep m` and the reflection `mirror` are linear maps, so
the class is closed under sums and multiples. A multiple of a gradient field is a gradient
field, with the multiple of the potential. Sums of gradient fields and linear combinations of
fields of second order are taken from the folder `FracCert`.

## Main results

* **all** `Breakdown.CellCert.Assembly.admissibleLinear`: `AdmissibleLinearStatement` holds. For
  every cell data `c`, the zero tuple is admissible, the sum of two admissible tuples is
  admissible, and every real multiple of an admissible tuple is admissible.
* **general lemma** `Breakdown.CellCert.Assembly.AdmissibleLinearInternal.class_zero`,
  `Breakdown.CellCert.Assembly.AdmissibleLinearInternal.class_add`,
  `Breakdown.CellCert.Assembly.AdmissibleLinearInternal.class_smul`: the zero field is a class
  field, and sums and real multiples of class fields are class fields.
* **general lemma** `Breakdown.SteadyCert.gradientField_zero` (in
  `NavierStokes.Unforced.FracCert.DefsLemmas`),
  `Breakdown.CellCert.Assembly.AdmissibleLinearInternal.gradient_smul`: the zero field is a gradient
  field, and a real multiple of a gradient field is a gradient field.
* **general lemma** `Breakdown.CellCert.Assembly.AdmissibleLinearInternal.second_zero`: the zero
  field, with zero gradient and zero second derivative, is a field of second order of every class.

The other 6 public declarations say that `turnStep m` and `mirror` send zero to zero and
commute with sums and real multiples.

## Relations

The statement `Breakdown.CellCert.Assembly.AdmissibleLinearStatement` is in
`NavierStokes.Unforced.FracCell.StAssembly`, and `Breakdown.CellCert.Assembly.IsAdmissible` is
in `NavierStokes.Unforced.FracCell.AssemblyDefs`. The proof uses
`Breakdown.SteadyCert.secondOrderLinear` and `Breakdown.SteadyCert.gradientAdd` of the folder
`FracCert`. The result is used by `NavierStokes.Unforced.FracCell.MeshMomentLinear` and
`NavierStokes.Unforced.FracCell.SpectralAssembly`.

## What stays open

Nothing: the statement is proved for every cell data.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Assembly

open SteadyCert

namespace AdmissibleLinearInternal

theorem class_zero (m : ℕ) : IsClassField m (0 : Space → Space) := by
  refine ⟨Filter.Eventually.of_forall fun y => ?_, Filter.Eventually.of_forall fun y => ?_⟩
  · simp [SteadyCert.turnStep_zero]
  · simp [SteadyCert.mirror_zero]

theorem class_add {m : ℕ} {v u : Space → Space} (hv : IsClassField m v) (hu : IsClassField m u) :
    IsClassField m (v + u) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hv.1, hu.1] with y h1 h2
    simp [Pi.add_apply, h1, h2, SteadyCert.turnStep_add]
  · filter_upwards [hv.2, hu.2] with y h1 h2
    simp [Pi.add_apply, h1, h2, SteadyCert.mirror_add]

theorem class_smul {m : ℕ} (r : ℝ) {v : Space → Space} (hv : IsClassField m v) :
    IsClassField m (r • v) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hv.1] with y h1
    simp [Pi.smul_apply, h1, SteadyCert.turnStep_smul]
  · filter_upwards [hv.2] with y h1
    simp [Pi.smul_apply, h1, SteadyCert.mirror_smul]

theorem gradient_smul (r : ℝ) {Q : Space → Space} (hQ : IsGradientField Q) :
    IsGradientField (r • Q) := by
  obtain ⟨q, hq, hQ2, hQm, hid⟩ := hQ
  refine ⟨fun y => r * q y, ?_, ?_, hQm.const_smul r, ?_⟩
  · intro K hK
    have h := (hq K hK).const_mul (r ^ 2)
    refine IntegrableOn.congr_fun h (fun y _ => ?_) hK.measurableSet
    ring
  · intro K hK
    have h := (hQ2 K hK).const_mul (r ^ 2)
    refine IntegrableOn.congr_fun h (fun y _ => ?_) hK.measurableSet
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  · intro φ hφ j
    have h := hid φ hφ j
    have e1 : (fun y => fderiv ℝ φ y (unitVector j) * (r * q y)) =
        fun y => r * (fderiv ℝ φ y (unitVector j) * q y) := by
      funext y; ring
    have e2 : (fun y => φ y * inner ℝ ((r • Q) y) (unitVector j)) =
        fun y => r * (φ y * inner ℝ (Q y) (unitVector j)) := by
      funext y; simp only [Pi.smul_apply, real_inner_smul_left]; ring
    rw [e1, e2, integral_const_mul, integral_const_mul, h]
    ring

theorem second_zero (m : ℕ) :
    IsSecondOrderField m (0 : Space → Space) (0 : Space → (Space →L[ℝ] Space))
      (0 : Space → (Space →L[ℝ] Space →L[ℝ] Space)) where
  measurable_velocity := aestronglyMeasurable_const
  measurable_gradient := aestronglyMeasurable_const
  measurable_second := aestronglyMeasurable_const
  velocity_six := MemLp.zero
  gradient_two := by simp [entrySq]
  second_two := by simp
  weak_gradient := by
    intro φ _ j
    simp
  weak_second := by
    intro φ _ i j
    simp
  divergence := Filter.Eventually.of_forall fun y => by simp
  symmetric := class_zero m

end AdmissibleLinearInternal

open AdmissibleLinearInternal

theorem admissibleLinear : AdmissibleLinearStatement := by
  intro k N c
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨second_zero c.order, SteadyCert.gradientField_zero, class_zero c.order⟩
  · rintro x x' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨?_, ?_, class_add h3 h3'⟩
    · have h := secondOrderLinear c.order _ _ _ _ _ _ 1 h1 h1'
      simp only [one_smul] at h
      exact h
    · exact gradientAdd _ _ h2 h2'
  · rintro r x ⟨h1, h2, h3⟩
    refine ⟨?_, gradient_smul r h2, class_smul r h3⟩
    have h := secondOrderLinear c.order _ _ _ _ _ _ r (second_zero c.order) h1
    simp only [Pi.zero_apply, zero_add] at h
    exact h

end Assembly

end CellCert

end Breakdown
