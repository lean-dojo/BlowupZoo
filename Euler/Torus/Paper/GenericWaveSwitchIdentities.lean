/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperGenericWaveSwitchIdentities.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Paper.GenericSwitchCompletion
public import Euler.Torus.Paper.GenericWaveSwitch

/-!
# The identities (3.7) and (3.8) for the leading wave with an arbitrary cutoff

## Motivation

For a wave that is multiplied by a cutoff `χ` in time, the paper states in (3.7) that the
divergence correction of the switched wave is the switched correction, `C₁ = χ C[A₁] = C[V₁]`,
and in (3.8) that the derivative of the cutoff leaves the term `R_χ = χ'(A₁ + C[A₁])` in the
residual. In the expansion of the library the leading input carries two switch terms, the
profile `χ' A₁` and its divergence correction, and the residual of the approximate solution
contains their sum. Are these the terms of (3.7) and (3.8), for every cutoff? This module
proves the two identities pointwise, with one and the same unswitched wave `A₁` and one and
the same correction `C[A₁]` in all of them. They are used for the residual bound of
Lemma 5.8. Neither main theorem uses this module.

## The idea

The divergence correction takes a primitive in the phase and derivatives in the label, at a
fixed time. A factor that depends on time only therefore commutes with it. Applied to
`χ A₁` this gives `C[χ A₁] = χ C[A₁]`, and applied to `χ' A₁` it gives `C[χ' A₁] = χ' C[A₁]`.
Adding the second identity to the profile `χ' A₁` gives `χ'(A₁ + C[A₁])`. The correction
`C[A₁]` is written out as the curl, in the coframe of the parent, of the potential of the
wave extended from the label cell.

## Main results

* **family**
  `TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput.ofPaperCutoff_completed_eval`:
  for the leading input of a cutoff `χ` over a parent, at every time `t` of `[0, T]`, label and
  phase, the divergence correction of the leading velocity is `χ(t) C[A₁]` and the second
  switch term is `χ'(t) C[A₁]`.
* **family**
  `TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput.ofPaperCutoff_switch_eval`: at the
  same points, the sum of the two switch terms is `χ'(t)(A₁ + C[A₁])`.

## Relations

Both follow from `TorusEuler.HierarchyTwistedProfile.complete_smul_wrapped_eval`
(`Euler.Torus.Paper.GenericSwitchCompletion`), applied to
`TorusEuler.LocalizedAmplitude.SeedOn.genericLeading` and
`TorusEuler.LocalizedAmplitude.SeedOn.genericLeadingSwitch` of
`Euler.Torus.Paper.GenericWaveSwitch`, where the leading input
`TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput.ofPaperCutoff` is defined.
`Euler.Torus.Paper.GenericPhysicalResidual` uses the second identity to write the residual of
the approximate solution as the reading of the remainder plus `χ'` times the reading of
`A₁ + C[A₁]`.

## What stays open

The identities are formulas at each point and carry no estimate. The hypotheses on the
parent (a smooth, periodic, odd velocity with its flow) and on the seed (an amplitude that
is even in the label) are those under which the leading input is defined.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput

open LocalizedAmplitude LocalizedAmplitude.SeedOn

variable {T t₀ ell D C r h : ℝ} {hT : 0 < T}
  {U : Velocity} {X : ℝ → Velocity} {k : Vec3} {center : ℝ → Vec3}

local notation "I" => Icc (0 : ℝ) T
local notation "J" => Set.prod I (univ : Set Vec3)
local notation "M" => (fun t a => fderiv ℝ (U t) (X 0 t a))
local notation "K" => (fun t a => labelWaveVector X 0 a k t)

/-- In the wrapped label coordinates, the curl completion of the leading wave is
`χ C[A₁]` and the completion switch is `χ' C[A₁]` for the very same seed and coframe. Let `L`
be the leading input of a cutoff `χ` over a parent with geometry `g`, let `A₁` be the
unswitched wave of the seed extended from the label cell, and let `C₁` be its divergence
correction at `(t, a, s)`, written as the curl in the coframe of `g` of the potential of `A₁`.
Then for every `t` in `[0, T]`, every label `a` and every phase `s`, the divergence correction
of the leading velocity of `L` at `(t, a, s)` is `χ(t) C₁`, and the second switch term of `L` is
`χ'(t) C₁`. The first identity is `C₁ = χ̃ C[A₁] = C[V₁]` of (3.7); the second gives the part
`χ̃' C[A₁]` of (3.8). Both are `complete_smul_wrapped_eval`, with the factor `χ` and with the
factor `χ'`. -/
theorem ofPaperCutoff_completed_eval
    (g : ParentGeometry hT U X k) (w : SeedOn M K center t₀ T ell D C)
    (reg : w.HierarchyRegularity r h) (χ : PaperWaveCutoff t₀ T)
    (hX : IsLabelFlowOn U X I) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (U t)) (hodd : ∀ t ∈ I, Function.Odd (U t))
    (hAmp : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t))
    {t : ℝ} (ht : t ∈ I) (a : Vec3) (s : ℝ) :
    let L := ofPaperCutoff g w reg χ hX hU hper hodd hAmp
    let A₁ := phaseTwistedPeriodizeCentered k (w.leading h)
    let C₁ := curlOfDerivative ((fderiv ℝ (fun b => wavePotential (K t b) (A₁ t b) s) a).comp
      (g.inverse.val.val.val (t, a, s)))
    (complete hT g.inverse g.covector g.oscillation.covector_independent g.oscillation.covector_ne_zero
      L.output.V).val.val.val (t, a, s) = χ.value t • C₁ ∧
    L.completionSwitch.val.val.val (t, a, s) = χ.derivative t • C₁ := by
  let L := ofPaperCutoff g w reg χ hX hU hper hodd hAmp
  have hMean : profilePhaseAverage hT (genericLeading reg k χ) = 0 := L.output.average_V
  constructor
  · exact complete_smul_wrapped_eval hT g.inverse g.covector (genericLeading reg k χ)
      g.oscillation.covector_independent g.oscillation.covector_ne_zero
      (κ := K) (c := χ.value) (raw := w.leading h) g.covector_value
      hMean ht (genericLeading_eval reg k χ ht) a s
  · exact complete_smul_wrapped_eval hT g.inverse g.covector (genericLeadingSwitch reg k χ)
      g.oscillation.covector_independent g.oscillation.covector_ne_zero
      (κ := K) (c := χ.derivative) (raw := w.leading h) g.covector_value
      (genericLeadingSwitch_average_zero reg χ) ht (genericLeadingSwitch_eval reg k χ ht) a s

/-- The two parts of the activation residual have the pointwise form
`χ' (A₁ + C[A₁])`, with the same wrapped unswitched wave in both terms. With `L`, `A₁` and `C₁`
as in `ofPaperCutoff_completed_eval`: for every `t` in `[0, T]`, every label `a` and every
phase `s`, the sum of the two switch terms of `L` at `(t, a, s)` is `χ'(t)(A₁(t, a, s) + C₁)`.
This is `R_χ = χ̃'(A₁ + C[A₁])` of (3.8), the part of the residual that the cutoff leaves, and
the residual bound of Lemma 5.8 for an arbitrary cutoff starts from it. -/
theorem ofPaperCutoff_switch_eval
    (g : ParentGeometry hT U X k) (w : SeedOn M K center t₀ T ell D C)
    (reg : w.HierarchyRegularity r h) (χ : PaperWaveCutoff t₀ T)
    (hX : IsLabelFlowOn U X I) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (U t)) (hodd : ∀ t ∈ I, Function.Odd (U t))
    (hAmp : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t))
    {t : ℝ} (ht : t ∈ I) (a : Vec3) (s : ℝ) :
    let L := ofPaperCutoff g w reg χ hX hU hper hodd hAmp
    let A₁ := phaseTwistedPeriodizeCentered k (w.leading h)
    let C₁ := curlOfDerivative ((fderiv ℝ (fun b => wavePotential (K t b) (A₁ t b) s) a).comp
      (g.inverse.val.val.val (t, a, s)))
    L.leadingSwitch.val.val.val (t, a, s) + L.completionSwitch.val.val.val (t, a, s) =
      χ.derivative t • (A₁ t a s + C₁) := by
  dsimp only
  have hv := genericLeadingSwitch_eval reg k χ ht a s
  have hc := (ofPaperCutoff_completed_eval g w reg χ hX hU hper hodd hAmp ht a s).2
  rw [hc, smul_add]
  exact congrArg (fun v : Vec3 => v + _) hv

end TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput
