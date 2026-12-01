/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperGenericWaveSwitch.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalApproximation
public import Euler.Torus.Hierarchy.SelectedLinearEstimates
public import Euler.Torus.Launch.LaterWaveHierarchyInput
public import Euler.Torus.Paper.HierarchyLeadingEquation
public import Euler.Torus.Terminal.SeeleyExtension

/-!
# The leading wave of a step for an arbitrary cutoff in time

## Motivation

In Subsection 3.1 of the paper the localized wave `A₁ = g a F_h` of a step is multiplied by a
smooth cutoff `χ` in time with `0 ≤ χ ≤ 1` that vanishes before the activation time `t₀`, and
`χ ≡ 1` for the first wave: `V₁ = χ A₁`, `𝗽₁ = χ 𝗽[A₁]`, `C₁ = χ C[A₁]`, which is (3.7). The
derivative of the cutoff leaves the term `R_χ = χ'(A₁ + C[A₁])` of (3.8) in the residual. The
expansion of Section 5 starts from this leading input. The working proof of the library
fixes one cutoff, the switch `TorusEuler.waveSwitch` of Subsection 6.2. The numbered results
of Section 5 are stated in the paper for the cutoff of the step, whatever it is. Can the
leading input be built for every such cutoff, with the equation, the supports and the
symmetries that the expansion asks for? This module builds it. Neither main theorem uses this
module.

## The idea

Fix a localized seed over a parent. The unswitched wave `A₁` and its pressure solve
`∂ₜA₁ + M A₁ + κ ∂ₛ𝗽[A₁] = 0` on `[t₀, T]`, they are perpendicular to `κ` and have zero phase
average. Multiply both by a function `c(t)` that is smooth on `[0, T]` and vanishes before
`t₀`. The product is smooth on all of `[0, T]`, also across `t₀`, because `A₁` extends
smoothly to earlier times and the product does not depend on the extension. The product
rule gives `∂ₜ(χ A₁) + M(χ A₁) + κ ∂ₛ(χ 𝗽[A₁]) = χ' A₁`, and perpendicularity, zero phase
average and the parity under `(a, s) ↦ (-a, -s)` pass to the multiples. The wave is defined on
the label cell, where its envelope has its support; it is extended to all labels with the
shift `s ↦ s + k·n` of the phase under a lattice translation `n`, so that its reading on the
graph `s = k·a` is periodic. The four profiles `χ A₁`, `χ 𝗽[A₁]`, `χ' A₁` and the divergence
correction of `χ' A₁` vanish before `t₀` and at the labels outside the envelope.

## Main results

* **definition** `TorusEuler.PaperWaveCutoff`: a cutoff in time: a function that is smooth on
  `[0, T]`, takes values in `[0, 1]` there and vanishes before `t₀`.
  `TorusEuler.PaperWaveCutoff.first` is the constant one, with `t₀ = 0`.
* **definition** `TorusEuler.LocalizedAmplitude.SeedOn.genericLeading`,
  `TorusEuler.LocalizedAmplitude.SeedOn.genericPressure` and
  `TorusEuler.LocalizedAmplitude.SeedOn.genericLeadingSwitch`: the profiles `χ A₁`, `χ 𝗽[A₁]` and
  `χ' A₁` on all labels.
* **family** `TorusEuler.LocalizedAmplitude.SeedOn.genericLeadingOutput_momentum`: for every
  seed with its regularity record and every cutoff, over coefficient profiles with the values
  `M` and `κ`, `(∂ₜ + M)(χ A₁) + κ ∂ₛ(χ 𝗽[A₁]) = χ' A₁` as profiles on `[0, T]`.
* **definition** `TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput.ofPaperCutoff`: the
  leading input of the expansion over a parent for a seed with an amplitude that is even in
  the label and a cutoff `χ`: the pair `(χ A₁, χ 𝗽[A₁])`, the term `χ' A₁`, and its divergence
  correction.
* **family** `TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput.ofPaperCutoff_inactive`:
  the four profiles of this input vanish before `t₀` and at the labels outside any closed set
  that contains the support of the envelope.
* **family** `TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput.ofPaperCutoff_relay`: an
  expansion with this leading input has the properties of the leading wave that the
  estimate of Lemma 5.5 uses: zero phase average of the pressure and of `χ' A₁`,
  perpendicularity of `χ' A₁` to `κ`, and the second switch term equal to the divergence
  correction of the first.

## Relations

The seed is `TorusEuler.LocalizedAmplitude.SeedOn` with the regularity record
`TorusEuler.LocalizedAmplitude.SeedOn.HierarchyRegularity`
(`Euler.Torus.Launch.LaterWaveHierarchyInput`), from which this module also takes
`leadingBare_smooth`, `wrapped_eq_on_cell_of_radial_zero` and `leadingPressurePrimitive_even`,
and the unswitched equation is
`TorusEuler.LocalizedAmplitude.SeedOn.paper_hierarchy_leading_homogeneous`
(`Euler.Torus.Paper.HierarchyLeadingEquation`). The smooth extension to earlier times is
`TorusEuler.exists_smoothExtensionOfClosedTimeSlab` (`Euler.Torus.Terminal.SeeleyExtension`).
The record of a leading input is `TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput`
(`Euler.Torus.Hierarchy.PhysicalApproximation`); the working proof fills it for the switch of
the construction with `PhysicalLeadingInput.ofLaterWave`.
`Euler.Torus.Paper.GenericWaveSwitchDepth`, `Euler.Torus.Paper.GenericWaveSwitchIdentities` and
`Euler.Torus.Paper.GenericPhysicalPressure` import this module and state Theorem 5.6 and parts
of Lemmas 5.8 and 5.9 for every cutoff.

## What stays open

No estimate is proved here; the size of the leading wave is in
`Euler.Torus.Paper.GenericSwitchWeighted`. The seed, its regularity and the evenness of its
amplitude in the label are hypotheses; `Euler.Torus.Paper.TruncatedHierarchySeed` provides
them from the standing hypotheses of a step. The cutoff is asked to vanish before `t₀` on
`[0, T]`; nothing is asked of its derivative, whose size enters only the residual bound of
Lemma 5.8.
-/

@[expose] public section

open ContinuousLinearMap Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace TorusEuler

noncomputable section

/-- A smooth cutoff on the closed time slab, including the unswitched first wave. A
`PaperWaveCutoff t₀ T` is a function `value` of time that is smooth on `[0, T]`, takes values in
`[0, 1]` there, and vanishes at the times of `[0, T]` before `t₀`. This is the cutoff `χ̃` of
Subsection 3.1 of the paper. The switch of Subsection 6.2 and the constant one are
examples. -/
structure PaperWaveCutoff (t₀ T : ℝ) where
  value : ℝ → ℝ
  smooth : ContDiffOn ℝ ∞ value (Icc 0 T)
  range : ∀ t ∈ Icc 0 T, 0 ≤ value t ∧ value t ≤ 1
  zero_before : ∀ t ∈ Icc 0 T, t < t₀ → value t = 0

namespace PaperWaveCutoff

variable {t₀ T : ℝ}

/-- At the initial time the first wave uses the constant cutoff: the function one, as a
cutoff with the activation time `t₀ = 0`. This is the choice `χ̃ ≡ 1` of the first wave. -/
def first (T : ℝ) : PaperWaveCutoff 0 T where
  value := fun _ => 1
  smooth := contDiffOn_const
  range := fun _ _ => ⟨zero_le_one, le_rfl⟩
  zero_before := fun _ ht h => (not_lt_of_ge ht.1 h).elim

/-- The cutoff derivative on the same closed slab as the Euler equation: the derivative of
the cutoff taken within `[0, T]`, so that it is one-sided at the two ends. -/
def derivative (χ : PaperWaveCutoff t₀ T) : ℝ → ℝ :=
  derivWithin χ.value (Icc 0 T)

/-- A cutoff has modulus at most one at every time of `[0, T]`. -/
theorem abs_le_one (χ : PaperWaveCutoff t₀ T) {t : ℝ} (ht : t ∈ Icc 0 T) : |χ.value t| ≤ 1 := by
  rw [abs_of_nonneg (χ.range t ht).1]
  exact (χ.range t ht).2

/-- For `T > 0` the derivative of a cutoff is smooth on `[0, T]`. -/
theorem derivative_smooth (χ : PaperWaveCutoff t₀ T) (hT : 0 < T) :
    ContDiffOn ℝ ∞ χ.derivative (Icc 0 T) :=
  χ.smooth.derivWithin (uniqueDiffOn_Icc hT) (by simp)

private theorem hasDerivWithinAt_eq_zero_before
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hzero : ∀ u ∈ Icc 0 T, u < t₀ → f u = 0) {t : ℝ}
    (ht : t ∈ Icc 0 T) (hpre : t < t₀) : HasDerivWithinAt f 0 (Icc 0 T) t := by
  apply (hasDerivWithinAt_inter (Iio_mem_nhds hpre)).mp
  exact (hasDerivWithinAt_const t (Icc 0 T ∩ Iio t₀) (0 : E)).congr
    (fun _ hu => hzero _ hu.1 hu.2) (hzero _ ht hpre)

/-- The derivative of a cutoff vanishes at the times of `[0, T]` before `t₀`, where the cutoff
is identically zero. -/
theorem derivative_zero_before (χ : PaperWaveCutoff t₀ T) (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hpre : t < t₀) : χ.derivative t = 0 :=
  (hasDerivWithinAt_eq_zero_before χ.zero_before ht hpre).derivWithin (uniqueDiffOn_Icc hT t ht)

/-- At every time of `[0, T]` a cutoff has the derivative `χ.derivative t` within `[0, T]`. -/
theorem hasDerivWithinAt (χ : PaperWaveCutoff t₀ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt χ.value (χ.derivative t) (Icc 0 T) t :=
  ((χ.smooth.differentiableOn (by simp)) t ht).hasDerivWithinAt

end PaperWaveCutoff

namespace HierarchyTwistedProfile

variable {T : ℝ} {k : Vec3}

end HierarchyTwistedProfile

namespace LocalizedAmplitude.SeedOn

variable {M : ℝ → Vec3 → Vec3 →L[ℝ] Vec3} {κ : ℝ → Vec3 → Vec3}
  {center : ℝ → Vec3} {t₀ T ell D C r h : ℝ}
  {w : SeedOn M κ center t₀ T ell D C}

/-- A smooth active multiplier times a smooth active profile is jointly smooth on
the complete slab. The extension is used only to verify regularity. -/
private theorem contDiffOn_slab_multiplier {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {c : ℝ → ℝ} {f : HierarchyProfilePoint → E}
    (hEnd : t₀ < T) (hc : ContDiffOn ℝ ∞ c (Icc 0 T))
    (hzero : ∀ t ∈ Icc 0 T, t < t₀ → c t = 0)
    (hf : ContDiffOn ℝ ∞ f (Icc t₀ T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun x : HierarchyProfilePoint => c x.1 • f x) (hierarchyProfileSlab T) := by
  obtain ⟨g, hg, hAgree⟩ := exists_smoothExtensionOfClosedTimeSlab hEnd isOpen_univ hf
  have hC : ContDiffOn ℝ ∞ (fun x : HierarchyProfilePoint => c x.1) (hierarchyProfileSlab T) :=
    hc.comp contDiff_fst.contDiffOn (fun _ hx => hx.1)
  refine (hC.smul (hg.mono fun _ _ => ⟨mem_univ _, mem_univ _⟩)).congr ?_
  intro x hx
  change c x.1 • f x = c x.1 • g x
  by_cases hpre : x.1 < t₀
  · rw [hzero _ hx.1 hpre, zero_smul, zero_smul]
  · rw [hAgree (show x ∈ Icc t₀ T ×ˢ univ from ⟨⟨le_of_not_gt hpre, hx.1.2⟩, mem_univ _⟩)]

private theorem contDiffOn_waves_raw (reg : w.HierarchyRegularity r h) {c : ℝ → ℝ}
    (hc : ContDiffOn ℝ ∞ c (Icc 0 T)) (hzero : ∀ t ∈ Icc 0 T, t < t₀ → c t = 0) :
    ContDiffOn ℝ ∞ (fun x : HierarchyProfilePoint =>
      c x.1 • w.leading h x.1 x.2.1 x.2.2) (hierarchyProfileSlab T) := by
  exact contDiffOn_slab_multiplier reg.start_lt_end hc hzero
    (w.contDiffOn_leading reg.envelope_pos reg.phase_pos reg.phase_le_one reg.amplitude_smooth)

/-- The profile `c(t) A₁` on all labels, for a function `c` of time that is smooth on `[0, T]`
and vanishes before `t₀`: the unswitched leading wave `A₁ = g a F_h` of the seed, multiplied
by `c` and extended from the label cell with the shift `k·n` of the phase under a lattice
translation `n`. It is smooth on `[0, T] × ℝ³ × ℝ` and of period one in the phase. The
profiles `χ A₁` and `χ' A₁` are the cases `c = χ` and `c = χ'`. -/
def velocityMultiple (reg : w.HierarchyRegularity r h) (k : Vec3) (c : ℝ → ℝ)
    (hc : ContDiffOn ℝ ∞ c (Icc 0 T)) (hzero : ∀ t ∈ Icc 0 T, t < t₀ → c t = 0) :
    HierarchyTwistedProfile T k Vec3 :=
  HierarchyTwistedProfile.wrapOnSlab
    (f := fun t a s => c t • w.leading h t a s)
    (by
      simpa only [SeedOn.leading, smul_smul, mul_left_comm, hierarchyProfileSlab] using
        contDiffOn_phaseTwistedPeriodizeCentered_radialEnvelope (k := k)
          (f := fun t a s => c t • (waveProfile h s • w.amplitude t a)) (I := Icc 0 T)
          reg.envelope_pos reg.envelope_fits
          (contDiffOn_slab_multiplier reg.start_lt_end hc hzero (leadingBare_smooth reg)))
    (fun _ _ s => by simp only [SeedOn.leading, periodic_waveProfile reg.phase_pos reg.phase_le_one s])

/-- The scalar profile `c(t) 𝗽[A₁]` on all labels, for a function `c` of time that is smooth
on `[0, T]` and vanishes before `t₀`: the pressure of the unswitched leading wave, multiplied
by `c` and extended from the label cell in the same way as `velocityMultiple`. -/
def pressureMultiple (reg : w.HierarchyRegularity r h) (k : Vec3) (c : ℝ → ℝ)
    (hc : ContDiffOn ℝ ∞ c (Icc 0 T)) (hzero : ∀ t ∈ Icc 0 T, t < t₀ → c t = 0) :
    HierarchyTwistedProfile T k ℝ :=
  HierarchyTwistedProfile.wrapOnSlab
    (f := fun t a s => c t * w.leadingPressure h t a s)
    (by
      simpa only [leadingPressure_eq_envelope, smul_eq_mul, mul_left_comm, hierarchyProfileSlab] using
        contDiffOn_phaseTwistedPeriodizeCentered_radialEnvelope (k := k)
          (f := fun t a s => c t • w.barePressure h t a s) (I := Icc 0 T)
          reg.envelope_pos reg.envelope_fits
          (contDiffOn_slab_multiplier reg.start_lt_end hc hzero (barePressure_smooth reg)))
    (fun _ _ s => by
      simp only [SeedOn.leadingPressure, periodic_wavePressurePrimitive reg.phase_pos reg.phase_le_one s])

/-- The leading velocity `χ A₁`, wrapped in the parent label cell: the profile
`V₁ = χ̃ A₁` of (3.7) for the cutoff `χ`, on all labels. It is `velocityMultiple` with
`c = χ`. -/
def genericLeading (reg : w.HierarchyRegularity r h) (k : Vec3) (χ : PaperWaveCutoff t₀ T) :
    HierarchyTwistedProfile T k Vec3 :=
  velocityMultiple reg k χ.value χ.smooth χ.zero_before

/-- The normalized leading phase pressure `χ p[A₁]`: the profile `𝗽₁ = χ̃ 𝗽[A₁]` of (3.7)
for the cutoff `χ`, on all labels. It is `pressureMultiple` with `c = χ`. -/
def genericPressure (reg : w.HierarchyRegularity r h) (k : Vec3) (χ : PaperWaveCutoff t₀ T) :
    HierarchyTwistedProfile T k ℝ :=
  pressureMultiple reg k χ.value χ.smooth χ.zero_before

/-- The leading part of the switch residual `χ' A₁`: the first of the two terms of
`R_χ = χ'(A₁ + C[A₁])` in (3.8), on all labels. It is `velocityMultiple` with `c = χ'`. -/
def genericLeadingSwitch (reg : w.HierarchyRegularity r h) (k : Vec3)
    (χ : PaperWaveCutoff t₀ T) : HierarchyTwistedProfile T k Vec3 :=
  velocityMultiple reg k χ.derivative (χ.derivative_smooth reg.end_pos)
    (fun _ ht hpre => χ.derivative_zero_before reg.end_pos ht hpre)

private theorem velocityMultiple_eval (reg : w.HierarchyRegularity r h) (k : Vec3) {c : ℝ → ℝ}
    {hc : ContDiffOn ℝ ∞ c (Icc 0 T)} {hzero : ∀ t ∈ Icc 0 T, t < t₀ → c t = 0}
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    (velocityMultiple reg k c hc hzero).val.val.val (t, a, s) =
      c t • phaseTwistedPeriodizeCentered k (w.leading h) t a s :=
  HierarchyTwistedProfile.wrapOnSlab_eval _ _ ht a s

private theorem pressureMultiple_eval (reg : w.HierarchyRegularity r h) (k : Vec3) {c : ℝ → ℝ}
    {hc : ContDiffOn ℝ ∞ c (Icc 0 T)} {hzero : ∀ t ∈ Icc 0 T, t < t₀ → c t = 0}
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    (pressureMultiple reg k c hc hzero).val.val.val (t, a, s) =
      c t * phaseTwistedPeriodizeCentered k (w.leadingPressure h) t a s :=
  HierarchyTwistedProfile.wrapOnSlab_eval _ _ ht a s

/-- At a time `t` of `[0, T]` the profile `genericLeading` has the value `χ(t)` times the
extension of `A₁` from the label cell, at every label and phase. -/
theorem genericLeading_eval (reg : w.HierarchyRegularity r h) (k : Vec3)
    (χ : PaperWaveCutoff t₀ T) {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    (genericLeading reg k χ).val.val.val (t, a, s) =
      χ.value t • phaseTwistedPeriodizeCentered k (w.leading h) t a s :=
  velocityMultiple_eval reg k ht a s

/-- At a time `t` of `[0, T]` the profile `genericPressure` has the value `χ(t)` times the
extension of `𝗽[A₁]` from the label cell, at every label and phase. -/
theorem genericPressure_eval (reg : w.HierarchyRegularity r h) (k : Vec3)
    (χ : PaperWaveCutoff t₀ T) {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    (genericPressure reg k χ).val.val.val (t, a, s) =
      χ.value t * phaseTwistedPeriodizeCentered k (w.leadingPressure h) t a s :=
  pressureMultiple_eval reg k ht a s

/-- At a time `t` of `[0, T]` the profile `genericLeadingSwitch` has the value `χ'(t)` times
the extension of `A₁` from the label cell, at every label and phase. -/
theorem genericLeadingSwitch_eval (reg : w.HierarchyRegularity r h) (k : Vec3)
    (χ : PaperWaveCutoff t₀ T) {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    (genericLeadingSwitch reg k χ).val.val.val (t, a, s) =
      χ.derivative t • phaseTwistedPeriodizeCentered k (w.leading h) t a s :=
  velocityMultiple_eval reg k ht a s

private theorem leading_zero_outside (reg : w.HierarchyRegularity r h)
    (t : ℝ) {a : Vec3} (ha : 2 * ell ≤ ‖a‖) (s : ℝ) : w.leading h t a s = 0 := by
  simp only [SeedOn.leading, radialEnvelope_eq_zero reg.envelope_pos ha, zero_mul, zero_smul]

private theorem pressure_zero_outside (reg : w.HierarchyRegularity r h)
    (t : ℝ) {a : Vec3} (ha : 2 * ell ≤ ‖a‖) (s : ℝ) : w.leadingPressure h t a s = 0 := by
  simp only [leadingPressure_eq_envelope, radialEnvelope_eq_zero reg.envelope_pos ha, zero_mul]

/-- On the centered label cell, at a time `t` of `[0, T]`, the profile `genericLeading` is
`χ(t) A₁(t, a, s)`: the extension changes nothing there, because the envelope of the seed
vanishes near the faces of the cell. -/
theorem genericLeading_cell_eval (reg : w.HierarchyRegularity r h) (k : Vec3)
    (χ : PaperWaveCutoff t₀ T) {t : ℝ} (ht : t ∈ Icc 0 T) {a : Vec3}
    (ha : a ∈ centeredCell) (s : ℝ) :
    (genericLeading reg k χ).val.val.val (t, a, s) = χ.value t • w.leading h t a s := by
  rw [genericLeading_eval reg k χ ht, wrapped_eq_on_cell_of_radial_zero k ha s reg.envelope_fits
    (fun _ hz q => leading_zero_outside reg t hz q)]

/-- On the centered label cell, at a time `t` of `[0, T]`, the profile `genericPressure` is
`χ(t) 𝗽[A₁](t, a, s)`. -/
theorem genericPressure_cell_eval (reg : w.HierarchyRegularity r h) (k : Vec3)
    (χ : PaperWaveCutoff t₀ T) {t : ℝ} (ht : t ∈ Icc 0 T) {a : Vec3}
    (ha : a ∈ centeredCell) (s : ℝ) :
    (genericPressure reg k χ).val.val.val (t, a, s) = χ.value t * w.leadingPressure h t a s := by
  rw [genericPressure_eval reg k χ ht, wrapped_eq_on_cell_of_radial_zero k ha s reg.envelope_fits
    (fun _ hz q => pressure_zero_outside reg t hz q)]

/-- On the centered label cell, at a time `t` of `[0, T]`, the profile `genericLeadingSwitch`
is `χ'(t) A₁(t, a, s)`. -/
theorem genericLeadingSwitch_cell_eval (reg : w.HierarchyRegularity r h) (k : Vec3)
    (χ : PaperWaveCutoff t₀ T) {t : ℝ} (ht : t ∈ Icc 0 T) {a : Vec3}
    (ha : a ∈ centeredCell) (s : ℝ) :
    (genericLeadingSwitch reg k χ).val.val.val (t, a, s) = χ.derivative t • w.leading h t a s := by
  rw [genericLeadingSwitch_eval reg k χ ht, wrapped_eq_on_cell_of_radial_zero k ha s reg.envelope_fits
    (fun _ hz q => leading_zero_outside reg t hz q)]

variable {k : Vec3}

/-- The profile `c(t) A₁` has zero phase average. Before `t₀` it vanishes, and from `t₀` on
the phase average of `A₁` is zero, because the wave profile `F_h` has mean zero over a
period. -/
theorem velocityMultiple_average_zero (reg : w.HierarchyRegularity r h)
    {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c (Icc 0 T))
    (hzero : ∀ t ∈ Icc 0 T, t < t₀ → c t = 0) :
    HierarchyTwistedProfile.profilePhaseAverage reg.end_pos (velocityMultiple reg k c hc hzero) = 0 := by
  apply HierarchyTwistedProfile.ext
  rintro ⟨t, a, s⟩ hx
  have ht : t ∈ Icc 0 T := hx.1
  change (HierarchySmoothProfile.profilePhaseAverage reg.end_pos
    (velocityMultiple reg k c hc hzero).val.val).val (t, a, s) = 0
  rw [HierarchySmoothProfile.profilePhaseAverage_apply _ _ hx]
  simp_rw [velocityMultiple_eval reg k ht, phaseMean_const_smul]
  by_cases hpre : t < t₀
  · rw [hzero _ ht hpre, zero_smul]
  · have hact : t ∈ Icc t₀ T := ⟨le_of_not_gt hpre, ht.2⟩
    rw [phaseMean_wrapped_shift k a ?_ ?_, smul_zero]
    · intro b q
      simp only [SeedOn.leading, periodic_waveProfile reg.phase_pos reg.phase_le_one q]
    · intro b
      exact (w.paper_hierarchy_leading_homogeneous reg.start_lt_end reg.phase_pos reg.phase_le_one
        hact b 0).2.2.1

/-- The switch term `χ' A₁` has zero phase average. -/
theorem genericLeadingSwitch_average_zero (reg : w.HierarchyRegularity r h)
    (χ : PaperWaveCutoff t₀ T) :
    HierarchyTwistedProfile.profilePhaseAverage reg.end_pos (genericLeadingSwitch reg k χ) = 0 :=
  velocityMultiple_average_zero reg (χ.derivative_smooth reg.end_pos)
    (fun _ ht hpre => χ.derivative_zero_before reg.end_pos ht hpre)

/-- The normalized pressure has zero phase average with the arbitrary cutoff: at every time of
`[0, T]` and every label, the average over one period of the phase of `χ 𝗽[A₁]` vanishes.
Before `t₀` the profile is zero, and from `t₀` on the primitive `P_h` of the wave profile has
mean zero. -/
theorem genericPressure_phaseMean_zero (reg : w.HierarchyRegularity r h)
    (χ : PaperWaveCutoff t₀ T) {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) :
    phaseMean (fun s => (genericPressure reg k χ).val.val.val (t, a, s)) = 0 := by
  simp_rw [genericPressure_eval reg k χ ht]
  change phaseMean (fun s => χ.value t • phaseTwistedPeriodizeCentered k (w.leadingPressure h) t a s) = 0
  rw [phaseMean_const_smul]
  by_cases hpre : t < t₀
  · rw [χ.zero_before _ ht hpre, zero_smul]
  · have hact : t ∈ Icc t₀ T := ⟨le_of_not_gt hpre, ht.2⟩
    rw [phaseMean_wrapped_shift k a ?_ ?_, smul_zero]
    · intro b q
      simp only [SeedOn.leadingPressure, periodic_wavePressurePrimitive reg.phase_pos reg.phase_le_one q]
    · intro b
      exact (w.paper_hierarchy_leading_homogeneous reg.start_lt_end reg.phase_pos reg.phase_le_one
        hact b 0).2.2.2

/-- The profile `c(t) A₁` is perpendicular to the wave vector: for a wave-vector profile `κ₀`
with the values `κ(t, a)`, `κ₀·(c A₁) = 0` at every point of `[0, T] × ℝ³ × ℝ`. On the label
cell this is the perpendicularity of the seed, and both factors follow the lattice shifts. -/
theorem velocityMultiple_transverse (reg : w.HierarchyRegularity r h)
    (κ₀ : HierarchyTwistedProfile T k Vec3)
    (hκ : ∀ x ∈ hierarchyProfileSlab T, κ₀.val.val.val x = κ x.1 x.2.1)
    {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c (Icc 0 T))
    (hzero : ∀ t ∈ Icc 0 T, t < t₀ → c t = 0) :
    ∀ x ∈ hierarchyProfileSlab T,
      ⟪κ₀.val.val.val x, (velocityMultiple reg k c hc hzero).val.val.val x⟫_ℝ = 0 := by
  refine HierarchyTwistedProfile.all_on_centeredCell (k := k) (T := T)
    (Q := fun x => ⟪κ₀.val.val.val x, (velocityMultiple reg k c hc hzero).val.val.val x⟫_ℝ = 0) ?_ ?_
  · intro t a s n hz
    simpa only [HierarchyTwistedProfile.twistedSlice] using hz
  · intro t ht a ha s
    rw [hκ _ ⟨ht, mem_univ _⟩, velocityMultiple_eval reg k ht, wrapped_eq_on_cell_of_radial_zero k ha s
      reg.envelope_fits (fun _ hz q => leading_zero_outside reg t hz q)]
    by_cases hpre : t < t₀
    · rw [hzero _ ht hpre, zero_smul, inner_zero_right]
    · have hact : t ∈ Icc t₀ T := ⟨le_of_not_gt hpre, ht.2⟩
      rw [real_inner_smul_right, (w.paper_hierarchy_leading_homogeneous reg.start_lt_end
        reg.phase_pos reg.phase_le_one hact a s).2.1, mul_zero]

/-- The switch term `χ' A₁` is perpendicular to the wave vector at every point of
`[0, T] × ℝ³ × ℝ`. -/
theorem genericLeadingSwitch_transverse (reg : w.HierarchyRegularity r h)
    (χ : PaperWaveCutoff t₀ T) (κ₀ : HierarchyTwistedProfile T k Vec3)
    (hκ : ∀ x ∈ hierarchyProfileSlab T, κ₀.val.val.val x = κ x.1 x.2.1) :
    ∀ x ∈ hierarchyProfileSlab T, ⟪κ₀.val.val.val x, (genericLeadingSwitch reg k χ).val.val.val x⟫_ℝ = 0 :=
  velocityMultiple_transverse reg κ₀ hκ (χ.derivative_smooth reg.end_pos)
    (fun _ ht hpre => χ.derivative_zero_before reg.end_pos ht hpre)

/-- The leading pair belongs to the transverse profile space of the parent: the velocity
`χ A₁` and the pressure `χ 𝗽[A₁]`, with the two properties that the expansion asks of an
oscillation, zero phase average and no advection of a phase, which holds because the
velocity is perpendicular to `κ`. The coefficient profiles `G`, `M₀` and `κ₀` are those of the
operators, and `κ₀` has the values `κ(t, a)`. -/
def genericLeadingOutput (reg : w.HierarchyRegularity r h) (χ : PaperWaveCutoff t₀ T)
    (G M₀ : HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3))
    (κ₀ : HierarchyTwistedProfile T k Vec3)
    (hκ : ∀ x ∈ hierarchyProfileSlab T, κ₀.val.val.val x = κ x.1 x.2.1) :
    HierarchyTransverseOutput (HierarchyTwistedProfile.twistedHierarchyOperators reg.end_pos G M₀ κ₀) where
  V := genericLeading reg k χ
  p := genericPressure reg k χ
  average_V := velocityMultiple_average_zero reg χ.smooth χ.zero_before
  phaseAdv_V := fun v =>
    HierarchyTwistedProfile.phaseAdv_eq_zero_of_transverse reg.end_pos G M₀ κ₀
      (genericLeading reg k χ) v (velocityMultiple_transverse reg κ₀ hκ χ.smooth χ.zero_before)

private theorem raw_momentum (reg : w.HierarchyRegularity r h) (χ : PaperWaveCutoff t₀ T)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    derivWithin (fun u => χ.value u • w.leading h u a s) (Icc 0 T) t +
      M t a (χ.value t • w.leading h t a s) +
        deriv (fun q => χ.value t * w.leadingPressure h t a q) s • κ t a =
      χ.derivative t • w.leading h t a s := by
  have hp : deriv (fun q => χ.value t * w.leadingPressure h t a q) s =
      χ.value t * deriv (w.leadingPressure h t a) s := by
    have hpd := ((hasDerivAt_wavePressurePrimitive reg.phase_pos reg.phase_le_one s).const_mul
      (-wavePressureCoefficient (radialEnvelope ell a) (κ t a) (w.amplitude t a) (M t a)))
    exact (hpd.const_mul (χ.value t)).deriv.trans (congrArg _ hpd.deriv.symm)
  rw [hp]
  by_cases hpre : t < t₀
  · have hD := PaperWaveCutoff.hasDerivWithinAt_eq_zero_before
      (f := fun u => χ.value u • w.leading h u a s)
      (fun u hu hv => by rw [χ.zero_before u hu hv, zero_smul]) ht hpre
    rw [hD.derivWithin (uniqueDiffOn_Icc reg.end_pos t ht), χ.zero_before _ ht hpre,
      χ.derivative_zero_before reg.end_pos ht hpre, zero_smul, map_zero, zero_mul,
      zero_smul, add_zero, add_zero]
  · have hact : t ∈ Icc t₀ T := ⟨le_of_not_gt hpre, ht.2⟩
    have hsub := Icc_subset_Icc_left reg.nonneg_start (b := T)
    have hD := ((χ.hasDerivWithinAt ht).mono hsub).smul
      (w.hasDerivWithinAt_leading_homogeneous_momentum reg.phase_pos reg.phase_le_one hact a s)
    have hIncl : ContDiff ℝ ∞ (fun u : ℝ => (u, a, s)) := contDiff_id.prodMk contDiff_const
    have hMaps : MapsTo (fun u : ℝ => (u, a, s)) (Icc 0 T) (hierarchyProfileSlab T) :=
      fun _ hu => ⟨hu, mem_univ _⟩
    have hslice : ContDiffOn ℝ ∞ (fun u => χ.value u • w.leading h u a s) (Icc 0 T) :=
      (contDiffOn_waves_raw reg χ.smooth χ.zero_before).comp hIncl.contDiffOn hMaps
    have hFull := ((hslice.differentiableOn (by simp)) t ht).hasDerivWithinAt
    have hEq := ((hFull.mono hsub).derivWithin (uniqueDiffOn_Icc reg.start_lt_end t hact)).symm.trans
      (hD.derivWithin (uniqueDiffOn_Icc reg.start_lt_end t hact))
    rw [hEq]
    simp only [map_smul, smul_sub, smul_neg, smul_smul]
    abel

set_option maxHeartbeats 750000 in
/-- The concrete leading momentum has exactly the flat activation
source on the entire twisted profile space. The raw equation is
checked on the closed label cell and translated by the skew shift. Let the coefficient
profiles `M₀` and `κ₀` have the values `M(t, a)` and `κ(t, a)` of the seed on `[0, T]`. Then the
leading pair of a cutoff `χ` satisfies `(∂ₜ + M)(χ A₁) + κ ∂ₛ(χ 𝗽[A₁]) = χ' A₁` as an identity
of profiles on `[0, T] × ℝ³ × ℝ`, with the time derivative within `[0, T]`. This is the first
display of the proof of Proposition 5.4, `V₁,ₜ + M V₁ + κ ∂ₛ𝗽₁ = χ̃' A₁`, and the expansion
takes it as the equation of level one. On the label cell it is the product rule applied to
the equation of the unswitched wave, and before `t₀` all terms vanish. -/
theorem genericLeadingOutput_momentum (d : w.HierarchyRegularity r h) (χ : PaperWaveCutoff t₀ T)
    (G M₀ : HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3))
    (κ₀ : HierarchyTwistedProfile T k Vec3)
    (hM : ∀ x ∈ hierarchyProfileSlab T, M₀.val.val.val x = M x.1 x.2.1)
    (hκ : ∀ x ∈ hierarchyProfileSlab T, κ₀.val.val.val x = κ x.1 x.2.1) :
    let O := HierarchyTwistedProfile.twistedHierarchyOperators d.end_pos G M₀ κ₀
    let o := genericLeadingOutput d χ G M₀ κ₀ hκ
    O.material o.V + O.phaseGrad o.p = genericLeadingSwitch d k χ := by
  let O := HierarchyTwistedProfile.twistedHierarchyOperators d.end_pos G M₀ κ₀
  let V := genericLeading d k χ
  let p := genericPressure d k χ
  change O.material V + O.phaseGrad p = _
  apply HierarchyTwistedProfile.eq_of_centeredCell
  intro t ht a ha s
  have hz : (t, a, s) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  have htD := HierarchySmoothProfile.hasDerivWithinAt_profileTime V.val.val ht a s
  have hD := htD.congr (fun u hu => (genericLeading_cell_eval d k χ hu ha s).symm)
    (genericLeading_cell_eval d k χ ht ha s).symm
  have hv := (hD.derivWithin (uniqueDiffOn_Icc d.end_pos t ht)).symm
  have hqp := (HierarchySmoothProfile.hasDerivAt_profilePhase p.val.val ht a s).deriv.symm
  have hpFun : (fun q => p.val.val.val (t, a, q)) = (fun q => χ.value t * w.leadingPressure h t a q) :=
    funext (genericPressure_cell_eval d k χ ht ha)
  rw [hpFun] at hqp
  let O₀ := HierarchySmoothProfile.hierarchyConcreteOperators d.end_pos G.val.val M₀.val.val κ₀.val.val
  change (O₀.material V.val.val).val (t, a, s) +
      (O₀.phaseGrad p.val.val).val (t, a, s) =
      (genericLeadingSwitch d k χ).val.val.val (t, a, s)
  rw [HierarchySmoothProfile.hierarchyConcreteOperators_material_apply d.end_pos
      G.val.val M₀.val.val κ₀.val.val V.val.val hz]
  change _ + (HierarchySmoothProfile.phaseGradient d.end_pos κ₀.val.val p.val.val).val (t, a, s) = _
  rw [HierarchySmoothProfile.phaseGradient_apply d.end_pos κ₀.val.val p.val.val hz,
    hM _ hz, hκ _ hz, hv, hqp, genericLeading_cell_eval d k χ ht ha, genericLeadingSwitch_cell_eval d k χ ht ha]
  exact raw_momentum d χ ht a s

private theorem velocityMultiple_reflectionOdd (reg : w.HierarchyRegularity r h)
    {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c (Icc 0 T))
    (hzero : ∀ t ∈ Icc 0 T, t < t₀ → c t = 0)
    (hEven : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t)) :
    HierarchyProfileReflectionParity (-1) (velocityMultiple reg k c hc hzero).val.val.val := by
  apply HierarchyTwistedProfile.reflectionParity_of_onSlab
  rintro ⟨t, a, s⟩ hx
  have ht : t ∈ Icc 0 T := hx.1
  simp only [hierarchyProfileReflection_apply, velocityMultiple_eval reg k ht, neg_one_smul]
  by_cases hpre : t < t₀
  · simp only [hzero t ht hpre, zero_smul, neg_zero]
  · have hact : t ∈ Icc t₀ T := ⟨le_of_not_gt hpre, ht.2⟩
    have hNeg := phaseTwistedPeriodizeCentered_neg_equivariant (k := k) (f := w.leading h)
      (t := t) (L := Neg.neg) (neg_zero : -(0 : Vec3) = 0) ?_ ?_ a s
    · rw [hNeg, smul_neg]
    · intro b q
      simp only [SeedOn.leading, radialEnvelope_neg, odd_waveProfile reg.phase_pos reg.phase_le_one q,
        hEven t hact b, mul_neg, neg_smul]
    · intro b hb q
      obtain ⟨i, hi⟩ := hb
      have hz : |b i| ≤ ‖b‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le b i
      rw [hi, abs_neg, abs_of_nonneg (by norm_num)] at hz
      exact leading_zero_outside reg t (reg.envelope_fits.le.trans hz) q

/-- If the amplitude of the seed is even in the label on `[t₀, T]`, the leading velocity
`χ A₁` changes sign under the reflection `(a, s) ↦ (-a, -s)`. The envelope is even and the
wave profile `F_h` is odd. -/
theorem genericLeading_reflectionOdd (reg : w.HierarchyRegularity r h)
    (χ : PaperWaveCutoff t₀ T) (hEven : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t)) :
    HierarchyProfileReflectionParity (-1) (genericLeading reg k χ).val.val.val :=
  velocityMultiple_reflectionOdd reg χ.smooth χ.zero_before hEven

/-- If the amplitude of the seed is even in the label on `[t₀, T]`, the switch term `χ' A₁`
changes sign under the reflection `(a, s) ↦ (-a, -s)`. -/
theorem genericLeadingSwitch_reflectionOdd (reg : w.HierarchyRegularity r h)
    (χ : PaperWaveCutoff t₀ T) (hEven : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t)) :
    HierarchyProfileReflectionParity (-1) (genericLeadingSwitch reg k χ).val.val.val :=
  velocityMultiple_reflectionOdd reg (χ.derivative_smooth reg.end_pos)
    (fun _ ht hpre => χ.derivative_zero_before reg.end_pos ht hpre) hEven

/-- If the amplitude of the seed, the gradient `M` and the wave vector `κ` are even in the
label on `[t₀, T]`, the leading pressure `χ 𝗽[A₁]` is invariant under the reflection
`(a, s) ↦ (-a, -s)`. The primitive `P_h` of the odd wave profile is even. -/
theorem genericPressure_reflectionEven (reg : w.HierarchyRegularity r h) (χ : PaperWaveCutoff t₀ T)
    (hEven : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t))
    (hM : ∀ t ∈ Icc t₀ T, Function.Even (M t))
    (hκ : ∀ t ∈ Icc t₀ T, Function.Even (κ t)) :
    HierarchyProfileReflectionParity 1 (genericPressure reg k χ).val.val.val := by
  apply HierarchyTwistedProfile.reflectionParity_of_onSlab
  rintro ⟨t, a, s⟩ hx
  have ht : t ∈ Icc 0 T := hx.1
  simp only [hierarchyProfileReflection_apply, genericPressure_eval reg k χ ht, one_smul]
  by_cases hpre : t < t₀
  · simp only [χ.zero_before t ht hpre, zero_mul]
  · have hact : t ∈ Icc t₀ T := ⟨le_of_not_gt hpre, ht.2⟩
    congr 1
    apply phaseTwistedPeriodizeCentered_neg_equivariant (L := id) rfl _ _ a s
    · intro b q
      simp only [SeedOn.leadingPressure, radialEnvelope_neg, hκ t hact b, hEven t hact b, hM t hact b,
        leadingPressurePrimitive_even reg q, id_eq]
    · intro b hb q
      obtain ⟨i, hi⟩ := hb
      have hz : |b i| ≤ ‖b‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le b i
      rw [hi, abs_neg, abs_of_nonneg (by norm_num)] at hz
      exact pressure_zero_outside reg t (reg.envelope_fits.le.trans hz) q

end LocalizedAmplitude.SeedOn

namespace HierarchyTwistedProfile.PhysicalLeadingInput

open LocalizedAmplitude LocalizedAmplitude.SeedOn

variable {T t₀ ell D C r h : ℝ} {hT : 0 < T}
  {U : Velocity} {X : ℝ → Velocity} {k : Vec3} {center : ℝ → Vec3}

local notation "I" => Icc (0 : ℝ) T
local notation "J" => Set.prod I (univ : Set Vec3)
local notation "M" => (fun t a => fderiv ℝ (U t) (X 0 t a))
local notation "K" => (fun t a => labelWaveVector X 0 a k t)

/-- The actual leading pair and both activation pieces for an arbitrary paper cutoff. For a
parent `U` with flow `X` that is smooth, periodic and odd, a localized seed `w` over it whose
amplitude is even in the label, and a cutoff `χ`, this is the leading input of the expansion:
the pair `(χ A₁, χ 𝗽[A₁])`, the switch term `χ' A₁`, the divergence correction of `χ' A₁` as
the second switch term, the equation of `genericLeadingOutput_momentum`, and the signs under
the reflection `(a, s) ↦ (-a, -s)`: velocity and switch terms odd, pressure even. With
`PhysicalApproximationData` it determines the whole expansion over the parent. -/
def ofPaperCutoff (g : ParentGeometry hT U X k) (w : SeedOn M K center t₀ T ell D C)
    (reg : w.HierarchyRegularity r h) (χ : PaperWaveCutoff t₀ T)
    (hX : IsLabelFlowOn U X I) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (U t)) (hodd : ∀ t ∈ I, Function.Odd (U t))
    (hAmp : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t)) : PhysicalLeadingInput g :=
  have hpar := g.reflection hX hU hper hodd
  have hsub : Icc t₀ T ⊆ I := Icc_subset_Icc_left reg.nonneg_start
  { output := genericLeadingOutput reg χ g.inverse g.strain g.covector g.covector_value
    leadingSwitch := genericLeadingSwitch reg k χ
    completionSwitch := complete hT g.inverse g.covector g.oscillation.covector_independent
      g.oscillation.covector_ne_zero (genericLeadingSwitch reg k χ)
    momentum := genericLeadingOutput_momentum reg χ g.inverse g.strain g.covector
      g.strain_value g.covector_value
    velocity_odd := genericLeading_reflectionOdd reg χ hAmp
    pressure_even := genericPressure_reflectionEven reg χ hAmp
      (fun _ ht => label_even_of_profile_even (f := M) g.strain_value hpar.2.1 (hsub ht))
      (fun _ ht => label_even_of_profile_even (f := K) g.covector_value hpar.2.2.1 (hsub ht))
    completionSwitch_odd := complete_reflectionOdd_of_phaseMean_zero hT g.inverse g.covector
      g.oscillation.covector_independent g.oscillation.covector_ne_zero (genericLeadingSwitch reg k χ)
      hpar.1 hpar.2.2.1 (genericLeadingSwitch_reflectionOdd reg χ hAmp)
      (genericLeadingSwitch_average_zero reg χ) }

/-- The four profiles vanish before activation and outside the supported label set. Let `S`
be a closed set of labels that contains the support of the periodized envelope. Then the
leading velocity, the leading pressure and the two switch terms of `ofPaperCutoff` vanish at
every point `(t, a, s)` of `[0, T] × ℝ³ × ℝ` with `t < t₀` or `a ∉ S`. Proposition 5.4 propagates
this to all oscillatory profiles of the expansion. For the first three profiles it is read
off from the cutoff and the envelope; the divergence correction of a profile that vanishes
on this set vanishes there too. -/
theorem ofPaperCutoff_inactive (g : ParentGeometry hT U X k) (w : SeedOn M K center t₀ T ell D C)
    (reg : w.HierarchyRegularity r h) (χ : PaperWaveCutoff t₀ T)
    (hX : IsLabelFlowOn U X I) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (U t)) (hodd : ∀ t ∈ I, Function.Odd (U t))
    (hAmp : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t))
    {S : Set Vec3} (hS : IsClosed S) (henv : Function.support (periodizeCentered (radialEnvelope ell)) ⊆ S) :
    (ofPaperCutoff g w reg χ hX hU hper hodd hAmp).Inactive t₀ S := by
  let R := hierarchyInactiveRegion T t₀ S
  have hvalues {t : ℝ} (ht : t ∈ I) (a : Vec3) (s : ℝ) (ha : t < t₀ ∨ a ∉ S) :
      (genericLeading reg k χ).val.val.val (t,a,s) = 0 ∧
      (genericPressure reg k χ).val.val.val (t,a,s) = 0 ∧
      (genericLeadingSwitch reg k χ).val.val.val (t,a,s) = 0 := by
    rw [genericLeading_eval reg k χ ht, genericPressure_eval reg k χ ht,
      genericLeadingSwitch_eval reg k χ ht]
    rcases ha with hpre | hout
    · simp only [χ.zero_before _ ht hpre, χ.derivative_zero_before hT ht hpre,
        zero_smul, zero_mul, and_self]
    · have hz : radialEnvelope ell (centeredLabel a) = 0 :=
        Function.notMem_support.mp fun hv => hout (henv hv)
      simp only [phaseTwistedPeriodizeCentered, SeedOn.leading, SeedOn.leadingPressure,
        wavePressureCoefficient, hz, mul_zero, zero_mul, zero_div, neg_zero, zero_smul, smul_zero, and_self]
  have hF : EqOn (genericLeadingSwitch reg k χ).val.val.val 0 R := by
    rintro ⟨t, a, s⟩ hx
    exact (hvalues hx.1.1 a s hx.2).2.2
  refine ⟨?_, ?_, hF, ?_⟩
  · rintro ⟨t, a, s⟩ hx
    exact (hvalues hx.1.1 a s hx.2).1
  · rintro ⟨t, a, s⟩ hx
    exact (hvalues hx.1.1 a s hx.2).2.1
  · change EqOn (complete hT g.inverse g.covector g.oscillation.covector_independent
      g.oscillation.covector_ne_zero (genericLeadingSwitch reg k χ)).val.val.val 0 R
    rw [complete_val_val_of_phaseMean_zero hT g.inverse g.covector g.oscillation.covector_independent
      g.oscillation.covector_ne_zero (genericLeadingSwitch reg k χ) (genericLeadingSwitch_average_zero reg χ)]
    exact HierarchySmoothProfile.profileCompletion_eq_zero_on_inactive hT hS g.inverse.val.val g.covector.val.val
      (genericLeadingSwitch reg k χ).val.val g.oscillation.covector_ne_zero hF

/-- The switched leading input supplies the phase mean, transversality, and exact completed switch.
If the leading input of an expansion `b` is `ofPaperCutoff`, then `b` has the record
`LeadingRelayData`: the leading pressure has zero phase average, the switch term `χ' A₁` has
zero phase average and is perpendicular to the wave vector, and the second switch term is
the divergence correction of the first. These are the properties of the leading wave under
which the estimate of Lemma 5.5 applies at the first level of the expansion. -/
theorem ofPaperCutoff_relay (g : ParentGeometry hT U X k) (w : SeedOn M K center t₀ T ell D C)
    (reg : w.HierarchyRegularity r h) (χ : PaperWaveCutoff t₀ T)
    (hX : IsLabelFlowOn U X I) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (U t)) (hodd : ∀ t ∈ I, Function.Odd (U t))
    (hAmp : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t))
    {p : Pressure} {depth : ℕ} (b : PhysicalApproximationData g p depth)
    (hLeading : b.leading = ofPaperCutoff g w reg χ hX hU hper hodd hAmp) :
    b.LeadingRelayData := by
  constructor
  · intro t ht x
    rw [hLeading]
    exact genericPressure_phaseMean_zero reg χ ht x
  · change profilePhaseAverage hT b.leading.leadingSwitch = 0
    rw [hLeading]
    exact genericLeadingSwitch_average_zero reg χ
  · intro t ht x s
    rw [hLeading]
    have hw := genericLeadingSwitch_transverse reg χ g.covector g.covector_value (t,x,s)
      ⟨ht,mem_univ _⟩
    have he := g.oscillation.covector_independent (t,x,0) ⟨ht,mem_univ _⟩ s
    change g.covector.val.val.val (t,x,s) = g.covector.val.val.val (t,x,0) at he
    rw [he] at hw
    exact hw
  · rw [hLeading]
    rfl

end HierarchyTwistedProfile.PhysicalLeadingInput

end
end TorusEuler
