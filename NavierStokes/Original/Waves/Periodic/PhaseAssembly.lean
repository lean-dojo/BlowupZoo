/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Periodic.PeriodizedWaveBounds
import NavierStokes.Original.Waves.Physical.Particular

/-!
# A periodic phase that keeps the native clock

These periodic phases feed the wave construction of Section 7.1 (Lemma 7.1).
An explicit compact smooth cutoff has a plateau around the whole
native core. Its clock-weighted copies are summed over the common cover, so the
phase is periodic on the full auxiliary lift. On each padded wave core it agrees
with the original clock, together with every derivative, because only one copy
meets that core.

## Main definitions

* `ClockWindow`: the rectangle and padding for the clock cutoff.
* `periodicClock`: the periodized clock-weighted cutoff sum.

## Main results

* `periodicClock_periodic`: the phase is periodic on the auxiliary lift.
* `periodicClock_germ`: on each padded core it agrees with the native clock.
-/

noncomputable section

namespace NavierStokes.PeriodicPhaseAssembly

open Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators
open CommonCoverSolve TorusInverse TorusAverages

/-- A concrete smooth interval cutoff. Its plateau includes an extra
padding interval on each side of `[a,b]`. -/
noncomputable def intervalCutoff (a b d x : ℝ) : ℝ :=
  Real.smoothTransition ((x - (a - 2 * d)) / d) *
    Real.smoothTransition (((b + 2 * d) - x) / d)

/-- Input geometry for the compact clock cutoff. The full sampled native
path and all wave cutoff supports are placed inside `core`. -/
structure ClockWindow where
  /-- The lower left corner of the core rectangle. -/
  lower : Plane
  /-- The upper right corner of the core rectangle. -/
  upper : Plane
  /-- The padding width added on each side of the core. -/
  padding : ℝ
  /-- The padding added around the core clock rectangle is positive. -/
  padding_pos : 0 < padding

namespace ClockWindow

variable (w : ClockWindow)

/-- The closed rectangle that must contain the native path and wave supports. -/
noncomputable def core : Set Plane :=
  Icc w.lower.1 w.upper.1 ×ˢ Icc w.lower.2 w.upper.2

/-- The open rectangle, padded once, on which the clock cutoff equals one. -/
noncomputable def plateau : Set Plane :=
  Ioo (w.lower.1 - w.padding) (w.upper.1 + w.padding) ×ˢ
    Ioo (w.lower.2 - w.padding) (w.upper.2 + w.padding)

/-- The closed rectangle, padded twice, that contains the support of the cutoff. -/
noncomputable def outer : Set Plane :=
  Icc (w.lower.1 - 2 * w.padding) (w.upper.1 + 2 * w.padding) ×ˢ
    Icc (w.lower.2 - 2 * w.padding) (w.upper.2 + 2 * w.padding)

/-- The product clock cutoff, built from one interval cutoff in each coordinate. -/
noncomputable def cutoff (z : Plane) : ℝ :=
  intervalCutoff w.lower.1 w.upper.1 w.padding z.1 *
    intervalCutoff w.lower.2 w.upper.2 w.padding z.2

/-- The core rectangle is compact. -/
theorem core_compact : IsCompact w.core := isCompact_Icc.prod isCompact_Icc

/-- The outer rectangle is compact. -/
private theorem outer_compact : IsCompact w.outer := isCompact_Icc.prod isCompact_Icc

/-- The plateau rectangle is open. -/
private theorem plateau_open : IsOpen w.plateau := isOpen_Ioo.prod isOpen_Ioo

/-- The core lies inside the plateau. -/
private theorem core_subset_plateau : w.core ⊆ w.plateau := by
  rintro z ⟨⟨hl1, hu1⟩, ⟨hl2, hu2⟩⟩
  have hd := w.padding_pos
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The core lies inside the outer rectangle. -/
theorem core_subset_outer : w.core ⊆ w.outer := by
  rintro z ⟨⟨hl1, hu1⟩, ⟨hl2, hu2⟩⟩
  have hd := w.padding_pos
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The clock cutoff is smooth. -/
theorem cutoff_contDiff : ContDiff ℝ ∞ w.cutoff := by
  have h (a b : ℝ) : ContDiff ℝ ∞ (intervalCutoff a b w.padding) :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  exact ((h _ _).comp contDiff_fst).mul ((h _ _).comp contDiff_snd)

/-- The clock cutoff is supported in the outer rectangle. -/
theorem cutoff_support : support w.cutoff ⊆ w.outer := by
  have hd := w.padding_pos
  have h (a b : ℝ) : support (intervalCutoff a b w.padding) ⊆
      Icc (a - 2 * w.padding) (b + 2 * w.padding) := by
    intro x hx
    have hne := mul_ne_zero_iff.mp hx
    constructor
    · by_contra hn
      exact hne.1 (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le))
    · by_contra hn
      exact hne.2 (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le))
  intro z hz
  have hne := mul_ne_zero_iff.mp hz
  exact ⟨h _ _ hne.1, h _ _ hne.2⟩

/-- The clock cutoff has compact support. -/
theorem cutoff_compact : HasCompactSupport w.cutoff :=
  HasCompactSupport.of_support_subset_isCompact w.outer_compact w.cutoff_support

/-- The clock cutoff equals one on the plateau. -/
private theorem cutoff_one {z : Plane} (hz : z ∈ w.plateau) : w.cutoff z = 1 := by
  have hd := w.padding_pos
  have h {a b x : ℝ} (ha : a - w.padding ≤ x) (hb : x ≤ b + w.padding) :
      intervalCutoff a b w.padding x = 1 := by
    have h1 : 1 ≤ (x - (a - 2 * w.padding)) / w.padding := (le_div_iff₀ hd).2 (by linarith)
    have h2 : 1 ≤ ((b + 2 * w.padding) - x) / w.padding := (le_div_iff₀ hd).2 (by linarith)
    simp only [intervalCutoff, Real.smoothTransition.one_of_one_le h1,
      Real.smoothTransition.one_of_one_le h2, mul_one]
  simp only [cutoff, h hz.1.1.le hz.1.2.le, h hz.2.1.le hz.2.2.le, mul_one]

/-- Near every core point the clock cutoff is the constant one. -/
theorem cutoff_germ {z : Plane} (hz : z ∈ w.core) : w.cutoff =ᶠ[𝓝 z] fun _ ↦ 1 :=
  eventually_of_mem (w.plateau_open.mem_nhds (w.core_subset_plateau hz))
    (fun _ hx ↦ w.cutoff_one hx)

end ClockWindow

/-- The clock `z ↦ χ(z) z₂`, summed over all cover copies. -/
noncomputable def periodicClock (g : Geometry) (χ : Plane → ℝ) (Y : Plane) : ℝ :=
  ∑' k : Frequency, χ (g.coordinates k Y) * (g.coordinates k Y).2

/-- The periodic clock is smooth: near every point it is a finite sum of smooth copies. -/
theorem periodicClock_contDiff (g : Geometry) (w : ClockWindow) :
    ContDiff ℝ ∞ (periodicClock g w.cutoff) := by
  have hf : ContDiff ℝ ∞ fun z : Plane ↦ w.cutoff z * z.2 := w.cutoff_contDiff.mul contDiff_snd
  have hc : HasCompactSupport fun z : Plane ↦ w.cutoff z * z.2 := w.cutoff_compact.mul_right
  rw [contDiff_iff_contDiffAt]
  intro Y
  obtain ⟨J, hJ⟩ := g.finite_copy_cutoffs hc (‖Y‖ + 1)
  have hloc : periodicClock g w.cutoff =ᶠ[𝓝 Y]
      fun Z ↦ ∑ k ∈ J, w.cutoff (g.coordinates k Z) * (g.coordinates k Z).2 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖Y‖ < ‖Y‖ + 1 by linarith)] with Z hZ
    exact tsum_eq_sum fun k hk ↦ hJ Z hZ.le k hk
  exact (ContDiff.sum fun k _ ↦ hf.comp (g.coordinates_contDiff k)).contDiffAt
    |>.congr_of_eventuallyEq hloc

/-- The periodic clock is invariant under lattice translations. -/
theorem periodicClock_periodic (g : Geometry) (χ : Plane → ℝ) (Y : Plane) (n : Frequency) :
    periodicClock g χ (Y + latticePoint n) = periodicClock g χ Y := by
  change PeriodizedWaveBounds.copySum
    (fun k Y ↦ χ (g.coordinates k Y) * (g.coordinates k Y).2) (Y + latticePoint n) = _
  apply PeriodizedWaveBounds.copySum_translate _ (fun Z ↦ Z + latticePoint n)
    (Equiv.addRight (coverIndex g.gap n))
  intro k Z
  exact congrArg (fun z ↦ χ z * z.2) (g.coordinates_deck k n Z)

/-- The periodic clock of a refined geometry is the coarse clock composed with the cover power
map. -/
theorem periodicClock_refine (g : Geometry) (χ : Plane → ℝ) (d : ℕ) (Y : Plane) :
    periodicClock (CopySolveCompatibility.refineGeometry g d) χ Y =
      periodicClock g χ (coverPower d Y) :=
  CopySolveCompatibility.native_copy_sum_refine g d (fun z ↦ χ z * z.2) Y

section Germs

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedSpace ℝ P] in
/-- Exact clock agreement on a neighborhood of every closed native core.
The geometric input is injectivity of the larger padded support cell. -/
theorem periodicClock_germ (g : Geometry) (w : ClockWindow)
    (hinj : InjOn quotientPoint ((fun z ↦ g.center + g.basis z) '' w.outer))
    (k : Frequency) {z : P × Plane} (hz : g.coordinates k z.2 ∈ w.core) :
    (fun x : P × Plane ↦ periodicClock g w.cutoff x.2) =ᶠ[𝓝 z]
      fun x ↦ (g.coordinates k x.2).2 := by
  let K := PeriodizedWaveBounds.nativeCells (P := P) (fun _ ↦ g) (fun _ ↦ w.outer)
    (fun _ ↦ w.outer_compact) (fun _ ↦ hinj)
  let f (j : Frequency) (x : P × Plane) : ℝ :=
    w.cutoff (g.coordinates j x.2) * (g.coordinates j x.2).2
  have hs : ∀ j, support (f j) ⊆ K.carrier 0 j := by
    intro j x hx
    exact w.cutoff_support (mul_ne_zero_iff.mp hx).1
  have he := PeriodizedWaveBounds.copySum_germ K 0 f hs (w.core_subset_outer hz)
  have hc : Continuous (fun x : P × Plane ↦ g.coordinates k x.2) :=
    (g.coordinates_contDiff k).continuous.comp continuous_snd
  filter_upwards [he, hc.continuousAt.preimage_mem_nhds
    (w.plateau_open.mem_nhds (w.core_subset_plateau hz))] with x hx hp
  change (∑' j : Frequency, w.cutoff (g.coordinates j x.2) * (g.coordinates j x.2).2) = _ at hx ⊢
  change _ = w.cutoff (g.coordinates k x.2) * (g.coordinates k x.2).2 at hx
  rw [hx, w.cutoff_one hp, one_mul]

end Germs

end NavierStokes.PeriodicPhaseAssembly
