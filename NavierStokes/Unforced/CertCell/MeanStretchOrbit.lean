/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.TailAngularPlane
public import NavierStokes.Unforced.Cert.CoerciveStretchTorus
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# From space-time to almost every orbit of time shifts and rotations

A mean over a period and over all rotations is taken on the orbit of a point `p` of the half plane,
so facts that hold almost everywhere in space-time have to pass to almost every orbit. By
`Breakdown.CertCell.Bridge.Internal.MeanStretch.ae_memLp_orbit`, a measurable `u` that is square
integrable over a period times every ball is in `L²` on the orbit of almost every `p`.
`NavierStokes.Unforced.CertCell.MeanStretchModeSum` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpandLattice` use it, and three assembly modules
use `ae_aestronglyMeasurable_orbit`.

## Motivation

The mean of a density over a period and over all rotations is taken on the orbit of a point
of the half plane. Facts that hold almost everywhere in space-time, such as measurability or
square integrability, must be passed to almost every orbit. This module proves these
measure-theoretic steps. It serves the passage from space-time integrals to forms on the
half plane in the cell layer (question `unforced`).

## The idea

The map `(p, (τ, φ)) ↦ (τ, R_φ (planePoint p))` sends the half plane times the plane to
space-time; here `planePoint (r, z) = (r, 0, z)` and `R_φ` is the rotation about the axis. It
is cylindrical coordinates with an extra time variable, so it maps null sets to null sets
backwards. Hence a property that holds almost everywhere in space-time holds, for almost
every `p`, at almost every point of the orbit of `p`. For integrals the change of variables is
`∫∫ F dy dτ = ∫ r ∫∫ F(τ, R_φ (planePoint p)) dφ dτ dp`. If the integral of `F` over a period
times every ball is finite, then the inner integral is finite for almost every `p`. Applied
to `|u|²` this gives square integrability on almost every orbit.

## Main results

* **all** `Breakdown.CertCell.Bridge.Internal.MeanStretch.ae_memLp_orbit`: if `u` is
  measurable on space-time and `∫₀¹ ∫_{|y| ≤ R} |u|²` is finite for every `R`, then for almost
  every `p` of the half plane `(τ, φ) ↦ u τ (R_φ (planePoint p))` is in `L²` of the box
  `(0, 1] × (0, 2π]`.
* **all** `Breakdown.CertCell.Bridge.Internal.MeanStretch.ae_aestronglyMeasurable_orbit`: for
  a measurable function on space-time, its restriction to the orbit of `p` is measurable for
  almost every `p` of the half plane.
* **all** `Breakdown.CertCell.Bridge.Internal.MeanStretch.quasiMeasurePreserving_orbitPair`:
  the map above is quasi measure preserving from the half plane times the plane to
  space-time.
* **all** `Breakdown.CertCell.Bridge.Internal.MeanStretch.ae_orbit`: a property that holds
  almost everywhere in space-time holds on almost every orbit, almost everywhere.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.MeanStretch.lintegral_orbit_cylindrical`:
  for measurable `F ≥ 0`, the integral over `r > 0`, all `z`, with the weight `r`, of the integral
  of `F (τ, R_φ (planePoint p))` over `τ ∈ (0, 1]` and `φ ∈ (-π, π)` equals the integral of `F` over
  `(0, 1]` times space.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.MeanStretch.ae_lintegral_orbit_lt_top`: if
  the integral of `F` over `(0, 1]` times the ball of radius `N` is finite for every `N`, then the
  integral of `F` over the orbit box is finite for almost every `p` of the half plane.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.MeanStretch.boxMeasure_ac`: the measure of
  the box is absolutely continuous with respect to the measure of the plane.

There are 4 further lemmas.

## Relations

The module imports `NavierStokes.Unforced.CertCell.TailAngularPlane` and
`NavierStokes.Unforced.Cert.CoerciveStretchTorus`. Its results are used in
`NavierStokes.Unforced.CertCell.MeanStretchModeSum`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpandLattice`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsSection`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFactsGiven` and
`NavierStokes.Unforced.CertCell.AssemblyExteriorStretchPointwise`.

## What stays open

Nothing: the lemmas are proved in full generality as stated. They do not mention the
equations.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

namespace Internal.MeanStretch

open TailBand Coercive.Internal.ModeRotation Coercive.RotationInternal

/-- The map `(p, (τ, φ)) ↦ (τ, axialRot φ (planePoint p))` is quasi measure preserving from
`halfPlane` times the plane to space-time. That is, the preimage of a null set of `ℝ × ℝ³` is a null
set. -/
theorem quasiMeasurePreserving_orbitPair :
    QuasiMeasurePreserving
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) => ((w.2.1, axialRot w.2.2 (planePoint w.1)) : ℝ × Space))
      ((volume.restrict halfPlane).prod (volume : Measure (ℝ × ℝ))) volume := by
  have h1 := quasiMeasurePreserving_orbitPlane
  have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ ((ℝ × ℝ) × ℝ) × ℝ)
      ((volume.restrict halfPlane).prod ((volume : Measure ℝ).prod volume))
      (((volume.restrict halfPlane).prod volume).prod volume) :=
    MeasurePreserving.symm _ (measurePreserving_prodAssoc _ _ _)
  exact h1.comp h2.quasiMeasurePreserving

/-- A property that holds almost everywhere in space-time holds on almost every orbit, almost
everywhere. That is, for almost every `p` of `halfPlane` it holds at
`(τ, axialRot φ (planePoint p))` for almost every `(τ, φ)`. -/
theorem ae_orbit {P : ℝ × Space → Prop} (h : ∀ᵐ z, P z) :
    ∀ᵐ p ∂(volume.restrict halfPlane), ∀ᵐ θ : ℝ × ℝ, P (θ.1, axialRot θ.2 (planePoint p)) :=
  Measure.ae_ae_of_ae_prod (quasiMeasurePreserving_orbitPair.ae h)

/-- For a measurable `u` on space-time, `(τ, φ) ↦ u (τ, axialRot φ (planePoint p))` is measurable
for almost every `p` of `halfPlane`. -/
theorem ae_aestronglyMeasurable_orbit {X : Type*} [NormedAddCommGroup X] {u : ℝ × Space → X}
    (hu : AEStronglyMeasurable u volume) :
    ∀ᵐ p ∂(volume.restrict halfPlane),
      AEStronglyMeasurable (fun θ : ℝ × ℝ => u (θ.1, axialRot θ.2 (planePoint p))) volume :=
  (hu.comp_quasiMeasurePreserving quasiMeasurePreserving_orbitPair).prodMk_left

theorem boxMeasure_eq_prod : boxMeasure = ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
    (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := rfl

/-- The measure `boxMeasure`, the Lebesgue measure on the box `(0, 1] × (0, 2π]`, is absolutely
continuous with respect to the Lebesgue measure of the plane. -/
theorem boxMeasure_ac : boxMeasure ≪ ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rw [boxMeasure_eq_prod]
  exact Measure.AbsolutelyContinuous.prod (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

theorem continuous_orbit (p : ℝ × ℝ) :
    Continuous (fun θ : ℝ × ℝ => ((θ.1, axialRot θ.2 (planePoint p)) : ℝ × Space)) := by
  have h := Internal.AngularPlane.continuous_orbitPlane
  have hg : Continuous (fun θ : ℝ × ℝ => ((p, θ.2) : (ℝ × ℝ) × ℝ)) := continuous_const.prodMk continuous_snd
  have h2 := h.comp hg
  exact continuous_fst.prodMk h2

theorem measurable_orbitSlice (F : ℝ × Space → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun x : (ℝ × ℝ) × ℝ => ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi, F (x.2, axialRot φ (planePoint x.1))) := by
  have horb := Internal.AngularPlane.continuous_orbitPlane
  have h1 : Measurable (fun w : ((ℝ × ℝ) × ℝ) × ℝ => ((w.1.1, w.2) : (ℝ × ℝ) × ℝ)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h3 := horb.measurable.comp h1
  have hg := (measurable_snd.comp measurable_fst).prodMk h3
  have hm := hF.comp hg
  have := hm.lintegral_prod_right' (ν := volume.restrict (Set.Ioo (-Real.pi) Real.pi))
  exact this

/-- For measurable `F ≥ 0`, `∫ r ∫∫ F (τ, axialRot φ (planePoint p)) dφ dτ dp` equals the integral
of `F` over `(0, 1]` times space. The outer integral is over `p = (r, z)` with `r > 0` and all `z`,
the inner one over `τ ∈ (0, 1]` and `φ ∈ (-π, π)`. -/
theorem lintegral_orbit_cylindrical (F : ℝ × Space → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ), ENNReal.ofReal p.1 *
        ∫⁻ τ in Set.Ioc (0 : ℝ) 1, ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi, F (τ, axialRot φ (planePoint p))
      = ∫⁻ τ in Set.Ioc (0 : ℝ) 1, ∫⁻ y, F (τ, y) := by
  have hK := measurable_orbitSlice F hF
  have hcyl : ∀ τ : ℝ, ∫⁻ y, F (τ, y) = ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ), ENNReal.ofReal p.1 *
      ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi, F (τ, axialRot φ (planePoint p)) := fun τ =>
    lintegral_eq_cylindrical (fun y => F (τ, y)) (hF.comp (measurable_const.prodMk measurable_id))
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (ν := volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)))
    (f := fun τ p => ENNReal.ofReal p.1 * ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi, F (τ, axialRot φ (planePoint p)))
    (((ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_snd)).mul
      (hK.comp (measurable_snd.prodMk measurable_fst))).aemeasurable)
  simp_rw [hcyl]
  rw [hswap]
  refine lintegral_congr fun p => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Let `F ≥ 0` be measurable with finite integral over `(0, 1]` times the ball of radius `N`, for
every `N`. Then for almost every `p` of `halfPlane` the integral of
`F (τ, axialRot φ (planePoint p))` over the box `(0, 1] × (0, 2π]` is finite. -/
theorem ae_lintegral_orbit_lt_top (F : ℝ × Space → ℝ≥0∞) (hF : Measurable F)
    (hfin : ∀ N : ℕ, ∫⁻ τ in Set.Ioc (0 : ℝ) 1, ∫⁻ y in Metric.closedBall (0 : Space) N, F (τ, y) < ⊤) :
    ∀ᵐ p ∂(volume.restrict halfPlane), ∫⁻ θ, F (θ.1, axialRot θ.2 (planePoint p)) ∂boxMeasure < ⊤ := by
  have step : ∀ N : ℕ, ∀ᵐ p ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ))),
      ‖planePoint p‖ ≤ N →
        ∫⁻ τ in Set.Ioc (0 : ℝ) 1, ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi, F (τ, axialRot φ (planePoint p)) < ⊤ := by
    intro N
    have hmS : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Metric.closedBall (0 : Space) N) :=
      MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
    have hFN : Measurable (((Set.univ : Set ℝ) ×ˢ Metric.closedBall (0 : Space) N).indicator F) :=
      hF.indicator hmS
    have hval : ∀ τ y, ((Set.univ : Set ℝ) ×ˢ Metric.closedBall (0 : Space) N).indicator F (τ, y)
        = (Metric.closedBall (0 : Space) N).indicator (fun y => F (τ, y)) y := by
      intro τ y
      by_cases hy : y ∈ Metric.closedBall (0 : Space) N
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (Set.mem_prod.2 ⟨Set.mem_univ _, hy⟩)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h => hy (Set.mem_prod.1 h).2)]
    have hI := lintegral_orbit_cylindrical _ hFN
    have hfinN : ∫⁻ τ in Set.Ioc (0 : ℝ) 1, ∫⁻ y, ((Set.univ : Set ℝ) ×ˢ Metric.closedBall (0 : Space) N).indicator F (τ, y) < ⊤ := by
      refine lt_of_le_of_lt (le_of_eq ?_) (hfin N)
      refine lintegral_congr fun τ => ?_
      simp_rw [hval]
      rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    rw [← hI] at hfinN
    have hm2 := (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((measurable_orbitSlice _ hFN).lintegral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) 1)))
    filter_upwards [ae_lt_top hm2 hfinN.ne, ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp hpS hpN
    have hp1 : (0 : ℝ) < p.1 := hpS.1
    have hlt : ∫⁻ τ in Set.Ioc (0 : ℝ) 1, ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
        ((Set.univ : Set ℝ) ×ˢ Metric.closedBall (0 : Space) N).indicator F (τ, axialRot φ (planePoint p)) < ⊤ := by
      rcases ENNReal.mul_lt_top_iff.1 hp with h | h | h
      · exact h.2
      · exact absurd h (by simp [hp1])
      · exact (le_of_eq h).trans_lt ENNReal.zero_lt_top
    refine lt_of_le_of_lt (le_of_eq ?_) hlt
    refine lintegral_congr fun τ => lintegral_congr fun φ => ?_
    rw [hval, Set.indicator_of_mem]
    rw [Metric.mem_closedBall, dist_zero_right, rot_norm]
    exact hpN
  have hall := ae_all_iff.2 step
  have hS : ∀ᵐ p ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ))),
      ∫⁻ θ, F (θ.1, axialRot θ.2 (planePoint p)) ∂boxMeasure < ⊤ := by
    filter_upwards [hall] with p hp
    obtain ⟨N, hN⟩ := exists_nat_ge ‖planePoint p‖
    have h1 := hp N hN
    have hm0 := hF.comp (continuous_orbit p).measurable
    have hm : Measurable (fun θ : ℝ × ℝ => F (θ.1, axialRot θ.2 (planePoint p))) := hm0
    have hprod : ∫⁻ θ, F (θ.1, axialRot θ.2 (planePoint p)) ∂boxMeasure
        = ∫⁻ τ in Set.Ioc (0 : ℝ) 1, ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), F (τ, axialRot φ (planePoint p)) :=
      lintegral_prod _ hm.aemeasurable
    rw [hprod]
    have hwin : ∀ τ, ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), F (τ, axialRot φ (planePoint p))
        ≤ (∫⁻ φ in Set.Ioo (-Real.pi) Real.pi, F (τ, axialRot φ (planePoint p)))
          + ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi, F (τ, axialRot φ (planePoint p)) := by
      intro τ
      refine lintegral_Ioc_le_add_lintegral_Ioo (fun φ => F (τ, axialRot φ (planePoint p))) fun φ => ?_
      rw [show φ + 2 * Real.pi = φ + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Internal.AngularPlane.axialRot_add_int_mul]
    have hmφ0 := (measurable_orbitSlice F hF).comp ((measurable_const (a := p)).prodMk measurable_id)
    have hmφ : Measurable (fun τ : ℝ => ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi, F (τ, axialRot φ (planePoint p))) := hmφ0
    refine lt_of_le_of_lt (lintegral_mono hwin) ?_
    rw [lintegral_add_left hmφ]
    exact ENNReal.add_lt_top.2 ⟨h1, h1⟩
  exact ae_restrict_of_ae_restrict_of_subset (Set.prod_mono le_rfl (Set.subset_univ _)) hS


/-- Let `u` be measurable on space-time with `∫₀¹ ∫_{|y| ≤ R} |u|²` finite for every `R`. Then for
almost every `p` of `halfPlane`, `(τ, φ) ↦ u τ (axialRot φ (planePoint p))` is in `L²` of the box
`(0, 1] × (0, 2π]`. -/
theorem ae_memLp_orbit {E : Type*} [NormedAddCommGroup E] {u : ℝ → Space → E}
    (hu : AEStronglyMeasurable (fun z : ℝ × Space => u z.1 z.2) volume)
    (hfin : ∀ R : ℝ, ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y in Metric.closedBall (0 : Space) R,
      ENNReal.ofReal (‖u σ y‖ ^ 2) < ⊤) :
    ∀ᵐ p ∂(volume.restrict halfPlane),
      MemLp (fun θ : ℝ × ℝ => u θ.1 (axialRot θ.2 (planePoint p))) 2 boxMeasure := by
  obtain ⟨w, hw, heq⟩ : ∃ w : ℝ × Space → E, StronglyMeasurable w ∧ (fun z : ℝ × Space => u z.1 z.2) =ᵐ[volume] w :=
    ⟨hu.mk _, hu.stronglyMeasurable_mk, hu.ae_eq_mk⟩
  have hF : Measurable (fun z : ℝ × Space => ENNReal.ofReal (‖w z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hw.norm.measurable.pow_const 2)
  have hG : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (‖u z.1 z.2‖ ^ 2)) volume :=
    (hu.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hvol : (volume : Measure (ℝ × Space)) = (volume : Measure ℝ).prod (volume : Measure Space) := rfl
  have hfinF : ∀ N : ℕ, ∫⁻ τ in Set.Ioc (0 : ℝ) 1, ∫⁻ y in Metric.closedBall (0 : Space) N,
      ENNReal.ofReal (‖w (τ, y)‖ ^ 2) < ⊤ := by
    intro N
    have hGr : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (‖u z.1 z.2‖ ^ 2))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Metric.closedBall (0 : Space) N))) := by
      rw [Measure.prod_restrict, ← hvol]
      exact hG.restrict
    have e1 : ∫⁻ τ in Set.Ioc (0 : ℝ) 1, ∫⁻ y in Metric.closedBall (0 : Space) N,
        ENNReal.ofReal (‖w (τ, y)‖ ^ 2)
        = ∫⁻ z in Set.Ioc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) N, ENNReal.ofReal (‖w z‖ ^ 2) := by
      rw [hvol, ← Measure.prod_restrict, lintegral_prod _ hF.aemeasurable]
    have e2 : ∫⁻ τ in Set.Ioc (0 : ℝ) 1, ∫⁻ y in Metric.closedBall (0 : Space) N, ENNReal.ofReal (‖u τ y‖ ^ 2)
        = ∫⁻ z in Set.Ioc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) N, ENNReal.ofReal (‖u z.1 z.2‖ ^ 2) := by
      rw [hvol, ← Measure.prod_restrict, lintegral_prod _ hGr]
    have e3 : ∫⁻ z in Set.Ioc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) N, ENNReal.ofReal (‖w z‖ ^ 2)
        = ∫⁻ z in Set.Ioc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) N, ENNReal.ofReal (‖u z.1 z.2‖ ^ 2) := by
      refine lintegral_congr_ae (ae_restrict_of_ae (heq.mono fun z hz => ?_))
      simp only at hz ⊢
      rw [hz]
    rw [e1, e3, ← e2]
    exact lt_of_le_of_lt (lintegral_mono_set Set.Ioc_subset_Icc_self) (hfin N)
  filter_upwards [ae_lintegral_orbit_lt_top _ hF hfinF, ae_orbit heq] with p hp hpe
  have hm0 := hw.comp_measurable (continuous_orbit p).measurable
  have hmem : MemLp (fun θ : ℝ × ℝ => w (θ.1, axialRot θ.2 (planePoint p))) 2 boxMeasure := by
    have hae : AEStronglyMeasurable (fun θ : ℝ × ℝ => w (θ.1, axialRot θ.2 (planePoint p))) boxMeasure :=
      hm0.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hae]
    refine ⟨hae.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun θ => by positivity)]
    exact hp
  refine hmem.ae_eq (boxMeasure_ac.ae_le ?_)
  filter_upwards [hpe] with θ hθ
  exact hθ.symm

end Internal.MeanStretch

end Bridge

end CertCell

end Breakdown
