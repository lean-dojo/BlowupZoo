/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstanceMomentUpper

/-!
# From almost every point of space-time to almost every orbit over the half plane

A property that holds almost everywhere in space-time holds, for almost every `(r, z)` with `r > 0`,
at almost every point of the orbit of `(r, 0, z)` under time shifts and rotations about the axis.
This is `Breakdown.CertCell.Assembly.Internal.RowIdentity.ae_slice_of_ae`, a consequence of Fubini's
theorem for the orbit map. In the same way
`Breakdown.CertCell.Assembly.Internal.RowIdentity.ae_slice_integrable` shows that a locally
integrable function is integrable on almost every orbit.
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowCoupling`,
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowRight` and
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowTransport` use these lemmas.

## Motivation

The equations of a perturbation hold almost everywhere in space-time. The cell calculus works
with modes at points `(r, z)` of the half plane, which are means over the orbit of the point
under time shifts and rotations about the axis. This module passes from the first kind of
statement to the second. It serves the cell calculus of the chain from a cell system
(question `unforced`): the row identity of the row moment expansion.

## The idea

The map `((r, z), (τ, φ)) ↦ (τ, rot_φ (r, 0, z))` sends the product of the open half plane
with a period of time and angle to space-time, and null sets pull back to null sets
(`orbit_quasiMeasurePreserving`). By the theorem of Fubini a property that holds almost
everywhere in space-time holds, for almost every `(r, z)` with `r > 0`, at almost every point
of the orbit. In the same way a locally integrable function is integrable on almost every
orbit. A mode is linear in the field, so an identity between fields that holds almost
everywhere on an orbit gives the same identity between the modes at the point.

## Main results

* **general lemma** `Breakdown.CertCell.Assembly.Internal.RowIdentity.ae_slice_of_ae`: if `Q` holds
  for almost every `(σ, y)`, then for almost every `p` with `p.1 > 0` it holds at
  `(τ, rot_φ (planePoint p))` for almost every `(τ, φ)` of the slice measure.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.RowIdentity.ae_slice_integrable`: a
  locally integrable function on space-time is integrable on the orbit of almost every `p` with
  `p.1 > 0`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.RowIdentity.ae_plane_of_ae_space`: if `E`
  vanishes almost everywhere in space and, for almost every `p`, vanishing at one point of
  the orbit implies vanishing at `planePoint p`, then `E` vanishes at `planePoint p` for
  almost every `p` with `p.1 > 0`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.RowIdentity.labelVel_sum_of_slice`: if `F`
  is a finite real combination of fields `X_k` almost everywhere on the orbit of `p`, and the
  `X_k` are integrable on the orbit, then each mode of `F` at `p` is the same combination of
  the modes of the `X_k`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.RowIdentity.orbit_quasiMeasurePreserving`:
  the orbit map pulls null sets of the period measure back to null sets.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.RowIdentity.norm_orbit_sq`: the points of
  the orbit of `p` have squared norm `p.1² + p.2²` when `p.1 ≥ 0`.

And 3 further lemmas on the orbit measure and the slice measure.

## Relations

The module uses the orbit map and its measures from
`NavierStokes.Unforced.CertCell.InstanceMomentUpperOrbit`, through
`NavierStokes.Unforced.CertCell.InstanceMomentUpper`.
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowCoupling`,
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowRight` and
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowTransport` use its lemmas.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory Set

noncomputable section

namespace Breakdown.CertCell.Assembly.Internal.RowIdentity

open Breakdown Breakdown.CertCell
open Instance.Internal.MomentUpper

/-- The orbit map `orbit`, `((r, z), (τ, φ)) ↦ (τ, R_φ (r, 0, z))`, pulls null sets of
`periodMeasure` back to null sets of `orbitMeasure`. -/
theorem orbit_quasiMeasurePreserving : QuasiMeasurePreserving orbit orbitMeasure periodMeasure := by
  refine ⟨measurable_orbit.aemeasurable, ?_⟩
  have h := orbitMeasure_ac.map measurable_orbit
  rwa [map_orbit] at h

theorem orbitMeasure_eq : orbitMeasure = (volume.restrict openHalf).prod sliceMeasure := rfl

/-- If `Q` holds for almost every `(σ, y)`, then for almost every `p` with `p.1 > 0` it holds at
almost every point of the orbit of `p`. The points of the orbit are
`(τ, axialRot φ (planePoint p))`, with `(τ, φ)` taken for `sliceMeasure`, the Lebesgue measure on
`(0, 1] × (0, 2π]`. -/
theorem ae_slice_of_ae {Q : ℝ × Space → Prop} (h : ∀ᵐ z : ℝ × Space, Q z) :
    ∀ᵐ p : ℝ × ℝ, 0 < p.1 → ∀ᵐ s ∂sliceMeasure, Q (s.1, axialRot s.2 (planePoint p)) := by
  have h1 : ∀ᵐ z ∂periodMeasure, Q z := by
    rw [periodMeasure_eq]; exact ae_restrict_of_ae h
  have h2 : ∀ᵐ w ∂orbitMeasure, Q (orbit w) := orbit_quasiMeasurePreserving.ae h1
  rw [orbitMeasure_eq] at h2
  have h3 := Measure.ae_ae_of_ae_prod h2
  rw [ae_restrict_iff' measurableSet_openHalf] at h3
  filter_upwards [h3] with p hp hp1
  exact hp ⟨hp1, trivial⟩

theorem sliceMeasure_eq : sliceMeasure = volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc 0 (2 * Real.pi)) := by
  rw [sliceMeasure, Measure.prod_restrict, Measure.volume_eq_prod]

theorem sliceMeasure_ne_zero : sliceMeasure ≠ 0 := by
  intro h
  have h1 : sliceMeasure univ = 0 := by rw [h]; rfl
  rw [sliceMeasure_eq, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioc, Real.volume_Ioc] at h1
  simp only [sub_zero, mul_eq_zero, ENNReal.ofReal_eq_zero] at h1
  rcases h1 with h1 | h1
  · norm_num at h1
  · have := Real.pi_pos; linarith

/-- The points of the orbit of `p` have squared norm `p.1² + p.2²` when `p.1 ≥ 0`. -/
theorem norm_orbit_sq (p : ℝ × ℝ) (hp : 0 ≤ p.1) (φ : ℝ) :
    ‖axialRot φ (planePoint p)‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [norm_sq_pointPlane, pointPlane_orbit hp]

/-- A locally integrable function on space-time is integrable on the orbit of almost every `p` with
`p.1 > 0`. -/
theorem ae_slice_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : ℝ × Space → E}
    (hX : LocallyIntegrable X volume) :
    ∀ᵐ p : ℝ × ℝ, 0 < p.1 → Integrable (fun s : ℝ × ℝ => X (s.1, axialRot s.2 (planePoint p))) sliceMeasure := by
  set T : ℕ → Set (ℝ × Space) := fun n => Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) n with hT
  have hTc : ∀ n, IsCompact (T n) := fun n => isCompact_Icc.prod (isCompact_closedBall _ _)
  have hTm : ∀ n, MeasurableSet (T n) := fun n => measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
  have hg : ∀ n, Integrable ((T n).indicator X) periodMeasure := fun n => by
    rw [periodMeasure_eq]
    exact ((integrable_indicator_iff (hTm n)).2 ((hX.integrableOn_isCompact (hTc n)))).restrict
  have hn : ∀ n, ∀ᵐ p ∂(volume.restrict openHalf),
      Integrable (fun s : ℝ × ℝ => p.1 • (T n).indicator X (orbit (p, s))) sliceMeasure := by
    intro n
    have h := (integral_orbit (hg n)).1
    rw [orbitMeasure_eq] at h
    exact h.prod_right_ae
  have hall := ae_all_iff.2 hn
  rw [ae_restrict_iff' measurableSet_openHalf] at hall
  filter_upwards [hall] with p hp hp1
  have hp1' : 0 < p.1 := hp1
  obtain ⟨n, hn⟩ := exists_nat_ge (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
  have h1 := (hp ⟨hp1, trivial⟩ n).smul (p.1⁻¹)
  refine h1.congr ?_
  have hmem : ∀ᵐ s ∂sliceMeasure, s ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc 0 (2 * Real.pi) := by
    rw [sliceMeasure_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  filter_upwards [hmem] with s hs
  have hin : orbit (p, s) ∈ T n := by
    refine ⟨Ioc_subset_Icc_self hs.1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have e := norm_orbit_sq p hp1'.le s.2
    have h0 : ‖axialRot s.2 (planePoint p)‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
      rw [← e, Real.sqrt_sq (norm_nonneg _)]
    show ‖axialRot s.2 (planePoint p)‖ ≤ n
    rw [h0]; exact hn
  simp only [Pi.smul_apply, indicator_of_mem hin, smul_smul, inv_mul_cancel₀ hp1'.ne', one_smul]
  rfl

/-- If `E` vanishes almost everywhere in space, then `E` vanishes at `planePoint p` for almost every
`p` with `p.1 > 0`, under a condition on the orbits. The condition is that, for almost every such
`p`, vanishing at one point `axialRot φ (planePoint p)` of the orbit implies vanishing at
`planePoint p`. -/
theorem ae_plane_of_ae_space {β : Type*} [Zero β] {E : Space → β} (h0 : ∀ᵐ y : Space, E y = 0)
    (hcov : ∀ᵐ p : ℝ × ℝ, 0 < p.1 → ∀ φ : ℝ, E (axialRot φ (planePoint p)) = 0 → E (planePoint p) = 0) :
    ∀ᵐ p : ℝ × ℝ, 0 < p.1 → E (planePoint p) = 0 := by
  have h1 : ∀ᵐ z : ℝ × Space, E z.2 = 0 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure Space))).ae h0
  have h2 := ae_slice_of_ae h1
  have : (ae sliceMeasure).NeBot := ae_neBot.2 sliceMeasure_ne_zero
  filter_upwards [h2, hcov] with p hp hc hp1
  obtain ⟨s, hs⟩ := (hp hp1).exists
  exact hc hp1 s.2 hs

/-- If `F` is a real combination `∑ c k • X k` almost everywhere on the orbit of `p`, each mode of
`F` at `p` is the same combination of the modes of the `X k`. The sum is finite, the `X k` are
assumed integrable on the orbit, and the conclusion is
`labelVel m ι F p a = ∑ k ∈ s, c k * labelVel m ι (X k) p a`. -/
theorem labelVel_sum_of_slice {κ : Type*} (s : Finset κ) (c : κ → ℝ) (X : κ → ℝ → Space → Space)
    {F : ℝ → Space → Space} {p : ℝ × ℝ}
    (hX : ∀ k ∈ s, Integrable (fun t : ℝ × ℝ => X k t.1 (axialRot t.2 (planePoint p))) sliceMeasure)
    (hF : ∀ᵐ t ∂sliceMeasure, F t.1 (axialRot t.2 (planePoint p))
      = ∑ k ∈ s, c k • X k t.1 (axialRot t.2 (planePoint p))) (m : ℕ) (ι : ℤ × ℤ) (a : Fin 3) :
    labelVel m ι F p a = ∑ k ∈ s, (c k : ℂ) * labelVel m ι (X k) p a := by
  have hΦ : Integrable (fun t : ℝ × ℝ => F t.1 (axialRot t.2 (planePoint p))) sliceMeasure :=
    (integrable_finsetSum s fun k hk => (hX k hk).smul (c k)).congr (by
      filter_upwards [hF] with t ht; rw [ht]; simp only [Pi.smul_apply])
  rw [labelVel_eq hΦ m ι a]
  have hI : ∀ k ∈ s, Integrable (fun t : ℝ × ℝ => starRingEnd ℂ (labelPhase m ι t.1 t.2) *
      ((inner ℝ (X k t.1 (axialRot t.2 (planePoint p))) (frameUnit t.2 a) : ℝ) : ℂ)) sliceMeasure :=
    fun k hk => integrable_phase (hX k hk) (fun t => starRingEnd ℂ (labelPhase m ι t.1 t.2))
      (Complex.continuous_conj.comp (labelPhase_continuous m ι))
      (fun t => by rw [Complex.norm_conj, norm_labelPhase]) a
  have e : (fun t : ℝ × ℝ => starRingEnd ℂ (labelPhase m ι t.1 t.2) *
      ((inner ℝ (F t.1 (axialRot t.2 (planePoint p))) (frameUnit t.2 a) : ℝ) : ℂ)) =ᵐ[sliceMeasure]
      fun t => ∑ k ∈ s, (c k : ℂ) * (starRingEnd ℂ (labelPhase m ι t.1 t.2) *
        ((inner ℝ (X k t.1 (axialRot t.2 (planePoint p))) (frameUnit t.2 a) : ℝ) : ℂ)) := by
    filter_upwards [hF] with t ht
    rw [ht, sum_inner, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_left, Complex.ofReal_mul]
    ring
  rw [integral_congr_ae e, integral_finsetSum s fun k hk => (hI k hk).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [labelVel_eq (hX k hk) m ι a, integral_const_mul]
  ring

end Breakdown.CertCell.Assembly.Internal.RowIdentity
