/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Physical.Convergence
public import DeGregorio.Stability.TimeDerivative.CanonicalConvergence

/-!
# Physical blowup from the certified canonical time decay

Local evolution and spatial slices at the paper energy threshold give
time-energy decay with `B = 4`, `M = 160`, and rate `1/125`. The physical
reconstruction then supplies the expanding finite-time singularity and its
full-time stationary limit for the same physical fields.

At the initial time only a joint right-continuous trace is assumed. The
reconstruction preserves the initial vorticity and velocity exactly, proves the
physical PDE on the open lifespan, and retains bounded states at time zero.
Decay is anchored at time one.

The rate is extended constantly before zero to satisfy the scale API's
global continuity requirement. Continuity of this extension needs only positive-time
local evolution and right continuity of the rate at zero.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 3.1, the finite-time blowup argument after (3.3); Section 3.3, the convergence to the
  self-similar solution; supplementary material, Section 12, the estimate (12.1), here with the rate
  `1/250` in place of `0.15`.
-/

@[expose] public section

noncomputable section

open Filter Set PDE.Analysis
open scoped Topology

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Canonical

open _root_.DeGregorio Profiles EvolvedSpatial

local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10

/-- The endpoint-normalized rate, extended constantly before time zero. -/
def forwardRate (g : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  actualRate g (max 0 t)

/-- Positive-time local evolution and right continuity at zero give a continuous
extension of the rate. No time derivative at zero is required. -/
theorem continuous_forwardRate
    {g : ℝ → ℝ → ℝ}
    (hzero : ContinuousWithinAt (actualRate g) (Ici 0) 0)
    (evolution : ∀ t ∈ Ioi (0 : ℝ), LocalEvolution g t) :
    Continuous (forwardRate g) := by
  have hrate : ContinuousOn (actualRate g) (Ici 0) := by
    intro t ht
    rcases eq_or_lt_of_le ht with hzero' | hpos
    · simpa only [← hzero'] using hzero
    exact ((evolution t hpos).rate_differentiable t
      (evolution t hpos).mem).continuousAt.continuousWithinAt
  exact hrate.comp_continuous (continuous_const.max continuous_id)
    (fun t ↦ le_max_left 0 t)

/-- Joint right continuity gives a continuous initial spatial slice. The fixed
support at positive times passes to this trace, so it also has compact support. -/
private theorem initial_slice_of_right_trace
    {g : ℝ → ℝ → ℝ}
    (hinitial : ∀ x, ContinuousWithinAt (Function.uncurry g) (univ ×ˢ Ici 0) (x, 0))
    (slice : ∀ t ∈ Ioi (0 : ℝ), SpatialSlice g t) :
    Continuous (fun x ↦ g x 0) ∧ HasCompactSupport (fun x ↦ g x 0) := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    apply ContinuousWithinAt.continuousAt (s := univ) ?_ Filter.univ_mem
    have hmap : ContinuousAt (fun y : ℝ ↦ (y, (0 : ℝ))) x :=
      continuousAt_id.prodMk continuousAt_const
    exact (hinitial x).comp (f := fun y : ℝ ↦ (y, (0 : ℝ))) hmap.continuousWithinAt
      (fun _ _ ↦ ⟨mem_univ _, le_rfl⟩)
  · apply HasCompactSupport.intro (K := Icc (-10 : ℝ) 10) isCompact_Icc
    intro x hx
    have htime : ContinuousWithinAt (g x) (Ici 0) 0 :=
      (hinitial x).comp (continuousAt_const.prodMk continuousAt_id).continuousWithinAt
        (fun _ ht ↦ ⟨mem_univ _, ht⟩)
    have hzero : g x =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      by_cases hleft : x < -10
      · have h := (slice t ht).support (-x) (by linarith)
        have hodd : g (-x) t = -g x t := (slice t ht).odd x
        exact neg_eq_zero.mp (hodd.symm.trans h)
      · exact (slice t ht).support x
          (le_of_not_ge fun hright ↦ hx ⟨le_of_not_gt hleft, hright⟩)
    exact tendsto_nhds_unique (htime.mono Ioi_subset_Ici_self)
      (tendsto_const_nhds.congr' hzero.symm)

/-- Certified time decay at positive times yields an expanding physical
singularity and one nonzero stationary H¹ profile in both L² limits. The physical
PDE holds on the open lifespan; the original vorticity and velocity at zero are
preserved, and the reconstructed vorticity has the same joint right trace.

All evolution and spatial energy hypotheses are restricted to positive times.
The only initial hypotheses are joint right continuity of the vorticity and
right continuity of its normalization rate. -/
theorem exists_physical_stationary_blowup_on_Ioo
    {g : ℝ → ℝ → ℝ}
    (profile : ProfileCertificate c₀)
    (hinitial : ∀ x, ContinuousWithinAt (Function.uncurry g) (univ ×ˢ Ici 0) (x, 0))
    (hrate_zero : ContinuousWithinAt (actualRate g) (Ici 0) 0)
    (hboundary : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ ({0, 10} : Set ℝ),
      DifferentiableAt ℝ (Function.uncurry g) (x, t))
    (evolution : ∀ t ∈ Ioi (0 : ℝ), LocalEvolution g t)
    (slice : ∀ t ∈ Ioi (0 : ℝ), SpatialSlice g t) :
    let data := DynamicRescalingData.ofRates (forwardRate g) (forwardRate g)
    let physical := physicallyReconstructedFields data (actualFields g)
    Nonempty (PhysicalStationaryBlowup (actualFields g) (forwardRate g) (forwardRate g)
      (Ioo 0 data.lifetime)) ∧
      (∀ x, physical.vorticity x 0 = g x 0) ∧
      (∀ x, physical.velocity x 0 = hilbertPVVelocity (fun y ↦ g y 0) x) ∧
      ∀ x, ContinuousWithinAt (Function.uncurry physical.vorticity)
        (univ ×ˢ Ici 0) (x, 0) := by
  have hregular (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) (x : ℝ) :
      DifferentiableAt ℝ (Function.uncurry g) (x, t) :=
    differentiableAt_vorticity_of_boundary ht (evolution t ht) slice (hboundary t ht) x
  have hactual := isClassicalRescaledSolutionOn_of_localEvolution hregular evolution slice
  have hsol : IsClassicalRescaledSolutionOn 1 (actualFields g)
      (forwardRate g) (forwardRate g) (Ioi 0) := by
    refine ⟨hactual.regularity, ?_, hactual.biotSavart⟩
    intro x t ht
    simpa only [forwardRate, max_eq_right ht.le] using hactual.transport (x := x) ht
  have hrate := continuous_forwardRate hrate_zero evolution
  have hnormalized (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) : (actualFields g).velocity 0 t = 0 :=
    hilbertPVVelocity_zero _
  have hendpoint (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      forwardRate g t = -(actualFields g).velocity 10 t / 10 := by
    simp only [forwardRate, max_eq_right ht.le]
    rfl
  have hequal (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) : forwardRate g t = forwardRate g t := rfl
  obtain ⟨hcontinuous, hcompact⟩ := initial_slice_of_right_trace hinitial slice
  have hafter {t : ℝ} (ht : t ∈ Ici (1 : ℝ)) : t ∈ Ioi (0 : ℝ) :=
    lt_of_lt_of_le zero_lt_one ht
  have evolution' (t : ℝ) (ht : t ∈ Ici (1 : ℝ)) := evolution t (hafter ht)
  have slice' (t : ℝ) (ht : t ∈ Ici (1 : ℝ)) := slice t (hafter ht)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hsol.exists_physical_stationary_blowup_on_Ioo_of_energy_bound
      hcontinuous hcompact hrate hrate zero_lt_one (by norm_num : (0 : ℝ) < 1 / 250)
      evolution' slice hnormalized hendpoint hequal
      (energy_le_exp_on_Ici profile evolution' slice')
  · exact fun x ↦ physicallyReconstructedFields_vorticity_zero (forwardRate g)
      hrate (actualFields g) x
  · exact fun x ↦ physicallyReconstructedFields_velocity_zero (forwardRate g)
      hrate (actualFields g) x
  · obtain ⟨_, hnegative⟩ := hsol.normalized_rates_on_Ici_of_positive_time
      hrate hrate slice hnormalized hendpoint hequal
    exact fun x ↦ continuousWithinAt_physical_vorticity_initial hrate hrate
      (by norm_num : (0 : ℝ) < 67 / 100) hnegative (hinitial x)

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Canonical
