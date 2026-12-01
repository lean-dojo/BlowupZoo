/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Continuation.Maximal
public import DeGregorio.Dynamics.Continuation.Trapping
public import DeGregorio.Dynamics.Initialization.Basic

/-!
# Global normalized continuation from fixed-profile estimates

The smooth small-energy initializer seeds a maximal chain of coupled normalized
trajectories. Spatial regularity of the continuation permits the local weighted
trapping theorem on every continued slab. The resulting H¹ bound and the weak H²
continuation theorem exclude the finite maximal branch. The hypotheses are
estimates for the fixed reference profile.

## Main results

* `LocalInitialization.exists_global_of_fixed_profile_bounds`: from the certificates and the
  forcing bound, the local trajectory extends to a global normalized trajectory.
* `LocalInitialization.global_weightedEnergySquared_le_threshold`: along every global
  continuation the paper energy stays at most `E_*²`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 11, the bootstrap argument, which gives
  `E(t) < E_* = 5 · 10⁻⁴` for all `t > 0`.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.Analysis
open _root_.DeGregorio _root_.DeGregorio.LinearStability

namespace DeGregorio.Dynamics

/-- The initializer's bounded Sobolev graph seeds the continuation class with
the same fields, rate, duration, and initial datum. -/
private def LocalInitialization.continuationSegment {ε : ℝ} (p : LocalInitialization ε) :
    NormalizedH2Segment p.datum :=
  NormalizedH2Segment.ofClosed p.trajectory p.sobolevGraph
    p.sobolev_bound.choose_spec.1 p.sobolev_bound.choose_spec.2 p.sobolev_representative

end DeGregorio.Dynamics

namespace DeGregorio

/-- Restrict a global trajectory to the finite half-open segment `[0, T)`, keeping
its fields, normalization rate, and Sobolev base. -/
def GlobalNormalizedH2Trajectory.toSegment {w₀ : ℝ → ℝ}
    (g : GlobalNormalizedH2Trajectory w₀) {T : ℝ} (hT : 0 < T) :
    NormalizedH2Segment w₀ where
  fields := g.fields
  rate := g.rate
  duration := T
  trajectory := (g.trajectory T hT).half_open
  base := g.base
  locally_bounded := fun s hs ↦ g.locally_bounded s hs.1
  representative := fun t ht ↦ g.representative t ht.1

end DeGregorio

namespace DeGregorio.Dynamics

open Profiles Stability EvolvedSpatial Certificates

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "F₀" => stationaryResidual 1 c₀ c₀ f₀ u₀

/-- Any finite closed slab of a global continuation of the constructed datum is
again a `LocalInitialization`, with the same fields. -/
def LocalInitialization.globalSlab {ε : ℝ} (p : LocalInitialization ε)
    (g : GlobalNormalizedH2Trajectory p.datum) {T : ℝ} (hT : 0 < T) :
    LocalInitialization ε :=
  p.continuedSlab (g.toSegment (show 0 < T + 1 by linarith))
    (show T ∈ Ioo 0 (T + 1) from ⟨hT, by linarith⟩)

/-- Global continuation by trapping: given the nonlocal and refined certificates and the forcing
bound for `f₀`, the local trajectory of a `LocalInitialization ε` with `ε ≤ E_*²` extends to a
global normalized trajectory with the same fields and rate on `[0, p.duration)`. Trapping and the
terminal extension theorem exclude a finite maximal continuation. -/
theorem LocalInitialization.exists_global_of_fixed_profile_bounds
    {ε : ℝ} (p : LocalInitialization ε) (hε : ε ≤ energyThreshold ^ 2)
    (nonlocalCert : NonlocalCertificate c₀) (refinedCert : RefinedCertificate)
    (herror : weightedEnergySquared originCutoff rightCutoff f₀ F₀ < maxForcingEnergy) :
    ∃ g : GlobalNormalizedH2Trajectory p.datum, ∀ t ∈ Ico 0 p.duration,
      (∀ x, g.fields.vorticity x t = p.fields.vorticity x t) ∧
      (∀ x, g.fields.velocity x t = p.fields.velocity x t) ∧ g.rate t = p.rate t := by
  rcases p.continuationSegment.exists_global_or_maximal with hglobal | ⟨a, _, hmax, _⟩
  · exact hglobal
  · exact False.elim (p.not_isMax_of_fixed_profile_bounds a
      hε nonlocalCert refinedCert herror hmax)

/-- The perturbation has finite paper energy at every nonnegative time of a global
continuation of the constructed datum. -/
theorem LocalInitialization.global_weightedEnergyIntegrable
    {ε : ℝ} (p : LocalInitialization ε)
    (g : GlobalNormalizedH2Trajectory p.datum) {t : ℝ} (ht : 0 ≤ t) :
    WeightedEnergyIntegrable originCutoff rightCutoff f₀
      (fun x ↦ g.fields.vorticity x t - f₀ x) :=
  p.continuation_weightedEnergyIntegrable (g.toSegment (show 0 < t + 1 by linarith))
    ⟨ht, lt_add_one t⟩

/-- Along any global continuation of the constructed datum, the paper energy stays
at most `E_*²` for all nonnegative times. -/
theorem LocalInitialization.global_weightedEnergySquared_le_threshold
    {ε : ℝ} (p : LocalInitialization ε)
    (g : GlobalNormalizedH2Trajectory p.datum) (hε : ε ≤ energyThreshold ^ 2)
    (nonlocalCert : NonlocalCertificate c₀) (refinedCert : RefinedCertificate)
    (herror : weightedEnergySquared originCutoff rightCutoff f₀ F₀ < maxForcingEnergy)
    {t : ℝ} (ht : 0 ≤ t) :
    weightedEnergySquared originCutoff rightCutoff f₀
      (fun x ↦ g.fields.vorticity x t - f₀ x) ≤ energyThreshold ^ 2 :=
  p.continuation_weightedEnergySquared_le_threshold
    (g.toSegment (show 0 < t + 1 by linarith))
    hε nonlocalCert refinedCert herror ⟨ht, lt_add_one t⟩

end DeGregorio.Dynamics
