/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Physical.Clock
public import PDE.Fluid.DeGregorio.DynamicRescaling.InitialTrace

/-!
# The reconstructed solution's finite physical interval

Continuous normalization rates determine the scales and the inverse clock.
A uniformly negative vorticity rate then gives a positive finite lifetime,
and every earlier physical time is attained by the clock. Hence the physical
fields reconstructed from a rescaled solution on the positive half-line solve
the physical equation on the open lifespan, a jointly right-continuous initial
vorticity stays right-continuous in physical coordinates, and rescaled time
tends to infinity at the lifetime.

The rescaled solution and its negative rate bound are hypotheses. The
construction does not establish the stability or continuation estimates
needed to obtain that trajectory.

`Physical.Clock` studies the lifetime, `Physical.Amplitude` derives the divergence of the
uniform norm from a rescaled amplitude lower bound, `Physical.Convergence` moves the stationary
limit to physical time, and `Physical.InitialTrace` gives joint `C¹` regularity up to `t = 0`.
The norm argument itself is LeanPDE's `PDE.Analysis.Evolution.Core.FiniteTimeBlowup`, which
allows moving observation points.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 3.1, the rescaling relations (3.1) to (3.3) and the finite-time blowup argument that
  follows them.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace DeGregorio

open DynamicRescalingData PDE.Analysis.Evolution

/-- A forward trajectory with classical derivatives only at positive times
reconstructs a physical solution on the open lifespan. Its initial slice is
preserved by `physicallyReconstructedFields_vorticity_zero`. -/
theorem IsClassicalRescaledSolutionOn.physicallyReconstructedFields_open_interval
    {a : ℝ} {fields : Fields} {cl cw : ℝ → ℝ}
    (hsol : IsClassicalRescaledSolutionOn a fields cl cw (Ioi 0))
    (hcl : Continuous cl) (hcw : Continuous cw) {γ : ℝ} (hγ : 0 < γ)
    (hrate : ∀ τ ∈ Ici (0 : ℝ), cw τ ≤ -γ) :
    0 < (ofRates cl cw).lifetime ∧
      IsClassicalSolutionOn a (DeGregorio.physicallyReconstructedFields (ofRates cl cw) fields)
        (Ioo 0 (ofRates cl cw).lifetime) := by
  have hlaws := fun τ (_ : τ ∈ Ici (0 : ℝ)) ↦
    satisfiesDynamicScaleODEsAt_ofRates hcl hcw τ
  have hpositive := fun τ (_ : τ ∈ Ici (0 : ℝ)) ↦ vorticityScale_ofRates_pos cl cw τ
  have hphysical := hsol.physicallyReconstructedFields hcl hcw
  rw [physicalTime_image_Ioi hlaws hpositive hrate hγ (physicalTime_ofRates_zero cl cw)]
    at hphysical
  exact ⟨lifetime_pos hlaws hpositive hrate hγ, hphysical⟩

/-- A jointly right-continuous initial vorticity remains jointly
right-continuous in physical coordinates. The finite positive lifespan makes
the forward clock image a neighborhood of the initial point from the right. -/
theorem continuousWithinAt_physical_vorticity_initial
    {fields : Fields} {cl cw : ℝ → ℝ} {x : ℝ}
    (hcl : Continuous cl) (hcw : Continuous cw) {γ : ℝ} (hγ : 0 < γ)
    (hrate : ∀ τ ∈ Ici (0 : ℝ), cw τ ≤ -γ)
    (hinitial : ContinuousWithinAt (Function.uncurry fields.vorticity)
      (univ ×ˢ Ici 0) (x, 0)) :
    ContinuousWithinAt
      (Function.uncurry (physicallyReconstructedFields (ofRates cl cw) fields).vorticity)
      (univ ×ˢ Ici 0) (x, 0) := by
  have hlaws := fun τ (_ : τ ∈ Ici (0 : ℝ)) ↦
    satisfiesDynamicScaleODEsAt_ofRates hcl hcw τ
  have hpositive := fun τ (_ : τ ∈ Ici (0 : ℝ)) ↦ vorticityScale_ofRates_pos cl cw τ
  have hT := lifetime_pos hlaws hpositive hrate hγ
  have htrace := continuousWithinAt_physicallyReconstructedFields_vorticity_zero hcl hcw hinitial
  rw [physicalTime_image hlaws hpositive hrate hγ (physicalTime_ofRates_zero cl cw)] at htrace
  apply htrace.mono_of_mem_nhdsWithin
  apply mem_nhdsWithin_prod_iff.mpr
  refine ⟨univ, Filter.univ_mem, Ico 0 (ofRates cl cw).lifetime, ?_, Subset.rfl⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)] with t ht hsmall
  exact ⟨ht, hsmall⟩

namespace DynamicRescalingData

/-- Approaching the physical lifetime means tending to infinite rescaled time.
The clock image supplies every sufficiently late physical time, so this is a
full limit rather than a limit along selected clock values. -/
theorem rescaledTime_ofRates_tendsto_atTop
    {cl cw : ℝ → ℝ} (hcl : Continuous cl) (hcw : Continuous cw)
    {γ : ℝ} (hγ : 0 < γ) (hrate : ∀ τ ∈ Ici (0 : ℝ), cw τ ≤ -γ) :
    Tendsto (ofRates cl cw).rescaledTime (𝓝[<] (ofRates cl cw).lifetime) atTop := by
  have hlaws := fun τ (_ : τ ∈ Ici (0 : ℝ)) ↦
    satisfiesDynamicScaleODEsAt_ofRates hcl hcw τ
  have hpositive := fun τ (_ : τ ∈ Ici (0 : ℝ)) ↦ vorticityScale_ofRates_pos cl cw τ
  apply tendsto_nhdsWithin_of_monotone_clock
    (physicalTime_strictMonoOn hlaws hpositive).monotoneOn
    (by simpa only [physicalTime_ofRates_zero] using
      physicalTime_image hlaws hpositive hrate hγ (physicalTime_ofRates_zero cl cw))
  exact tendsto_id.congr fun τ ↦ (rescaledTime_ofRates_physicalTime cl hcw τ).symm

end DynamicRescalingData

end DeGregorio
