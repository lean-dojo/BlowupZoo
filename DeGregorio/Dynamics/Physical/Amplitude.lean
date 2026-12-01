/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Physical.Reconstruction
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import DeGregorio.Profiles.Perturbations.Energy

/-!
# Physical norm blowup from a nonvanishing rescaled trajectory

Compact classical slices determine bounded continuous vorticities. Undoing the
scales identifies these slices with the reconstructed physical field throughout
its lifetime. A nonzero rescaled amplitude then forces the physical uniform norm
to infinity. The bounded-slice construction needs only spatial continuity; the
PDE enters only the classical-solution corollary.

Only forward rescaled times need compact support. The auxiliary bounded slices
are extended by zero before time zero; that extension is used to name their
norms, not to assert a PDE across the initial time.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 3.1, the identity `‖ω(·, t(τ))‖_∞ = C_ω(τ)⁻¹ ‖ω̃(·, τ)‖_∞` after (3.3).
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction CompactlySupported

namespace DeGregorio

open DynamicRescalingData PDE.Representations.Similarity

/-- Compact continuous rescaled slices with negative normalization rate and a
nonvanishing late-time amplitude give bounded physical slices whose uniform
norms diverge. Their agreement with the physical reconstruction includes the
initial time. -/
private theorem exists_bounded_physical_slices_of_nonvanishing
    {fields : Fields} {cl cw : ℝ → ℝ}
    (hcontinuous : ∀ τ ∈ Ici (0 : ℝ), Continuous (fun x ↦ fields.vorticity x τ))
    (hcompact : ∀ τ ∈ Ici (0 : ℝ), HasCompactSupport (fun x ↦ fields.vorticity x τ))
    (hcl : Continuous cl) (hcw : Continuous cw) {γ : ℝ} (hγ : 0 < γ)
    (hrate : ∀ τ ∈ Ici (0 : ℝ), cw τ ≤ -γ)
    {κ : ℝ} (hκ : 0 < κ)
    (hnonzero : ∀ᶠ τ in atTop, ∃ x, κ ≤ |fields.vorticity x τ|) :
    ∃ states : ℝ → ℝ →ᵇ ℝ,
      (∀ t ∈ Ico 0 (ofRates cl cw).lifetime, ∀ x,
        states t x =
          (physicallyReconstructedFields (ofRates cl cw) fields).vorticity x t) ∧
      Tendsto (fun t ↦ ‖states t‖) (𝓝[<] (ofRates cl cw).lifetime) atTop := by
  classical
  let rescaled (τ : ℝ) : ℝ →ᵇ ℝ :=
    if hτ : 0 ≤ τ then
      (⟨⟨fun x ↦ fields.vorticity x τ, hcontinuous τ hτ⟩,
        hcompact τ hτ⟩ : C_c(ℝ, ℝ)).toBoundedContinuousFunction
    else 0
  have hrescaled (τ : ℝ) (hτ : 0 ≤ τ) (x : ℝ) :
      rescaled τ x = fields.vorticity x τ := by
    simp only [rescaled, dite_eq_left hτ,
      CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply]
    rfl
  let states (t : ℝ) : ℝ →ᵇ ℝ :=
    ((ofRates cl cw).vorticityScale ((ofRates cl cw).rescaledTime t))⁻¹ •
      (rescaled ((ofRates cl cw).rescaledTime t)).compContinuous
        ⟨fun x ↦ x / (ofRates cl cw).spatialScale ((ofRates cl cw).rescaledTime t),
          continuous_id.div_const _⟩
  have hstates (τ : ℝ) (hτ : 0 ≤ τ) (x : ℝ) :
      states ((ofRates cl cw).physicalTime τ) x =
        ((ofRates cl cw).vorticityScale τ)⁻¹ *
          fields.vorticity (x / (ofRates cl cw).spatialScale τ) τ := by
    change _⁻¹ * rescaled _ _ = _
    rw [rescaledTime_ofRates_physicalTime cl hcw, hrescaled τ hτ]
    rfl
  have hlaws := fun τ (_ : τ ∈ Ici (0 : ℝ)) ↦
    satisfiesDynamicScaleODEsAt_ofRates hcl hcw τ
  have hpositive := fun τ (_ : τ ∈ Ici (0 : ℝ)) ↦ vorticityScale_ofRates_pos cl cw τ
  refine ⟨states, ?_, ?_⟩
  · intro t ht x
    rw [← physicalTime_image hlaws hpositive hrate hγ (physicalTime_ofRates_zero cl cw)]
      at ht
    obtain ⟨τ, hτ, rfl⟩ := ht
    rw [hstates τ hτ]
    simp only [DeGregorio.physicallyReconstructedFields,
      rescaledTime_ofRates_physicalTime cl hcw]
  · apply PDE.Analysis.Evolution.tendsto_nhdsWithin_of_monotone_clock
      (physicalTime_strictMonoOn hlaws hpositive).monotoneOn
      (by simpa only [physicalTime_ofRates_zero] using
        physicalTime_image hlaws hpositive hrate hγ (physicalTime_ofRates_zero cl cw))
    apply PDE.Analysis.Evolution.norm_tendsto_atTop_of_nonvanishing_rescaling
      ((eventually_ge_atTop (0 : ℝ)).mono fun τ hτ ↦ hpositive τ hτ)
      (inverseScale_tendsto_atTop hlaws hpositive hrate hγ) hκ
    filter_upwards [eventually_ge_atTop (0 : ℝ), hnonzero] with τ hτ hvalue
    obtain ⟨x, hx⟩ := hvalue
    refine ⟨(ofRates cl cw).spatialScale τ * x, ?_⟩
    change κ ≤ |(ofRates cl cw).vorticityScale τ *
      states ((ofRates cl cw).physicalTime τ) ((ofRates cl cw).spatialScale τ * x)|
    rw [hstates τ hτ, mul_div_cancel_left₀ x (spatialScale_ofRates_pos cl cw τ).ne',
      ← mul_assoc, mul_inv_cancel₀ (vorticityScale_ofRates_pos cl cw τ).ne', one_mul]
    exact hx

/-- Positive-time classical evolution suffices for physical norm blowup.
Only spatial continuity is requested at time zero, so the result applies to
an initial-value construction without a two-sided extension of its PDE. -/
theorem IsClassicalRescaledSolutionOn.exists_physical_vorticity_blowup_on_Ioo
    {a : ℝ} {fields : Fields} {cl cw : ℝ → ℝ}
    (hsol : IsClassicalRescaledSolutionOn a fields cl cw (Ioi 0))
    (hcontinuous : Continuous (fun x ↦ fields.vorticity x 0))
    (hcl : Continuous cl) (hcw : Continuous cw) {γ : ℝ} (hγ : 0 < γ)
    (hrate : ∀ τ ∈ Ici (0 : ℝ), cw τ ≤ -γ)
    (hcompact : ∀ τ ∈ Ici (0 : ℝ), HasCompactSupport (fun x ↦ fields.vorticity x τ))
    {κ : ℝ} (hκ : 0 < κ)
    (hnonzero : ∀ᶠ τ in atTop, ∃ x, κ ≤ |fields.vorticity x τ|) :
    0 < (ofRates cl cw).lifetime ∧
      IsClassicalSolutionOn a (DeGregorio.physicallyReconstructedFields (ofRates cl cw) fields)
        (Ioo 0 (ofRates cl cw).lifetime) ∧
      ∃ states : ℝ → ℝ →ᵇ ℝ,
        (∀ t ∈ Ico 0 (ofRates cl cw).lifetime, ∀ x,
          states t x =
            (DeGregorio.physicallyReconstructedFields (ofRates cl cw) fields).vorticity x t) ∧
        Tendsto (fun t ↦ ‖states t‖) (𝓝[<] (ofRates cl cw).lifetime) atTop := by
  obtain ⟨hT, hphysical⟩ :=
    hsol.physicallyReconstructedFields_open_interval hcl hcw hγ hrate
  refine ⟨hT, hphysical, exists_bounded_physical_slices_of_nonvanishing
    (fun τ hτ ↦ ?_) hcompact hcl hcw hγ hrate hκ hnonzero⟩
  rcases hτ.eq_or_lt with rfl | hτ
  · exact hcontinuous
  · exact continuous_iff_continuousAt.mpr fun _ ↦
      (hsol.regularity.vorticity_spatial_differentiableAt hτ).continuousAt

end DeGregorio
