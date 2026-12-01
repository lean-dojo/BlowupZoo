/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Physical.Amplitude
public import DeGregorio.Dynamics.Convergence.Assembly
import DeGregorio.Dynamics.Similarity.Scales
import DeGregorio.Dynamics.Normalization
import CAS.ExactTactic

/-!
# Full physical-time convergence of the reconstructed solution

The inverse clock tends to infinite rescaled time as physical time approaches
the lifetime from below. Composing the stationary limits with this clock gives
weighted and global L² convergence of the constructed physical vorticity,
expressed in the evolving amplitude and spatial coordinates.

The physical fields are constructed from the rescaled fields, and their
coordinate identities, physical PDE and finite lifetime are proved. For canonical
slices the certified normalization bound supplies the negative clock rate.

The common assembly theorem accepts any positive clock margin `γ` with
`cw ≤ -γ`. A sharper rate estimate can therefore be used directly in the
physical clock and scale arguments. The limiting profile and its certified
canonical bounds still come from the spatial stability hypotheses.

## Main definitions

* `PhysicalStationaryLimit`: the limiting profile, rate and velocity of a
  reconstructed physical solution, with the physical PDE on a time set `times`,
  `L²` and weighted `L²` convergence in the evolving coordinates, the stationary
  equation, a negative limiting rate, expansion of the spatial scale, and the
  oddness, compact support and nonvanishing of the profile.
* `PhysicalStationaryBlowup`: the same data together with bounded continuous
  physical slices whose uniform norms diverge at the lifetime.

The time set defaults to the half-open lifespan `[0, T)`. With evolution only at
positive times, the results hold on the open lifespan `(0, T)` with the decay
estimate starting at a positive time, so no time derivative at the initial trace
is used.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Definition 1.1, the convergence of `C_ω(t) ω(C_l(t) x, t)` to the profile as `t → T⁻`, and
  Section 3.1, equations (3.1) to (3.3).
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis SobolevSpace.GraphSpace
open scoped Topology Sobolev BoundedContinuousFunction

namespace DeGregorio

open DynamicRescalingData LinearStability
open DeGregorio DeGregorio.Profiles
open DeGregorio.Stability.TimeDerivative
open DeGregorio.Stability.TimeDerivative.Coercivity

variable {fields : Fields} {cl cw : ℝ → ℝ}

local notation "data" => ofRates cl cw
local notation "τ" => DynamicRescalingData.rescaledTime data
local notation "A" => DynamicRescalingData.vorticityScale data
local notation "L" => DynamicRescalingData.spatialScale data
local notation "physical" => physicallyReconstructedFields data fields
local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

/-- At the inverse clock, the rescaled physical vorticity `A ω(L x, t)` equals the
rescaled vorticity at time `τ(t)`. -/
theorem vorticityScale_mul_physicallyReconstructedFields (x t : ℝ) :
    A (τ t) * (physical).vorticity (L (τ t) * x) t = fields.vorticity x (τ t) := by
  dsimp only [physicallyReconstructedFields]
  rw [mul_div_cancel_left₀ x (spatialScale_ofRates_pos cl cw _).ne',
    ← mul_assoc, mul_inv_cancel₀ (vorticityScale_ofRates_pos cl cw _).ne', one_mul]

/-- The corresponding physical velocity uses the amplitude divided by the
spatial scale, with the same inverse clock. -/
private theorem scaleRatio_mul_physicallyReconstructedFields_velocity (x t : ℝ) :
    (A (τ t) / L (τ t)) * (physical).velocity (L (τ t) * x) t =
      fields.velocity x (τ t) := by
  dsimp only [physicallyReconstructedFields]
  have hA := (vorticityScale_ofRates_pos cl cw (τ t)).ne'
  have hL := (spatialScale_ofRates_pos cl cw (τ t)).ne'
  rw [mul_div_cancel_left₀ x hL]
  cas using And.intro hA hL

/-- A weighted L² limit in rescaled time is a full physical-time limit of the
constructed solution in its evolving coordinates. The measure and multiplier
can encode either the global norm or the singular half-interval norm. -/
private theorem weighted_vorticity_physicallyReconstructedFields_tendsto
    (hcl : Continuous cl) (hcw : Continuous cw) {γ : ℝ} (hγ : 0 < γ)
    (hrate : ∀ s ∈ Ici (0 : ℝ), cw s ≤ -γ)
    {F w : ℝ → ℝ} {μ : Measure ℝ}
    (hlimit : Tendsto
      (fun s ↦ eLpNorm (fun x ↦ (fields.vorticity x s - F x) * w x) 2 μ)
      atTop (𝓝 0)) :
    Tendsto (fun t ↦ eLpNorm
      (fun x ↦ (A (τ t) * (physical).vorticity (L (τ t) * x) t - F x) * w x) 2 μ)
      (𝓝[<] (data).lifetime) (𝓝 0) := by
  simpa only [Function.comp_def, vorticityScale_mul_physicallyReconstructedFields] using
    hlimit.comp (rescaledTime_ofRates_tendsto_atTop hcl hcw hγ hrate)

variable (fields cl cw) in
/-- The stationary profile, common rate and velocity reached by a reconstructed
physical solution. Both norm limits use the same profile in evolving coordinates;
the spatial scale diverges as physical time approaches the positive lifetime.
The profile is an element of `H¹` with a continuous representative. -/
structure PhysicalStationaryLimit (times : Set ℝ := Ico 0 (data).lifetime) where
  /-- The limiting Sobolev profile. -/
  profile : W^{1,2}(ℝ^1)
  /-- The common limiting normalization rate. -/
  rate : ℝ
  /-- The limiting velocity, normalized at the origin. -/
  velocity : ℝ → ℝ
  /-- The physical solution has positive lifetime. -/
  lifetime_pos : 0 < (data).lifetime
  /-- The reconstructed fields solve the physical PDE up to the lifetime. -/
  physical_solution : IsClassicalSolutionOn 1 physical times
  /-- The canonical paper energy controls the graph norm. -/
  norm_profile_le : ‖profile‖ ≤ ‖interpolatedProfileH1 exactSlopes‖ +
    (√(1300 : ℝ) + √(500000 / 97 : ℝ)) * Certificates.energyThreshold
  /-- The limiting perturbation belongs to the singular weighted space. -/
  memLp_weighted : MemLp
    (fun x ↦ (realLineRepresentative profile x - f₀ x) * √(weight x)) 2 ν
  /-- Global L² convergence in the evolving coordinates. -/
  vorticity_L2_tendsto : Tendsto (fun t ↦ eLpNorm
    (fun x ↦ A (τ t) * (physical).vorticity (L (τ t) * x) t -
      realLineRepresentative profile x) 2 volume) (𝓝[<] (data).lifetime) (𝓝 0)
  /-- Weighted L² convergence to the same profile. -/
  vorticity_weighted_tendsto : Tendsto (fun t ↦ eLpNorm
    (fun x ↦ (A (τ t) * (physical).vorticity (L (τ t) * x) t -
      realLineRepresentative profile x) * √(weight x)) 2 ν)
    (𝓝[<] (data).lifetime) (𝓝 0)
  /-- The limiting rate obeys the certified canonical bound. -/
  rate_le : rate ≤ -67 / 100
  /-- The common limiting rate is strictly negative. -/
  rate_neg : rate < 0
  /-- The similarity exponent `-c_l / c_ω` formed from the common limit `rate` of the two
  scaling rates is `-1`. Given `rate_neg` this is the identity `-rate / rate = -1`; the
  content is that both rates have the same limit (`spatialRate_tendsto`,
  `vorticityRate_tendsto`). -/
  similarity_exponent : -rate / rate = -1
  /-- The physical length scale expands without bound. -/
  spatialScale_tendsto : Tendsto (L ∘ τ) (𝓝[<] (data).lifetime) atTop
  /-- The spatial normalization rate converges along the inverse clock. -/
  spatialRate_tendsto : Tendsto (cl ∘ τ) (𝓝[<] (data).lifetime) (𝓝 rate)
  /-- The vorticity normalization rate has the same limit. -/
  vorticityRate_tendsto : Tendsto (cw ∘ τ) (𝓝[<] (data).lifetime) (𝓝 rate)
  /-- The limiting velocity is continuous. -/
  continuous_velocity : Continuous velocity
  /-- The limiting velocity vanishes at the origin. -/
  velocity_zero : velocity 0 = 0
  /-- The ordinary derivative represents the weak derivative of the velocity. -/
  weak_derivative : Evolution.HasWeakTimeDerivativeOn univ velocity (deriv velocity)
  /-- The limiting vorticity and velocity derivative form a Hilbert pair. -/
  hilbert_pair : IsHilbertPair (realLineRepresentative profile) (deriv velocity)
  /-- Pointwise velocity convergence in the evolving coordinates. -/
  velocity_tendsto : ∀ x, Tendsto
    (fun t ↦ (A (τ t) / L (τ t)) * (physical).velocity (L (τ t) * x) t)
    (𝓝[<] (data).lifetime) (𝓝 (velocity x))
  /-- The limiting rate is determined by the velocity at the endpoint. -/
  rate_eq : rate = -velocity 10 / 10
  /-- The same witnesses solve the stationary equation almost everywhere. -/
  stationary : ∀ᵐ x ∂volume,
    stationaryResidual 1 rate rate (realLineRepresentative profile) velocity x = 0
  /-- The chosen real-line representative is continuous. -/
  continuous_profile : Continuous (realLineRepresentative profile)
  /-- Pointwise vorticity convergence to the same representative. -/
  vorticity_tendsto : ∀ x, Tendsto
    (fun t ↦ A (τ t) * (physical).vorticity (L (τ t) * x) t)
    (𝓝[<] (data).lifetime) (𝓝 (realLineRepresentative profile x))
  /-- The limiting profile is odd. -/
  odd_profile : Function.Odd (realLineRepresentative profile)
  /-- Its topological support lies in the reference interval. -/
  tsupport_profile : tsupport (realLineRepresentative profile) ⊆ Icc (-10) 10
  /-- The limiting profile has compact support. -/
  compact_profile : HasCompactSupport (realLineRepresentative profile)
  /-- The representative vanishes at and outside the endpoints. -/
  profile_eq_zero : ∀ x ∉ Ioo (-10 : ℝ) 10, realLineRepresentative profile x = 0
  /-- A certified reference knot remains strictly negative. -/
  profile_knot_le : realLineRepresentative profile (1 / 800) ≤ -(1 / 1000 : ℝ)
  /-- The Sobolev limit is nonzero. -/
  profile_ne_zero : profile ≠ 0
  /-- Its continuous representative is nonzero. -/
  representative_ne_zero : realLineRepresentative profile ≠ 0
  /-- The profile has positive square integral on the whole line. -/
  integral_sq_pos : 0 < ∫ x, realLineRepresentative profile x ^ 2

/-- A reconstructed physical PDE and exponential time-energy decay from any
anchor supply the common stationary witnesses. The physical PDE domain and the
decay anchor are independent, so an initial trace need not carry a time derivative.
The clock margin `γ` can come from any negative-rate estimate; it need not equal
the canonical margin used in the spatial stability theorem. -/
private theorem IsClassicalRescaledSolutionOn.exists_physical_stationary_limit_of_energy_bound_on
    {rescaledTimes physicalTimes : Set ℝ} {a : ℝ}
    (hsol : IsClassicalRescaledSolutionOn 1 fields cl cw rescaledTimes)
    (hcl : Continuous cl) (hcw : Continuous cw) {γ : ℝ} (hγ : 0 < γ)
    (hrate : ∀ s ∈ Ici (0 : ℝ), cw s ≤ -γ)
    (hequal : ∀ s ∈ Ici (0 : ℝ), cw s = cl s)
    (hphysical : IsClassicalSolutionOn 1 physical physicalTimes)
    {δ : ℝ} (hδ : 0 < δ) (htimes : Ici a ⊆ rescaledTimes)
    (evolution : ∀ s ∈ Ici a, LocalEvolution fields.vorticity s)
    (slice : ∀ s ∈ Ici a, SpatialSlice fields.vorticity s)
    (hnormalized : ∀ s ∈ Ici a, fields.velocity 0 s = 0)
    (hcl_normalized : ∀ s ∈ Ici a, cl s = -fields.velocity 10 s / 10)
    (hcw_normalized : ∀ s ∈ Ici a, cw s = cl s)
    (henergy : ∀ s ∈ Ici a, energy fields.vorticity s ≤
      energy fields.vorticity a * Real.exp (-(2 * δ) * (s - a))) :
    Nonempty (PhysicalStationaryLimit fields cl cw physicalTimes) := by
  have hclock := rescaledTime_ofRates_tendsto_atTop hcl hcw hγ hrate
  have hexpansion : Tendsto L atTop atTop :=
    spatialScale_tendsto_atTop
      (fun s _ ↦ satisfiesDynamicScaleODEsAt_ofRates hcl hcw s)
      (fun s _ ↦ vorticityScale_ofRates_pos cl cw s)
      (fun s hs ↦ (hequal s hs).symm) (by simp) hγ hrate
  have hT := lifetime_pos
    (fun s _ ↦ satisfiesDynamicScaleODEsAt_ofRates hcl hcw s)
    (fun s _ ↦ vorticityScale_ofRates_pos cl cw s) hrate hγ
  obtain ⟨F, c, u, hF, hraw, hfinite, hweighted, _, hcle, hcneg, hcllimit, hcwlimit,
      hu, hu0, hweak, hpair, hulimit, hcnorm, hresidual, hFc, hflimit, hrest⟩ :=
    hsol.exists_nonzero_stationary_limit_of_energy_bound hδ htimes
      evolution slice hnormalized hcl_normalized hcw_normalized henergy
  have hexponent : -c / c = -1 := by rw [neg_div, div_self hcneg.ne]
  rcases hrest with ⟨hodd, hsupport, hcompact, hzero, hknot, hnonzero, hrep, hsq⟩
  refine ⟨⟨F, c, u, hT, hphysical, hF, hfinite, ?_, ?_, hcle, hcneg, hexponent,
    hexpansion.comp hclock,
    hcllimit.comp hclock, hcwlimit.comp hclock, hu, hu0, hweak, hpair, ?_,
    hcnorm, hresidual, hFc, ?_, hodd, hsupport, hcompact, hzero, hknot,
    hnonzero, hrep, hsq⟩⟩
  · simpa only [Function.comp_def, vorticityScale_mul_physicallyReconstructedFields] using
      hraw.comp hclock
  · exact weighted_vorticity_physicallyReconstructedFields_tendsto hcl hcw hγ hrate hweighted
  · intro x
    simpa only [Function.comp_def, scaleRatio_mul_physicallyReconstructedFields_velocity] using
      (hulimit x).comp hclock
  · intro x
    simpa only [Function.comp_def, vorticityScale_mul_physicallyReconstructedFields] using
      (hflimit x).comp hclock

/-- Positive-time normalization and stability bound the continuous rates also
at zero. The endpoint value is obtained by closure, without using the PDE there. -/
theorem IsClassicalRescaledSolutionOn.normalized_rates_on_Ici_of_positive_time
    (hsol : IsClassicalRescaledSolutionOn 1 fields cl cw (Ioi 0))
    (hcl : Continuous cl) (hcw : Continuous cw)
    (slice : ∀ s ∈ Ioi (0 : ℝ), SpatialSlice fields.vorticity s)
    (hnormalized : ∀ s ∈ Ioi (0 : ℝ), fields.velocity 0 s = 0)
    (hcl_normalized : ∀ s ∈ Ioi (0 : ℝ), cl s = -fields.velocity 10 s / 10)
    (hcw_normalized : ∀ s ∈ Ioi (0 : ℝ), cw s = cl s) :
    (∀ s ∈ Ici (0 : ℝ), cw s = cl s) ∧
      ∀ s ∈ Ici (0 : ℝ), cw s ≤ -(67 / 100 : ℝ) := by
  have hequal : Ioi (0 : ℝ) ⊆ {s | cw s = cl s} := hcw_normalized
  have hrate : Ioi (0 : ℝ) ⊆ {s | cw s ≤ -(67 / 100 : ℝ)} := by
    intro s hs
    change cw s ≤ -(67 / 100 : ℝ)
    simpa only [neg_div] using hsol.normalizedVorticityRate_le_neg hs
      (hnormalized s hs) (hcl_normalized s hs) (hcw_normalized s hs) (slice s hs)
  constructor
  · simpa only [closure_Ioi, subset_def, mem_ofPred_eq] using
      closure_minimal hequal (isClosed_eq hcw hcl)
  · simpa only [closure_Ioi, subset_def, mem_ofPred_eq] using
      closure_minimal hrate (isClosed_le hcw continuous_const)

variable (fields cl cw) in
/-- The same physical stationary limit together with bounded representatives of
the physical vorticity whose uniform norms diverge at the lifetime. -/
structure PhysicalStationaryBlowup (times : Set ℝ := Ico 0 (data).lifetime)
    extends PhysicalStationaryLimit fields cl cw times where
  /-- Bounded continuous slices, extended outside the physical lifespan. -/
  states : ℝ → ℝ →ᵇ ℝ
  /-- These slices agree with the constructed physical field throughout its lifespan. -/
  states_eq : ∀ t ∈ Ico 0 (data).lifetime, ∀ x, states t x = (physical).vorticity x t
  /-- The uniform norm diverges along the full physical-time filter. -/
  norm_vorticity_tendsto : Tendsto (fun t ↦ ‖states t‖) (𝓝[<] (data).lifetime) atTop

/-- The certified negative knot in the stationary limit forces a nonvanishing
rescaled amplitude at every sufficiently late time, on any physical PDE domain. -/
private theorem PhysicalStationaryLimit.eventually_vorticity_abs_ge
    {times : Set ℝ} (result : PhysicalStationaryLimit fields cl cw times)
    (hcl : Continuous cl) (hcw : Continuous cw) {γ : ℝ} (hγ : 0 < γ)
    (hrate : ∀ s ∈ Ici (0 : ℝ), cw s ≤ -γ) :
    ∀ᶠ s in atTop, ∃ x, (1 / 2000 : ℝ) ≤ |fields.vorticity x s| := by
  have htime := physicalTime_tendsto
    (fun s (_ : s ∈ Ici (0 : ℝ)) ↦ satisfiesDynamicScaleODEsAt_ofRates hcl hcw s)
    (fun s (_ : s ∈ Ici (0 : ℝ)) ↦ vorticityScale_ofRates_pos cl cw s)
    hrate hγ (physicalTime_ofRates_zero cl cw)
  have hvalue : Tendsto (fields.vorticity (1 / 800)) atTop
      (𝓝 (realLineRepresentative result.profile (1 / 800))) := by
    simpa only [Function.comp_def, vorticityScale_mul_physicallyReconstructedFields,
      rescaledTime_ofRates_physicalTime cl hcw] using
      (result.vorticity_tendsto (1 / 800)).comp htime
  have hnegative : realLineRepresentative result.profile (1 / 800) < -(1 / 2000 : ℝ) :=
    result.profile_knot_le.trans_lt (by norm_num)
  filter_upwards [hvalue.eventually (gt_mem_nhds hnegative)] with s hs
  refine ⟨1 / 800, ?_⟩
  have hlarge : (1 / 2000 : ℝ) ≤ -fields.vorticity (1 / 800) s := by
    simpa only [neg_neg] using neg_le_neg hs.le
  exact hlarge.trans (neg_le_abs _)

/-- A positive-time solution upgrades its stationary limit to physical norm
blowup while retaining the same witnesses and bounded states at time zero. -/
private theorem PhysicalStationaryLimit.exists_blowup_on_Ioo
    (result : PhysicalStationaryLimit fields cl cw (Ioo 0 (data).lifetime))
    (hsol : IsClassicalRescaledSolutionOn 1 fields cl cw (Ioi 0))
    (hcontinuous : Continuous (fun x ↦ fields.vorticity x 0))
    (hcl : Continuous cl) (hcw : Continuous cw) {γ : ℝ} (hγ : 0 < γ)
    (hrate : ∀ s ∈ Ici (0 : ℝ), cw s ≤ -γ)
    (hcompact : ∀ s ∈ Ici (0 : ℝ), HasCompactSupport (fun x ↦ fields.vorticity x s)) :
    ∃ blowup : PhysicalStationaryBlowup fields cl cw (Ioo 0 (data).lifetime),
      blowup.toPhysicalStationaryLimit = result := by
  obtain ⟨_, _, states, hstates, hnorm⟩ :=
    hsol.exists_physical_vorticity_blowup_on_Ioo hcontinuous hcl hcw hγ hrate hcompact
      (by norm_num : (0 : ℝ) < 1 / 2000)
      (result.eventually_vorticity_abs_ge hcl hcw hγ hrate)
  exact ⟨{
    toPhysicalStationaryLimit := result
    states := states
    states_eq := hstates
    norm_vorticity_tendsto := hnorm }, rfl⟩

/-- Positive-time energy decay constructs the physical singularity and its common
stationary profile on the open lifespan. At time zero only continuity and compact
support of the spatial slice are used; the time-energy estimate starts at a
positive time `a`. -/
theorem IsClassicalRescaledSolutionOn.exists_physical_stationary_blowup_on_Ioo_of_energy_bound
    (hsol : IsClassicalRescaledSolutionOn 1 fields cl cw (Ioi 0))
    (hcontinuous : Continuous (fun x ↦ fields.vorticity x 0))
    (hcompact : HasCompactSupport (fun x ↦ fields.vorticity x 0))
    (hcl : Continuous cl) (hcw : Continuous cw)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (evolution : ∀ s ∈ Ici a, LocalEvolution fields.vorticity s)
    (slice : ∀ s ∈ Ioi (0 : ℝ), SpatialSlice fields.vorticity s)
    (hnormalized : ∀ s ∈ Ioi (0 : ℝ), fields.velocity 0 s = 0)
    (hcl_normalized : ∀ s ∈ Ioi (0 : ℝ), cl s = -fields.velocity 10 s / 10)
    (hcw_normalized : ∀ s ∈ Ioi (0 : ℝ), cw s = cl s)
    (henergy : ∀ s ∈ Ici a, energy fields.vorticity s ≤
      energy fields.vorticity a * Real.exp (-(2 * δ) * (s - a))) :
    Nonempty (PhysicalStationaryBlowup fields cl cw (Ioo 0 (data).lifetime)) := by
  obtain ⟨hequal, hrate⟩ := hsol.normalized_rates_on_Ici_of_positive_time
    hcl hcw slice hnormalized hcl_normalized hcw_normalized
  have hγ : (0 : ℝ) < 67 / 100 := by norm_num
  obtain ⟨_, hphysical⟩ := hsol.physicallyReconstructedFields_open_interval
    hcl hcw hγ hrate
  obtain ⟨result⟩ := hsol.exists_physical_stationary_limit_of_energy_bound_on
    hcl hcw hγ hrate hequal hphysical hδ (fun _ hs ↦ ha.trans_le hs) evolution
    (fun s hs ↦ slice s (ha.trans_le hs))
    (fun s hs ↦ hnormalized s (ha.trans_le hs))
    (fun s hs ↦ hcl_normalized s (ha.trans_le hs))
    (fun s hs ↦ hcw_normalized s (ha.trans_le hs)) henergy
  have hsupport (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
      HasCompactSupport (fun x ↦ fields.vorticity x s) := by
    rcases hs.eq_or_lt with rfl | hs
    · exact hcompact
    · exact (slice s hs).hasCompactSupport
  obtain ⟨blowup, _⟩ := result.exists_blowup_on_Ioo hsol hcontinuous hcl hcw
    hγ hrate hsupport
  exact ⟨blowup⟩

end DeGregorio
