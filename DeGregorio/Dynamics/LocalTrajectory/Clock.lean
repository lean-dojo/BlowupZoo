/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.DeGregorio.DynamicRescaling
public import PDE.Analysis.Evolution.ODE.GlobalCharacteristics
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import CAS.ExactTactic

/-!
# Constructing the endpoint-normalized clock

Follow the physical characteristic starting at `10`. Its position divided by
`10` is the spatial scale in physical time. Integrating this positive scale
and inverting the integral constructs rescaled time with reciprocal amplitude
and length scales. The scale equations and equal endpoint rates follow from
the characteristic equation; they are not hypotheses on a chosen trajectory.

Only a short interval is used. Clipping the characteristic scale below by
`1/2` defines an everywhere positive integral clock without changing the
characteristic near its initial point.
-/

@[expose] public noncomputable section

open Filter Set PDE.Analysis.Evolution
open scoped Topology

namespace DeGregorio

/-- A constructed equal-rate endpoint normalization on a nontrivial closed
interval, with the scale equations also valid at its endpoint traces. -/
structure LocalEndpointNormalization (u : ℝ → ℝ → ℝ) (T : ℝ) where
  /-- Rescaled duration. -/
  duration : ℝ
  /-- The rescaled interval is nontrivial. -/
  duration_pos : 0 < duration
  /-- The scales and clock. -/
  data : DynamicRescalingData
  /-- The clock starts at the initial physical time. -/
  time_zero : data.physicalTime 0 = 0
  /-- The initial spatial scale is one. -/
  scale_zero : data.spatialScale 0 = 1
  /-- Equal rates preserve reciprocal scales. -/
  amplitude_eq : data.vorticityScale = fun τ ↦ (data.spatialScale τ)⁻¹
  /-- The spatial scale is positive on the whole closed interval. -/
  scale_pos : ∀ τ ∈ Icc 0 duration, 0 < data.spatialScale τ
  /-- Physical times remain in the original lifespan. -/
  time_mem : MapsTo data.physicalTime (Icc 0 duration) (Icc 0 T)
  /-- Interior times remain interior. -/
  time_mem_interior : MapsTo data.physicalTime (Ioo 0 duration) (Ioo 0 T)
  /-- The amplitude rate equals the spatial rate. -/
  rates_eq : data.vorticityRate = data.spatialRate
  /-- The rate fixes the rescaled transport boundary at ten. -/
  rate_eq : ∀ τ, data.spatialRate τ =
    -(data.vorticityScale τ / data.spatialScale τ *
      u (data.spatialScale τ * 10) (data.physicalTime τ)) / 10
  /-- The rates are continuous up to the time traces. -/
  rate_continuous : ContinuousOn data.spatialRate (Icc 0 duration)
  /-- All three differential scale laws are derived. -/
  laws : ∀ τ ∈ Icc 0 duration, SatisfiesDynamicScaleODEsAt data τ

namespace LocalEndpointNormalization

variable {u : ℝ → ℝ → ℝ} {T : ℝ} (n : LocalEndpointNormalization u T)

/-- The differential scale laws give continuous spatial scales on the closed slab. -/
theorem continuous_spatialScale :
    Continuous (fun τ : Icc (0 : ℝ) n.duration ↦ n.data.spatialScale τ) :=
  continuousOn_iff_continuous_domRestrict.mp fun τ hτ ↦
    (n.laws τ hτ).spatialScale_hasDerivAt.continuousAt.continuousWithinAt

/-- The amplitude scale has the same closed-time continuity. -/
theorem continuous_vorticityScale :
    Continuous (fun τ : Icc (0 : ℝ) n.duration ↦ n.data.vorticityScale τ) :=
  continuousOn_iff_continuous_domRestrict.mp fun τ hτ ↦
    (n.laws τ hτ).vorticityScale_hasDerivAt.continuousAt.continuousWithinAt

/-- The physical clock is continuous as a map into the original closed lifespan. -/
theorem continuous_physicalTime :
    Continuous (fun τ : Icc (0 : ℝ) n.duration ↦
      (⟨n.data.physicalTime τ, n.time_mem τ.property⟩ : Icc (0 : ℝ) T)) :=
  (continuousOn_iff_continuous_domRestrict.mp fun τ hτ ↦
    (n.laws τ hτ).physicalTime_hasDerivAt.continuousAt.continuousWithinAt).subtype_mk _

end LocalEndpointNormalization

/-- Continuous, uniformly spatially Lipschitz physical velocity constructs
a local endpoint normalization by its characteristic and inverse clock. -/
theorem exists_localEndpointNormalization
    {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : Continuous (Function.uncurry u)) (K : NNReal)
    (hK : ∀ t ∈ Icc 0 T, LipschitzWith K (fun x ↦ u x t)) :
    Nonempty (LocalEndpointNormalization u T) := by
  obtain ⟨X, hX, hX₀, hX'⟩ := exists_characteristic_Icc hT.le u hu K hK 10
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < X t / 10 :=
    (hX.continuousAt.div_const 10).eventually
      (Ioi_mem_nhds (by simpa only [hX₀] using (by norm_num : (1 / 2 : ℝ) < 10 / 10)))
  obtain ⟨ε, hε, heps⟩ := Metric.eventually_nhds_iff.mp hnear
  let d : ℝ := min T ε / 2
  have hd : 0 < d := div_pos (lt_min hT hε) (by norm_num)
  have hdT : d < T := by dsimp [d]; linarith [min_le_left T ε]
  have hdε : d < ε := by dsimp [d]; linarith [min_le_right T ε]
  have hsmall (t : ℝ) (ht : t ∈ Icc 0 d) : (1 / 2 : ℝ) < X t / 10 := by
    apply heps
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] using ht.2.trans_lt hdε
  let ρ : ℝ → ℝ := fun t ↦ max (1 / 2) (X t / 10)
  have hρ : Continuous ρ := continuous_const.max (hX.div_const 10)
  have hρpos (t : ℝ) : 0 < ρ t :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
  have hρeq (t : ℝ) (ht : t ∈ Icc 0 d) : ρ t = X t / 10 :=
    max_eq_right (hsmall t ht).le
  have hρzero : ρ 0 = 1 := by norm_num [ρ, hX₀]
  let s : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, ρ r
  have hs' (t : ℝ) : HasStrictDerivAt s (ρ t) t :=
    intervalIntegral.integral_hasStrictDerivAt_right (hρ.intervalIntegrable 0 t)
      hρ.aestronglyMeasurable.stronglyMeasurableAtFilter hρ.continuousAt
  have hs : Continuous s :=
    continuous_iff_continuousAt.mpr fun t ↦ (hs' t).hasDerivAt.continuousAt
  have hsmono : StrictMono s :=
    strictMono_of_hasDerivAt_pos (fun t ↦ (hs' t).hasDerivAt) hρpos
  have hs₀ : s 0 = 0 := intervalIntegral.integral_same
  let t : ℝ → ℝ := Function.invFun s
  have hleft (r : ℝ) : t (s r) = r := Function.leftInverse_invFun hsmono.injective r
  have ht₀ : t 0 = 0 := by simpa only [hs₀] using hleft 0
  have hinv (r : ℝ) : HasStrictDerivAt t (ρ r)⁻¹ (s r) :=
    (hs' r).to_local_left_inverse (hρpos r).ne' (Eventually.of_forall hleft)
  have hspos : 0 < s d := hs₀ ▸ hsmono hd
  have hpre (τ : ℝ) (hτ : τ ∈ Icc 0 (s d)) :
      ∃ r ∈ Icc 0 d, s r = τ := by
    apply intermediate_value_Icc hd.le hs.continuousOn
    simpa only [hs₀] using hτ
  have hpreOpen (τ : ℝ) (hτ : τ ∈ Ioo 0 (s d)) :
      ∃ r ∈ Ioo 0 d, s r = τ := by
    have himage := hs.image_Ioo_of_strictMono hsmono (a := 0) (b := d)
    rw [hs₀] at himage
    exact (Set.ext_iff.mp himage τ).mpr hτ
  have htime (τ : ℝ) (hτ : τ ∈ Icc 0 (s d)) : t τ ∈ Icc 0 d := by
    obtain ⟨r, hr, rfl⟩ := hpre τ hτ
    simpa only [hleft] using hr
  have ht' (τ : ℝ) (hτ : τ ∈ Icc 0 (s d)) :
      HasDerivAt t (ρ (t τ))⁻¹ τ := by
    obtain ⟨r, _, rfl⟩ := hpre τ hτ
    simpa only [hleft] using (hinv r).hasDerivAt
  have htcont : ContinuousOn t (Icc 0 (s d)) :=
    fun τ hτ ↦ (ht' τ hτ).continuousAt.continuousWithinAt
  let L : ℝ → ℝ := fun τ ↦ ρ (t τ)
  let A : ℝ → ℝ := fun τ ↦ (L τ)⁻¹
  let c : ℝ → ℝ := fun τ ↦ -(A τ / L τ * u (L τ * 10) (t τ)) / 10
  let data : DynamicRescalingData := ⟨A, L, t, c, c⟩
  have hL : ContinuousOn L (Icc 0 (s d)) := hρ.comp_continuousOn htcont
  have hA : ContinuousOn A (Icc 0 (s d)) :=
    hL.inv₀ (fun τ _ ↦ (hρpos (t τ)).ne')
  have hc : ContinuousOn c (Icc 0 (s d)) := by
    exact ((hA.div hL (fun τ _ ↦ (hρpos (t τ)).ne')).mul
      (hu.comp_continuousOn ((hL.mul continuousOn_const).prodMk htcont))).neg.div_const 10
  refine ⟨{
    duration := s d
    duration_pos := hspos
    data := data
    time_zero := ht₀
    scale_zero := by change ρ (t 0) = 1; rw [ht₀, hρzero]
    amplitude_eq := rfl
    scale_pos := fun τ _ ↦ hρpos (t τ)
    time_mem := fun τ hτ ↦ ⟨(htime τ hτ).1, (htime τ hτ).2.trans hdT.le⟩
    time_mem_interior := ?_
    rates_eq := rfl
    rate_eq := fun _ ↦ rfl
    rate_continuous := hc
    laws := ?_ }⟩
  · intro τ hτ
    obtain ⟨r, hr, rfl⟩ := hpreOpen τ hτ
    change t (s r) ∈ Ioo 0 T
    rw [hleft]
    exact ⟨hr.1, hr.2.trans hdT⟩
  · intro τ hτ
    have hr := htime τ hτ
    have hρderiv : HasDerivAt ρ (u (X (t τ)) (t τ) / 10) (t τ) := by
      apply ((hX' (t τ) ⟨hr.1, hr.2.trans hdT.le⟩).div_const 10).congr_of_eventuallyEq
      filter_upwards [(hX.continuousAt.div_const 10).eventually
        (Ioi_mem_nhds (hsmall (t τ) hr))] with r hr
      exact max_eq_right hr.le
    have hLeq : L τ * 10 = X (t τ) := by
      change ρ (t τ) * 10 = _
      rw [hρeq (t τ) hr]
      cas
    have hL' : HasDerivAt L (u (L τ * 10) (t τ) / 10 * (L τ)⁻¹) τ := by
      change HasDerivAt (ρ ∘ t) (u (L τ * 10) (t τ) / 10 * (ρ (t τ))⁻¹) τ
      rw [hLeq]
      exact hρderiv.comp τ (ht' τ hτ)
    have hLne : L τ ≠ 0 := (hρpos (t τ)).ne'
    refine ⟨?_, ?_, ht' τ hτ⟩
    · exact (hL'.inv hLne).congr_deriv (by dsimp [data, c, A]; cas)
    · exact hL'.congr_deriv (by dsimp [data, c, A]; cas)

end DeGregorio
