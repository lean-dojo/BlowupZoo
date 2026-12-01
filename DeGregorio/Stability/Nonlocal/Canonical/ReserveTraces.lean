/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Damping
public import DeGregorio.Stability.Nonlocal.Canonical.Multipliers
import CAS.ExactTactic
import DeGregorio.Stability.Nonlocal.ProfileDomain

/-!
# Endpoint values of the canonical nonlocal reserve

The vorticity weight has poles of orders four and two. Its logarithmic derivative,
together with the normalized transport velocity, gives finite damping limits at
both ends. The two interaction multipliers vanish there; only one singular-kernel
term survives at each endpoint.

These identities give the endpoint values of the reserve, which a reserve
certificate must bound from below.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace DeGregorio.Stability.Nonlocal.Canonical

open Profiles _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "v₀" => transportProfile c₀ u₀
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "D₀" => dampingCoefficient c₀ c₀ u₀ (deriv u₀) φ (deriv φ)
local notation "A₀" =>
  interiorInteractionCoefficient 10 (deriv f₀) originCutoff rightCutoff φ
local notation "R₀" => interactionReserve 10 c₀ c₀ u₀ (deriv u₀) (deriv f₀)
  originCutoff rightCutoff φ (deriv φ)
local notation "ℓφ" => (fun x : ℝ ↦ x * (10 - x) * deriv φ x / φ x)
local notation "m₀" => (fun x : ℝ ↦ (x ^ 3 * deriv f₀ x * originCutoff x) ^ 2 * φ x)
local notation "m₁" =>
  (fun x : ℝ ↦ ((x - 10) ^ 2 * deriv f₀ x * rightCutoff x) ^ 2 * φ x)

private theorem damping_eq_scaled {x : ℝ} (hx : x ∈ Ioo 0 10) :
    D₀ x = (3 / 2) * (c₀ + deriv u₀ x) +
      (1 / 2) * (v₀ x / (x * (10 - x))) * ℓφ x := by
  have hφ := (EvolvedSpatial.energyWeight_pos hx).ne'
  have hx0 := hx.1.ne'
  have hx10 := (sub_pos.mpr hx.2).ne'
  unfold dampingCoefficient transportWeightDerivative
  dsimp only
  cas

private theorem transport_hasDerivAt (x : ℝ) :
    HasDerivAt v₀ (c₀ + deriv u₀ x) x := by
  have hu := ((contDiff_one_interpolatedVelocity exactSlopes).differentiable
    one_ne_zero x).hasDerivAt
  unfold transportProfile
  simpa only [Pi.add_def, id_eq, mul_one] using
    ((hasDerivAt_id x).const_mul c₀).add hu

/-- The scaled logarithmic derivative removes the apparent poles from interior continuity. -/
private theorem continuousOn_dampingCoefficient : ContinuousOn D₀ (Ioo 0 10) := by
  have hu := contDiff_one_interpolatedVelocity exactSlopes
  have hv : Continuous v₀ :=
    (continuous_const.mul continuous_id).add hu.continuous
  have hq : ContinuousOn (fun x ↦ v₀ x / (x * (10 - x))) (Ioo 0 10) :=
    hv.continuousOn.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      (fun x hx ↦ mul_ne_zero hx.1.ne' (sub_pos.mpr hx.2).ne')
  have h : ContinuousOn (fun x ↦ (3 / 2) * (c₀ + deriv u₀ x) +
      (1 / 2) * (v₀ x / (x * (10 - x))) * ℓφ x) (Ioo 0 10) :=
    (continuousOn_const.mul (continuousOn_const.add
      hu.continuous_deriv_one.continuousOn)).add
        ((continuousOn_const.mul hq).mul
          continuousOn_scaled_logDeriv_energyWeight_exactSlopes)
  exact h.congr fun _ hx ↦ damping_eq_scaled hx

/-- The singular kernel divided by the canonical weight is continuous inside the support. -/
private theorem continuousOn_interiorInteractionCoefficient : ContinuousOn A₀ (Ioo 0 10) := by
  have hw : ContinuousOn φ (Ioo 0 10) :=
    fun _ hx ↦ (hasDerivAt_energyWeight_exactSlopes hx).continuousAt.continuousWithinAt
  have hw0 (x : ℝ) (hx : x ∈ Ioo 0 10) : φ x ≠ 0 := (EvolvedSpatial.energyWeight_pos hx).ne'
  have h0 : ContinuousOn (fun x : ℝ ↦ (1 / 6) / x ^ 4) (Ioo 0 10) :=
    continuousOn_const.div (continuousOn_id.pow 4) (fun _ hx ↦ pow_ne_zero _ hx.1.ne')
  have h1 : ContinuousOn (fun x : ℝ ↦ (7 / 1250) / (x - 10) ^ 2) (Ioo 0 10) :=
    continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun _ hx ↦ pow_ne_zero _ (sub_neg.mpr hx.2).ne)
  have h2 : ContinuousOn (fun x : ℝ ↦ (7 / 1250) / (x + 10) ^ 2) (Ioo 0 10) :=
    continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
      (fun _ hx ↦ pow_ne_zero _ (by linarith [hx.1]))
  exact ((((h0.add h1).add h2).div hw hw0).add
    (continuousOn_originMultiplier.div_const _)).add
      (continuousOn_endpointMultiplier.div_const _)

/-- The canonical reserve is continuous at every point of the open support. -/
theorem continuousOn_interactionReserve : ContinuousOn R₀ (Ioo 0 10) :=
  (continuousOn_dampingCoefficient.neg.sub
    continuousOn_interiorInteractionCoefficient).sub continuousOn_const

/-- The normalized vorticity damping has the negative half-slope trace at zero. -/
private theorem tendsto_dampingCoefficient_origin :
    Tendsto D₀ (𝓝[>] 0) (𝓝 (-(c₀ + deriv u₀ 0) / 2)) := by
  have hv0 : v₀ 0 = 0 := by
    simp only [transportProfile, mul_zero, interpolatedVelocity_zero, add_zero]
  have hq : Tendsto (fun x ↦ v₀ x / x) (𝓝[>] 0) (𝓝 (c₀ + deriv u₀ 0)) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt (transport_hasDerivAt 0) hv0
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hux : Tendsto (deriv u₀) (𝓝[>] 0) (𝓝 (deriv u₀ 0)) :=
    (((contDiff_one_interpolatedVelocity exactSlopes).continuous_deriv_one).tendsto
      0).mono_left nhdsWithin_le_nhds
  have ht := ((hux.const_add c₀).const_mul (3 / 2)).add
    (((hq.div (hid.const_sub 10) (by norm_num)).const_mul (1 / 2)).mul
      tendsto_scaled_logDeriv_energyWeight_exactSlopes_origin)
  have hv : (3 / 2) * (c₀ + deriv u₀ 0) +
      (1 / 2) * ((c₀ + deriv u₀ 0) / (10 - 0)) * (-40) =
        -(c₀ + deriv u₀ 0) / 2 := by ring
  rw [hv] at ht
  apply ht.congr'
  filter_upwards [(mem_nhdsGT_iff_exists_Ioo_subset).mpr
    ⟨10, by norm_num, subset_rfl⟩] with x hx
  rw [damping_eq_scaled hx]
  have hx0 := hx.1.ne'
  have hx10 := (sub_pos.mpr hx.2).ne'
  dsimp only [Pi.div_apply]
  cas

/-- At ten the transport normalization leaves the positive half-slope damping trace. -/
private theorem tendsto_dampingCoefficient_left :
    Tendsto D₀ (𝓝[<] 10) (𝓝 ((c₀ + deriv u₀ 10) / 2)) := by
  have hv10 : v₀ 10 = 0 := by unfold transportProfile; cas
  have hq : Tendsto (fun x ↦ v₀ x / (x - 10)) (𝓝[<] 10)
      (𝓝 (c₀ + deriv u₀ 10)) := by
    have ht := (hasDerivWithinAt_iff_tendsto_slope'
      (by simp : (10 : ℝ) ∉ Iio 10)).mp
        ((transport_hasDerivAt 10).hasDerivWithinAt (s := Iio 10))
    apply ht.congr'
    exact Eventually.of_forall fun x ↦ by rw [slope_def_field, hv10, sub_zero]
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 10) (𝓝 10) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hux : Tendsto (deriv u₀) (𝓝[<] 10) (𝓝 (deriv u₀ 10)) :=
    (((contDiff_one_interpolatedVelocity exactSlopes).continuous_deriv_one).tendsto
      10).mono_left nhdsWithin_le_nhds
  have ht := ((hux.const_add c₀).const_mul (3 / 2)).add
    ((((hq.div hid (by norm_num)).neg).const_mul (1 / 2)).mul
      tendsto_scaled_logDeriv_energyWeight_exactSlopes_left)
  have hv : (3 / 2) * (c₀ + deriv u₀ 10) +
      (1 / 2) * (-((c₀ + deriv u₀ 10) / 10)) * 20 =
        (c₀ + deriv u₀ 10) / 2 := by ring
  rw [hv] at ht
  apply ht.congr'
  filter_upwards [(mem_nhdsLT_iff_exists_Ioo_subset).mpr
    ⟨0, by norm_num, subset_rfl⟩] with x hx
  rw [damping_eq_scaled hx]
  have hx0 := hx.1.ne'
  have hx10 := (sub_pos.mpr hx.2).ne'
  dsimp only [Pi.div_apply, Pi.neg_apply]
  cas

/-- Only the origin kernel survives in the interaction coefficient's origin trace. -/
private theorem tendsto_interiorInteractionCoefficient_origin :
    Tendsto A₀ (𝓝[>] 0) (𝓝 (-(2 / 15) * exactSlopes 0)) := by
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : exactSlopes 0 ≠ 0 :=
    ne_of_lt (by linarith [exactSlopes_zero_lt_neg_one_half])
  have hn : -5 / (4 * exactSlopes 0) ≠ 0 := div_ne_zero (by norm_num)
    (mul_ne_zero (by norm_num) hs)
  have hc : Tendsto (fun _ : ℝ ↦ (1 / 6 : ℝ)) (𝓝[>] 0) (𝓝 (1 / 6 : ℝ)) :=
    tendsto_const_nhds
  have hnum := hc.add
    (((hid.pow 4).div ((hid.sub_const 10).pow 2) (by norm_num)).const_mul (7 / 1250)) |>.add
      (((hid.pow 4).div ((hid.add_const 10).pow 2) (by norm_num)).const_mul (7 / 1250))
  have ht := ((hnum.div tendsto_pow_four_mul_energyWeight_exactSlopes_origin hn).add
    (tendsto_originMultiplier_origin.div_const (100 * (1 / 6 : ℝ)))).add
      (tendsto_endpointMultiplier_origin.div_const (36 * (7 / 1250 : ℝ)))
  have hv : ((1 / 6 : ℝ) + (7 / 1250) * (0 ^ 4 / (0 - 10) ^ 2) +
      (7 / 1250) * (0 ^ 4 / (0 + 10) ^ 2)) / (-5 / (4 * exactSlopes 0)) +
      0 / (100 * (1 / 6)) + 0 / (36 * (7 / 1250)) = -(2 / 15) * exactSlopes 0 := by
    cas
  rw [hv] at ht
  apply ht.congr'
  filter_upwards [(mem_nhdsGT_iff_exists_Ioo_subset).mpr
    ⟨10, by norm_num, subset_rfl⟩] with x hx
  have hx0 := hx.1.ne'
  unfold interiorInteractionCoefficient
  cas

/-- Only the right kernel survives at ten, with coefficient `14/15` times the final slope. -/
private theorem tendsto_interiorInteractionCoefficient_left :
    Tendsto A₀ (𝓝[<] 10) (𝓝 ((14 / 15) * exactSlopes (Fin.last 8000))) := by
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 10) (𝓝 10) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : exactSlopes (Fin.last 8000) ≠ 0 :=
    ne_of_gt (by linarith [one_half_lt_exactSlopes_last])
  have hn : 3 / (500 * exactSlopes (Fin.last 8000)) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hs)
  have hnum := ((((hid.const_sub 10).pow 2).div (hid.pow 4)
      (by norm_num)).const_mul (1 / 6)).add_const (7 / 1250) |>.add
        ((((hid.const_sub 10).pow 2).div ((hid.add_const 10).pow 2)
          (by norm_num)).const_mul (7 / 1250))
  have ht := ((hnum.div tendsto_sq_mul_energyWeight_exactSlopes_left hn).add
    (tendsto_originMultiplier_left.div_const (100 * (1 / 6 : ℝ)))).add
      (tendsto_endpointMultiplier_left.div_const (36 * (7 / 1250 : ℝ)))
  have hv : (1 / 6 * ((10 - 10) ^ 2 / 10 ^ 4) + (7 / 1250 : ℝ) +
      (7 / 1250) * ((10 - 10) ^ 2 / (10 + 10) ^ 2)) /
        (3 / (500 * exactSlopes (Fin.last 8000))) +
      0 / (100 * (1 / 6)) + 0 / (36 * (7 / 1250)) =
        (14 / 15) * exactSlopes (Fin.last 8000) := by cas
  rw [hv] at ht
  apply ht.congr'
  filter_upwards [(mem_nhdsLT_iff_exists_Ioo_subset).mpr
    ⟨0, by norm_num, subset_rfl⟩] with x hx
  have hx10 := (sub_pos.mpr hx.2).ne'
  unfold interiorInteractionCoefficient
  cas

/-- The reserve tends to `(c₀ + u₀'(0))/2 + (2/15) f₀'(0) - 3/10` at the origin. Its
sign depends on the numerical value of `u₀'(0)`. -/
theorem tendsto_interactionReserve_origin :
    Tendsto R₀ (𝓝[>] 0)
      (𝓝 ((c₀ + deriv u₀ 0) / 2 + (2 / 15) * exactSlopes 0 - 3 / 10)) := by
  have ht := (tendsto_dampingCoefficient_origin.neg.sub
    tendsto_interiorInteractionCoefficient_origin).sub_const (3 / 10)
  have hv : -(-(c₀ + deriv u₀ 0) / 2) - -(2 / 15) * exactSlopes 0 - 3 / 10 =
      (c₀ + deriv u₀ 0) / 2 + (2 / 15) * exactSlopes 0 - 3 / 10 := by ring
  rw [hv] at ht
  exact ht

/-- Exact right reserve value; the endpoint Hilbert derivative requires an upper bound. -/
theorem tendsto_interactionReserve_left :
    Tendsto R₀ (𝓝[<] 10)
      (𝓝 (-(c₀ + deriv u₀ 10) / 2 -
        (14 / 15) * exactSlopes (Fin.last 8000) - 3 / 10)) := by
  unfold interactionReserve
  simpa only [neg_div] using (tendsto_dampingCoefficient_left.neg.sub
    tendsto_interiorInteractionCoefficient_left).sub_const (3 / 10)

end DeGregorio.Stability.Nonlocal.Canonical
