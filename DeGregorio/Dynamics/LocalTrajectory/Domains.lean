/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.LocalTrajectory.OriginJets
public import DeGregorio.Stability.SmoothInitialization.Energy
public import DeGregorio.Profiles.EnergyWeights.Profile
import PDE.Analysis.Calculus.EndpointQuotient
import PDE.Analysis.MeasureTheory.Integral.EndpointTraces

/-!
# Finite weighted spatial domains from the propagated origin jet

C¹ regularity and a differentiable first derivative at the origin suffice for
finite canonical paper energy. The conserved slope removes the origin
singularities. At ten, the one-sided spline slope and the vanishing solution
give the required quotient trace. Thus spatial weighted membership can be
derived for the H² trajectory without first propagating global C²
vorticity or assuming a weighted energy bound.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology ContDiff

namespace DeGregorio.Dynamics

open Profiles Stability _root_.DeGregorio.LinearStability

local notation "f" => interpolatedProfile exactSlopes
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f (deriv f)
local notation "ψ" => derivativeEnergyWeight 10 f

/-- Finite canonical paper energy follows from a C¹ supported slice, the
canonical slope, and its pointwise second origin jet. -/
theorem weightedEnergyIntegrable_of_origin_jet
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hjet : DifferentiableAt ℝ (deriv g) 0)
    (hodd : Function.Odd g) (hsupport : ∀ x, 10 ≤ x → g x = 0)
    (hslope : deriv g 0 = deriv f 0) :
    WeightedEnergyIntegrable originCutoff rightCutoff f (fun x ↦ g x - f x) := by
  let q : ℝ → ℝ := fun x ↦ g x - f x
  have hf : ContDiffOn ℝ 2 f (Ioo (-10) 10) :=
    contDiffOn_two_interpolatedProfile_exactSlopes
  have hqd (x : ℝ) (hx : x ∈ Ioo (-10 : ℝ) 10) :
      HasDerivAt q (deriv g x - deriv f x) x :=
    ((hg.differentiable one_ne_zero) x).hasDerivAt.sub
      ((hf.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt two_ne_zero).hasDerivAt
  have hq1 : ContDiffOn ℝ 1 q (Ioo (-10) 10) :=
    hg.contDiffOn.sub (hf.of_le (by norm_num))
  have hz : (0 : ℝ) ∈ Ioo (-10) 10 := by constructor <;> norm_num
  have hq0 : q 0 = 0 := by
    simp only [q, hodd.map_zero, (odd_interpolatedProfile exactSlopes).map_zero, sub_self]
  have hqd0 : deriv q 0 = 0 := by rw [(hqd 0 hz).deriv, hslope, sub_self]
  have hjq : DifferentiableAt ℝ (deriv q) 0 := by
    apply (hjet.sub (((hf.contDiffAt (isOpen_Ioo.mem_nhds hz)).derivWithin
      (m := 1) (by norm_num)).differentiableAt one_ne_zero)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
    exact (hqd x hx).deriv
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ Ioo (-10 : ℝ) 10 :=
    isOpen_Ioo.mem_nhds hz
  have hqorigin : Tendsto (fun x ↦ q x / x ^ 2) (𝓝[>] 0)
      (𝓝 (deriv (deriv q) 0 / 2)) :=
    PDE.Analysis.Calculus.tendsto_div_sq_of_origin_jet
      ((hnear.filter_mono nhdsWithin_le_nhds).mono
        fun x hx ↦ (hqd x hx).differentiableAt)
      (hq1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hz)) hjq hq0 hqd0
  have hqXorigin : Tendsto (fun x ↦ deriv q x / x) (𝓝[>] 0)
      (𝓝 (deriv (deriv q) 0)) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt hjq.hasDerivAt hqd0
  have hψorigin : Tendsto (fun x ↦ x ^ 2 * ψ x) (𝓝[>] 0)
      (𝓝 (-1 / deriv f 0)) := by
    apply tendsto_sq_mul_derivativeEnergyWeight_origin (by norm_num)
      (ne_of_lt ?_) (odd_interpolatedProfile exactSlopes).map_zero
      ((hf.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt two_ne_zero).hasDerivAt
    have hf0 : deriv f 0 = exactSlopes 0 :=
      (referenceInput exactSlopes).deriv_compactOddProfile_zero referenceMesh
        referenceMesh_endpoints.1
    rw [hf0]
    exact exactSlopes_zero_lt_neg_one_half.trans (by norm_num)
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have h0v := PDE.Analysis.Calculus.tendsto_sq_mul_weight_of_quotient hqorigin
    (by simpa only [← pow_mul] using
      tendsto_pow_four_mul_energyWeight_exactSlopes_origin)
    (hpos.mono fun _ hx ↦ pow_ne_zero 2 (ne_of_gt hx))
  have h0d := PDE.Analysis.Calculus.tendsto_sq_mul_weight_of_quotient hqXorigin hψorigin
    (hpos.mono fun _ hx ↦ ne_of_gt hx)
  have hright : ∀ᶠ x in 𝓝[<] (10 : ℝ), x ∈ Ioo (7999 / 800) 10 :=
    mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨7999 / 800, by norm_num, subset_rfl⟩
  have hqXright : Tendsto (deriv q) (𝓝[<] 10)
      (𝓝 (deriv g 10 - exactSlopes (Fin.last 8000))) := by
    have hfp := ((lastProfilePolynomial exactSlopes).derivative.continuous.tendsto 10).mono_left
      (nhdsWithin_le_nhds (s := Iio 10))
    rw [lastProfilePolynomial_derivative_eval_ten] at hfp
    apply (((hg.continuous_deriv le_rfl).tendsto 10).mono_left
      nhdsWithin_le_nhds |>.sub hfp).congr'
    filter_upwards [hright] with x hx
    rw [(hqd x ⟨by linarith [hx.1], hx.2⟩).deriv,
      deriv_interpolatedProfile_eq_lastPolynomial exactSlopes hx]
  have hqright0 : Tendsto q (𝓝[<] 10) (𝓝 0) := by
    obtain ⟨K, hK⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
    have hc : Tendsto q (𝓝[<] 10) (𝓝 (g 10 - f 10)) :=
      ((hg.continuous.sub hK.continuous).tendsto 10).mono_left nhdsWithin_le_nhds
    simpa only [hsupport 10 le_rfl, interpolatedProfile_eq_zero exactSlopes
      (by norm_num : (10 : ℝ) ≤ |10|), sub_self] using hc
  have hqright := PDE.Analysis.Calculus.tendsto_div_endpoint_of_derivative_trace
    (hright.mono fun x hx ↦ (hqd x ⟨by linarith [hx.1], hx.2⟩).differentiableAt.hasDerivAt)
    hqright0 hqXright
  have hlt : ∀ᶠ x : ℝ in 𝓝[<] 10, x < 10 := self_mem_nhdsWithin
  have hrv := PDE.Analysis.Calculus.tendsto_sq_mul_weight_of_quotient hqright
    tendsto_sq_mul_energyWeight_exactSlopes_left
    (hlt.mono fun _ hx ↦ sub_ne_zero.mpr (ne_of_gt hx))
  have hrd := (hqXright.pow 2).mul tendsto_derivativeEnergyWeight_exactSlopes_left
  have hsub : Ioo (0 : ℝ) 10 ⊆ Ioo (-10 : ℝ) 10 :=
    fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hqc : ContinuousOn q (Ioo 0 10) := hq1.continuousOn.mono hsub
  have hqXc : ContinuousOn (deriv q) (Ioo 0 10) :=
    (hq1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub
  have hφc : ContinuousOn φ (Ioo 0 10) :=
    fun _ hx ↦ (hasDerivAt_energyWeight_exactSlopes hx).continuousAt.continuousWithinAt
  have hψc : ContinuousOn ψ (Ioo 0 10) :=
    continuousOn_derivativeEnergyWeight (hf.continuousOn.mono hsub)
      (fun _ hx ↦ (interpolatedProfile_exactSlopes_neg hx).ne)
  exact ⟨integrableOn_Ioo_of_finite_traces ((hqc.pow 2).mul hφc) h0v hrv,
    integrableOn_Ioo_of_finite_traces ((hqXc.pow 2).mul hψc) h0d hrd⟩

end DeGregorio.Dynamics
